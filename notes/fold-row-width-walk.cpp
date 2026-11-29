#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {

#ifndef FOLD_ROW_WIDTH_CAPACITY
#define FOLD_ROW_WIDTH_CAPACITY 12
#endif
#ifndef FOLD_ROW_COEFFICIENT
#define FOLD_ROW_COEFFICIENT std::int32_t
#endif
constexpr int maximumWidth = FOLD_ROW_WIDTH_CAPACITY;
static_assert(maximumWidth >= 1);
constexpr std::string_view letters = "aAbB";
constexpr std::string_view peripheral = "BabA";
constexpr std::string_view inversePeripheral = "aBAb";
using Coefficient = FOLD_ROW_COEFFICIENT;
static_assert(std::numeric_limits<Coefficient>::is_integer
              && std::numeric_limits<Coefficient>::is_signed
              && std::numeric_limits<Coefficient>::digits <= 31);
using Polynomial = std::array<Coefficient, maximumWidth + 1>;
using Row = std::array<Polynomial, 3>;
using Extended = std::array<std::array<std::int64_t, maximumWidth + 4>, 3>;

bool move(const Row& row, unsigned letter, int width, Row& result) {
    Extended target{};
    for (int degree = 0; degree <= width; ++degree) {
        const auto x = std::int64_t(row[0][degree]);
        const auto y = std::int64_t(row[1][degree]);
        const auto z = std::int64_t(row[2][degree]);
        const int slot = degree + 2;
        if (letter < 2) {
            const int shift = letter == 0 ? -1 : 1;
            target[0][slot + shift] -= x;
            target[1][slot - shift] -= y;
            target[2][slot] += z;
        } else {
            const int active = letter == 2 ? 1 : 0;
            const auto pivot = letter == 2 ? x : y;
            target[1-active][slot] += letter == 2 ? y : x;
            target[active][slot-1] += pivot;
            target[active][slot] += z-pivot;
            target[active][slot+1] += pivot-z;
            target[2][slot-2] -= pivot;
            target[2][slot-1] += pivot-z;
            target[2][slot] += z-pivot;
            target[2][slot+1] += pivot-z;
        }
    }
    int low = width+4, high = -1, sign = 0;
    for (const auto& polynomial : target) {
        for (int slot = 0; slot <= width+3; ++slot) {
            if (polynomial[slot] == 0) {
                continue;
            }
            if (sign == 0) {
                sign = polynomial[slot] < 0 ? -1 : 1;
            }
            if (slot < low) {
                low = slot;
            }
            if (slot > high) {
                high = slot;
            }
        }
    }
    if (sign == 0) {
        throw std::logic_error("An invertible generator produced the zero row.");
    }
    if (high-low > width) {
        return false;
    }
    for (unsigned coordinate = 0; coordinate < 3; ++coordinate) {
        for (int slot = low; slot <= high; ++slot) {
            const auto coefficient = sign * target[coordinate][slot];
            if (coefficient < std::numeric_limits<Coefficient>::min()
                    || coefficient > std::numeric_limits<Coefficient>::max()) {
                throw std::overflow_error("Row coefficient exceeds the compiled storage type.");
            }
            result[coordinate][slot-low] = static_cast<Coefficient>(coefficient);
        }
    }
    return true;
}

std::uint64_t fingerprint(const Row& row, int width) {
    std::uint64_t value = 14695981039346656037ULL;
    for (const auto& polynomial : row) {
        for (int degree = 0; degree <= width; ++degree) {
            value ^= std::uint32_t(polynomial[degree]);
            value *= 1099511628211ULL;
        }
    }
    value ^= value >> 33;
    value *= 0xff51afd7ed558ccdULL;
    value ^= value >> 33;
    return value;
}

void append(std::string& word, char letter) {
    if (!word.empty() && word.back() == letters[letters.find(letter)^1]) {
        word.pop_back();
    } else {
        word.push_back(letter);
    }
}

std::string canonical(std::string word) {
    for (;;) {
        const std::string_view prefix(word);
        const bool forward = prefix.substr(0, 3) == "aBA";
        if (!forward && prefix.substr(0, 2) != "Ba") {
            return word;
        }
        std::string reduced(forward ? peripheral : inversePeripheral);
        for (const char value : word) {
            append(reduced, value);
        }
        word.swap(reduced);
    }
}

struct Node {
    Row row;
    std::uint32_t parent;
    std::uint32_t length;
    std::uint8_t incoming;
};

std::string spelling(const std::vector<Node>& nodes, std::uint32_t id) {
    std::string word;
    word.reserve(nodes[id].length);
    while (id != 0) {
        word.push_back(letters[nodes[id].incoming]);
        id = nodes[id].parent;
    }
    std::reverse(word.begin(), word.end());
    return word;
}

void run(int width, std::uint32_t budget) {
    Row initial{};
    initial[1][0] = initial[2][0] = 1;
    std::vector<Node> nodes;
    nodes.reserve(std::size_t(budget)+3);
    nodes.push_back({initial, 0, 0, 4});
    std::size_t tableSize = 1;
    while (tableSize * 3 / 4 < std::size_t(budget)+3) {
        tableSize *= 2;
    }
    std::vector<std::uint32_t> seen(tableSize);
    const std::size_t mask = seen.size()-1;
    seen[fingerprint(initial, width) & mask] = 1;
    std::uint32_t visited = 0;
    std::uint32_t longest = 0;
    while (visited < nodes.size() && nodes.size() < budget) {
        const auto id = visited++;
        const auto& current = nodes[id];
        for (unsigned direction = 0; direction < letters.size(); ++direction) {
            if ((direction^1) == current.incoming) {
                continue;
            }
            Row following{};
            if (!move(current.row, direction, width, following)) {
                continue;
            }
            auto slot = fingerprint(following, width) & mask;
            while (seen[slot] && nodes[seen[slot]-1].row != following) {
                slot = (slot+1) & mask;
            }
            if (seen[slot]) {
                auto word = spelling(nodes, id);
                word.push_back(letters[direction]);
                word = canonical(std::move(word));
                const auto previous = canonical(spelling(nodes, seen[slot]-1));
                if (previous != word) {
                    std::cout << "candidate " << (previous.empty() ? "." : previous)
                              << ' ' << (word.empty() ? "." : word) << std::endl;
                    return;
                }
            } else {
                seen[slot] = static_cast<std::uint32_t>(nodes.size()+1);
                const auto length = current.length+1;
                longest = std::max(longest, length);
                nodes.push_back({std::move(following), id, length, static_cast<std::uint8_t>(direction)});
            }
        }
    }
    std::cout << "width " << width << " visited " << visited << " states " << nodes.size()
              << " frontier " << nodes.size()-visited << " longest " << longest << std::endl;
}

} // namespace

int main(int argc, char** argv) {
    try {
        if (argc != 3) {
            throw std::invalid_argument("Supply a Laurent width and a state budget.");
        }
        const auto width = std::stoi(argv[1]);
        const auto budget = std::stoul(argv[2]);
        if (width < 0 || width > maximumWidth || budget < 2
                || budget > std::numeric_limits<std::uint32_t>::max()-4) {
            throw std::invalid_argument("Width or state budget is outside its supported range.");
        }
        run(width, static_cast<std::uint32_t>(budget));
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
