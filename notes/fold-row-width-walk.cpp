#include <algorithm>
#include <atomic>
#include <array>
#include <cstdint>
#include <cstring>
#include <deque>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <mutex>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <thread>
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

int next_row(const Row& row, unsigned letter, int width, Row& result) {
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
        return -1;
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
    return high-low;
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

using Bytes = std::array<std::int8_t, 3 * (maximumWidth + 1)>;

struct Rows {
    std::vector<Bytes> packed;
    std::deque<Row> wide;

    static Bytes encode(const Row& row) {
        if (row[0][0] < 0) {
            throw std::logic_error("The row is not sign normalized.");
        }
        Bytes data{};
        unsigned index = 0;
        for (const auto& polynomial : row) {
            for (const auto coefficient : polynomial) {
                if (coefficient < -128 || coefficient > 127) {
                    data[0] = -1;
                    return data;
                }
                data[index++] = static_cast<std::int8_t>(coefficient);
            }
        }
        return data;
    }

    static std::uint32_t wideIndex(const Bytes& data) {
        std::uint32_t result;
        std::memcpy(&result, data.data()+1, sizeof(result));
        return result;
    }

    void push(const Row& row, Bytes data) {
        if (data[0] < 0) {
            const auto index = static_cast<std::uint32_t>(wide.size());
            wide.push_back(row);
            std::memcpy(data.data()+1, &index, sizeof(index));
        }
        packed.push_back(data);
    }

    Row at(std::uint32_t id) const {
        const auto& data = packed[id];
        if (data[0] < 0) {
            return wide[wideIndex(data)];
        }
        Row result;
        unsigned index = 0;
        for (auto& polynomial : result) {
            for (auto& coefficient : polynomial) {
                coefficient = data[index++];
            }
        }
        return result;
    }

    bool equal(std::uint32_t id, const Row& row, const Bytes& data) const {
        const auto& stored = packed[id];
        if (data[0] >= 0) {
            return data == stored;
        }
        return stored[0] < 0 && wide[wideIndex(stored)] == row;
    }
};

std::string spelling(const std::vector<std::uint32_t>& links, std::uint32_t id) {
    std::string word;
    while (id != 0) {
        word.push_back(letters[links[id] & 3]);
        id = links[id] >> 2;
    }
    std::reverse(word.begin(), word.end());
    return word;
}

constexpr auto absent = std::numeric_limits<std::uint32_t>::max();

class Graph {
    int width_;
    std::uint32_t limit_;
    bool recyclable_;
    std::vector<std::uint32_t> slots_;
    std::vector<std::size_t> occupied_;

    void grow() {
        slots_.assign(slots_.size()*2, 0);
        occupied_.clear();
        for (std::uint32_t id = 0; id < links.size(); ++id) {
            const auto row = rows.at(id);
            const auto slot = probe(row, rows.packed[id]);
            slots_[slot] = id+1;
            if (recyclable_) {
                occupied_.push_back(slot);
            }
        }
    }

public:
    Rows rows;
    std::vector<std::uint32_t> links;

    Graph(int width, std::uint32_t limit, bool recyclable)
        : width_(width), limit_(limit), recyclable_(recyclable), slots_(16) {
        if (!recyclable_) {
            std::size_t slots = 1;
            while (slots*3/4 < limit_) {
                slots *= 2;
            }
            slots_.resize(slots);
            rows.packed.reserve(limit_);
            links.reserve(limit_);
        }
    }

    std::size_t probe(const Row& row, const Bytes& bytes) const {
        const auto mask = slots_.size()-1;
        auto slot = fingerprint(row, width_) & mask;
        while (slots_[slot] && !rows.equal(slots_[slot]-1, row, bytes)) {
            slot = (slot+1) & mask;
        }
        return slot;
    }

    std::uint32_t at(std::size_t slot) const {
        return slots_[slot] ? slots_[slot]-1 : absent;
    }

    void insert(std::size_t slot, const Row& row, Bytes bytes, std::uint32_t link) {
        if (links.size() == limit_) {
            throw std::runtime_error("A search component exceeded its node budget.");
        }
        if ((links.size()+1)*4 > slots_.size()*3) {
            grow();
            slot = probe(row, bytes);
        }
        slots_[slot] = static_cast<std::uint32_t>(links.size()+1);
        if (recyclable_) {
            occupied_.push_back(slot);
        }
        rows.push(row, bytes);
        links.push_back(link);
    }

    void clear() {
        for (const auto slot : occupied_) {
            slots_[slot] = 0;
        }
        occupied_.clear();
        rows.packed.clear();
        rows.wide.clear();
        links.clear();
    }
};

std::string path(const Graph& graph, std::uint32_t node) {
    return spelling(graph.links, node);
}

struct Collision {
    std::string left, right;

    bool check(std::string x, std::string y) {
        x = canonical(std::move(x));
        y = canonical(std::move(y));
        if (x == y) {
            return false;
        }
        left = std::move(x);
        right = std::move(y);
        return true;
    }

    void print() const {
        std::cout << "candidate " << (left.empty() ? "." : left) << ' '
                  << (right.empty() ? "." : right) << std::endl;
    }
};

struct Distances {
    std::uint32_t levelEnd = 1, depth = 0, longest = 0;

    void visit(std::uint32_t id, std::size_t size) {
        if (id == levelEnd) {
            ++depth;
            levelEnd = static_cast<std::uint32_t>(size);
        }
    }

    void added() { longest = depth+1; }
};

Row initial_row() {
    Row row{};
    row[1][0] = row[2][0] = 1;
    return row;
}

bool build_base(Graph& graph, int width, Collision& collision, std::uint32_t& longest,
                bool check_peripheral) {
    const auto initial = initial_row();
    if (check_peripheral) {
        auto cycle = initial;
        for (const char letter : peripheral) {
            Row following{};
            if (next_row(cycle, static_cast<unsigned>(letters.find(letter)), width, following) < 0) {
                throw std::runtime_error("The smaller component must contain the peripheral cycle.");
            }
            cycle = following;
        }
        if (cycle != initial) {
            throw std::runtime_error("The peripheral cycle did not restore the initial row.");
        }
    }
    const auto bytes = Rows::encode(initial);
    graph.insert(graph.probe(initial, bytes), initial, bytes, 0);
    Distances distance;
    for (std::uint32_t id = 0; id < graph.links.size(); ++id) {
        distance.visit(id, graph.links.size());
        const auto current = graph.rows.at(id);
        const auto incoming = id ? graph.links[id] & 3 : 4;
        for (unsigned letter = 0; letter < 4; ++letter) {
            Row next{};
            if ((letter^1) == incoming || next_row(current, letter, width, next) < 0) {
                continue;
            }
            const auto data = Rows::encode(next);
            const auto slot = graph.probe(next, data);
            const auto old = graph.at(slot);
            if (old == absent) {
                graph.insert(slot, next, data, (id << 2) | letter);
                distance.added();
            } else if (collision.check(path(graph, id)+letters[letter], path(graph, old))) {
                return false;
            }
        }
    }
    longest = distance.longest;
    return true;
}

bool search_branch(const Graph& base, Graph& branch, std::uint32_t attachment,
                   const Row& root, unsigned first, int base_width, int width, Collision& collision,
                   std::uint32_t& longest) {
    branch.clear();
    const auto data = Rows::encode(root);
    branch.insert(branch.probe(root, data), root, data, 0);
    Distances distance;
    for (std::uint32_t id = 0; id < branch.links.size(); ++id) {
        distance.visit(id, branch.links.size());
        const auto current = branch.rows.at(id);
        const auto incoming = id ? branch.links[id] & 3 : first;
        for (unsigned letter = 0; letter < 4; ++letter) {
            if ((letter^1) == incoming) {
                continue;
            }
            Row next{};
            const int next_width = next_row(current, letter, width, next);
            if (next_width < 0) {
                continue;
            }
            const auto bytes = Rows::encode(next);
            const auto base_id = next_width <= base_width ? base.at(base.probe(next, bytes)) : absent;
            if (base_id != absent) {
                const auto word = path(base, attachment)+letters[first]+path(branch, id)+letters[letter];
                if (collision.check(word, path(base, base_id))) {
                    return false;
                }
                throw std::logic_error("A nonbacktracking branch returned to the smaller component.");
            }
            const auto slot = branch.probe(next, bytes);
            const auto old = branch.at(slot);
            if (old == absent) {
                branch.insert(slot, next, bytes, (id << 2) | letter);
                distance.added();
            } else {
                const auto prefix = path(base, attachment)+letters[first];
                if (collision.check(prefix+path(branch, id)+letters[letter], prefix+path(branch, old))) {
                    return false;
                }
                throw std::logic_error("A nonbacktracking cycle occurred outside the peripheral component.");
            }
        }
    }
    longest = distance.longest;
    return true;
}

constexpr std::uint32_t chunk_size = 1024;

struct Census {
    std::uint64_t visited = 0, branches = 0;
    std::uint32_t longest = 0, max_branch = 0;

    void add(const Census& part) {
        visited += part.visited;
        branches += part.branches;
        longest = std::max(longest, part.longest);
        max_branch = std::max(max_branch, part.max_branch);
    }
};

std::uint32_t chunk_end(std::uint32_t chunk, std::uint32_t base_size) {
    return std::min(base_size, (chunk+1)*chunk_size);
}

std::ofstream resume_census(const char* checkpoint, const Graph& base, int from, int to,
                            std::uint32_t base_longest, std::vector<bool>& done,
                            Census& total, std::uint32_t& completed) {
    if (checkpoint == nullptr) {
        return {};
    }
    std::uint64_t order = 14695981039346656037ULL;
    for (const auto link : base.links) {
        order = (order ^ link)*1099511628211ULL;
    }
    const auto base_size = static_cast<std::uint32_t>(base.links.size());
    std::ostringstream description;
    description << "row-width-census-v1 " << from << ' ' << to << ' ' << base_size << ' '
                << base_longest << ' ' << chunk_size << ' ' << order;
    const auto header = description.str();
    const std::filesystem::path filename(checkpoint);
    const auto file_size = std::filesystem::exists(filename) ? std::filesystem::file_size(filename) : 0;
    if (file_size != 0) {
        std::ifstream saved(filename, std::ios::binary);
        std::string line;
        if (!std::getline(saved, line) || saved.eof() || line != header) {
            throw std::runtime_error("The checkpoint does not match the base graph and width.");
        }
        std::uintmax_t end_of_record = line.size()+1;
        while (std::getline(saved, line) && !saved.eof()) {
            std::istringstream record(line);
            std::uint32_t chunk;
            Census part;
            char extra;
            if (!(record >> chunk >> part.visited >> part.branches >> part.longest >> part.max_branch)
                    || record >> extra || chunk >= done.size() || done[chunk]
                    || part.visited < part.branches || part.max_branch > part.visited) {
                throw std::runtime_error("An invalid or duplicate census chunk is in the checkpoint.");
            }
            done[chunk] = true;
            total.add(part);
            completed += chunk_end(chunk, base_size)-chunk*chunk_size;
            end_of_record += line.size()+1;
        }
        if (saved.bad()) {
            throw std::runtime_error("Could not read the census checkpoint.");
        }
        saved.close();
        if (end_of_record != file_size) {
            // An interruption may leave the final record without a newline.
            std::filesystem::resize_file(filename, end_of_record);
        }
    }
    std::ofstream saved(filename, std::ios::binary | std::ios::app);
    saved.exceptions(std::ios::badbit | std::ios::failbit);
    if (file_size == 0) {
        saved << header << std::endl;
    }
    return saved;
}

void extend(int from, int to, std::uint32_t base_limit, std::uint32_t branch_limit, int jobs,
            const char* checkpoint) {
    Graph base(to, base_limit, false);
    Collision initial_collision;
    std::uint32_t base_longest = 0;
    if (!build_base(base, from, initial_collision, base_longest, true)) {
        initial_collision.print();
        return;
    }
    const auto base_size = static_cast<std::uint32_t>(base.links.size());
    std::cerr << "base width " << from << " states " << base_size
              << " longest " << base_longest << std::endl;
    std::uint32_t completed = 0;
    Census total{base_size, 0, base_longest, 0};
    std::vector<bool> done((base_size+chunk_size-1)/chunk_size);
    auto saved = resume_census(checkpoint, base, from, to, base_longest, done, total, completed);
    std::vector<std::uint32_t> remaining;
    for (std::uint32_t chunk = 0; chunk < done.size(); ++chunk) {
        if (!done[chunk]) {
            remaining.push_back(chunk);
        }
    }
    if (completed != 0) {
        std::cerr << "resuming base " << completed << '/' << base_size
                  << " total " << total.visited << std::endl;
    }

    std::atomic<std::uint32_t> next_chunk{0};
    std::atomic<bool> stop{false};
    std::mutex output;
    std::exception_ptr failure;
    std::vector<std::thread> workers;
    auto worker = [&] {
        try {
            Graph branch(to, branch_limit, true);
            for (auto index = next_chunk++;
                    index < remaining.size() && !stop; index = next_chunk++) {
                const auto chunk = remaining[index];
                const auto first = chunk*chunk_size;
                const auto last = chunk_end(chunk, base_size);
                Census part;
                for (std::uint32_t id = first; id < last && !stop; ++id) {
                    const auto row = base.rows.at(id);
                    for (unsigned letter = 0; letter < 4; ++letter) {
                        Row next{};
                        const auto next_width = next_row(row, letter, to, next);
                        if (next_width < 0 || (next_width <= from &&
                                base.at(base.probe(next, Rows::encode(next))) != absent)) {
                            continue;
                        }
                        Collision collision;
                        std::uint32_t branch_longest = 0;
                        if (!search_branch(base, branch, id, next, letter,
                                           from, to, collision, branch_longest)) {
                            std::lock_guard guard(output);
                            collision.print();
                            stop = true;
                            break;
                        }
                        part.visited += branch.links.size();
                        ++part.branches;
                        part.max_branch = std::max(part.max_branch,
                                                   static_cast<std::uint32_t>(branch.links.size()));
                        // Reconstruct a path only when it can increase the chunk maximum.
                        if (branch_longest+base_longest+1 > part.longest) {
                            const auto length = static_cast<std::uint32_t>(path(base, id).size())
                                              + branch_longest+1;
                            part.longest = std::max(part.longest, length);
                        }
                    }
                }
                std::lock_guard guard(output);
                if (stop) {
                    break;
                }
                if (saved.is_open()) {
                    saved << chunk << ' ' << part.visited << ' ' << part.branches << ' '
                          << part.longest << ' ' << part.max_branch << std::endl;
                }
                total.add(part);
                completed += last-first;
                if (completed % (128*chunk_size) < chunk_size || completed == base_size) {
                    std::cerr << "base " << completed << '/' << base_size
                              << " total " << total.visited << " largest branch "
                              << total.max_branch << std::endl;
                }
            }
        } catch (...) {
            std::lock_guard guard(output);
            if (!failure) {
                failure = std::current_exception();
            }
            stop = true;
        }
    };
    try {
        for (int i = 0; i < jobs; ++i) {
            workers.emplace_back(worker);
        }
    } catch (...) {
        stop = true;
        for (auto& worker_thread : workers) {
            worker_thread.join();
        }
        throw;
    }
    for (auto& worker_thread : workers) {
        worker_thread.join();
    }
    if (failure) {
        std::rethrow_exception(failure);
    }
    if (!stop) {
        std::cout << "width " << to << " visited " << total.visited << " states " << total.visited
                  << " frontier 0 longest " << total.longest << " branches " << total.branches
                  << " largest branch " << total.max_branch << std::endl;
    }
}


void run(int width, std::uint32_t limit) {
    Graph graph(width, limit, false);
    Collision collision;
    std::uint32_t longest = 0;
    if (!build_base(graph, width, collision, longest, false)) {
        collision.print();
        return;
    }
    std::cout << "width " << width << " visited " << graph.links.size() << " states " << graph.links.size()
              << " frontier 0 longest " << longest << std::endl;
}

constexpr auto limit_bound = std::uint32_t{1} << 30;

std::uint32_t parse_budget(const char* text) {
    const auto value = std::stoul(text);
    if (value < 2 || value >= limit_bound) {
        throw std::invalid_argument("A state budget is outside its supported range.");
    }
    return static_cast<std::uint32_t>(value);
}

} // namespace

int main(int argc, char** argv) {
    try {
        if (argc == 3) {
            const int width = std::stoi(argv[1]);
            if (width < 0 || width > maximumWidth) {
                throw std::invalid_argument("Width is outside its supported range.");
            }
            run(width, parse_budget(argv[2]));
        } else if ((argc == 7 || argc == 8) && std::string_view(argv[1]) == "extend") {
            const int from = std::stoi(argv[2]), to = std::stoi(argv[3]);
            const int jobs = std::stoi(argv[6]);
            if (from < 1 || to <= from || to > maximumWidth || jobs < 1) {
                throw std::invalid_argument("A width or worker count is outside its supported range.");
            }
            extend(from, to, parse_budget(argv[4]), parse_budget(argv[5]), jobs,
                   argc == 8 ? argv[7] : nullptr);
        } else {
            throw std::invalid_argument("Supply WIDTH BUDGET or extend BASE WIDTH BASE-BUDGET BRANCH-BUDGET JOBS [CHECKPOINT].");
        }
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
