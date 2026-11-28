#include <array>
#include <cstdint>
#include <iostream>
#include <string>

namespace {

char inverse(char c) {
    switch (c) {
        case 'a': return 'A';
        case 'A': return 'a';
        case 'b': return 'B';
        default: return 'b';  // Only the four letters are admitted at input.
    }
}

void append(std::string& word, char letter) {
    if (!word.empty() && word.back() == inverse(letter))
        word.pop_back();
    else
        word.push_back(letter);
}

void appendInverse(std::string& word, const std::string& suffix) {
    for (auto i = suffix.rbegin(); i != suffix.rend(); ++i)
        append(word, inverse(*i));
}

void shear(std::string& result, const std::string& word) {
    result.clear();
    for (auto c : word) {
        if (c == 'b') {
            append(result, 'A');
            append(result, 'b');
        } else if (c == 'B') {
            append(result, 'B');
            append(result, 'a');
        } else {
            append(result, c);
        }
    }
}

}  // namespace

int main() {
    std::string word, image, displacement;
    std::array<std::uint64_t, 2> checked{}, remaining{};
    int j;
    while (std::cin >> j >> word) {
        if ((j != 1 && j != 3) || word.find_first_not_of("aAbB.") != std::string::npos ||
            (word != "." && word.find('.') != std::string::npos)) {
            std::cerr << "Invalid candidate line.\n";
            return 1;
        }
        if (word == ".")
            word.clear();
        auto k = (j - 1) / 2;
        ++checked[k];
        shear(image, word);
        displacement = word;
        if (j == 3)
            append(displacement, 'a');
        appendInverse(displacement, image);
        shear(image, displacement);
        appendInverse(image, displacement);
        if (!image.empty()) {
            ++remaining[k];
            std::cout << j << ' ' << (word.empty() ? "." : word) << '\n';
        }
    }
    if (!std::cin.eof())
        return 1;
    std::cerr << "checked " << checked[0] << ' ' << checked[1] << "; nontrivial candidates "
              << remaining[0] << ' ' << remaining[1] << '\n';
}
