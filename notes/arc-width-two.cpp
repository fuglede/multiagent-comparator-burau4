#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {

int advance(int lane, int width, int partialShift, int fullShift) {
    if (lane != 0 && lane != width - 1) {
        lane += partialShift;
        if (lane > width - 2) {
            lane -= width - 2;
        }
    }
    lane += fullShift;
    if (lane >= width) {
        lane -= width;
    }
    return lane;
}

bool connectedAndBalanced(int width, int partialShift, int fullShift) {
    int lane = 0;
    for (int step = 1; step <= width; ++step) {
        lane = advance(lane, width, partialShift, fullShift);
        if (step == width / 2 && lane != width - 1) {
            return false;
        }
        if (lane == 0) {
            return step == width;
        }
    }
    throw std::logic_error("Return map did not close within the permutation size.");
}

void verifyWidth(int width) {
    if (width < 4 || width % 2 != 0) {
        throw std::invalid_argument("Use even widths of at least four.");
    }
    long long checked = 0;
    std::vector<std::pair<int, int>> balanced;
    // Odd N means the left side is partial. Even N means the right is.
    const int partialParity = (width / 2) % 2 == 0;
    for (int partial = partialParity; partial < width - 2; partial += 2) {
        for (int full = 1 - partialParity; full < width; full += 2) {
            ++checked;
            if (connectedAndBalanced(width, partial, full)) {
                balanced.emplace_back(partial, full);
            }
        }
    }
    const std::vector<std::pair<int, int>> predicted{{width / 2 - 1, width / 2}};
    if (balanced != predicted) {
        throw std::runtime_error("Unexpected balanced map.");
    }
    std::cout << width << " " << checked << " "
              << balanced.front().first << " " << balanced.front().second << '\n';
}

}  // namespace

int main(int argc, char **argv) {
    try {
        if (argc < 2) {
            throw std::invalid_argument("Provide a maximum even width and optional sample widths.");
        }
        const int maximum = std::stoi(argv[1]);
        for (int width = 4; width <= maximum; width += 2) {
            verifyWidth(width);
        }
        for (int index = 2; index < argc; ++index) {
            verifyWidth(std::stoi(argv[index]));
        }
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
