#include <array>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

using Row = std::array<std::int64_t, 3>;
constexpr std::int64_t prime = 1000000007;

struct Family {
    Row origin;
    Row direction;
};

struct Match {
    std::uint32_t left;
    std::uint32_t right;
    std::uint32_t rank;
};
static_assert(sizeof(Match) == 3 * sizeof(std::uint32_t));

int incidence(const Family& left, const Family& right) {
    const auto& p = left.direction;
    // The minus sign on the right parameter changes its Cramer numerator's
    // sign without changing its vanishing or the consistency conditions.
    const auto& q = right.direction;
    const Row d = {right.origin[0] - left.origin[0],
                   right.origin[1] - left.origin[1],
                   right.origin[2] - left.origin[2]};
    for (auto [i, j] : {std::pair{0, 1}, std::pair{0, 2}, std::pair{1, 2}}) {
        auto minor = (p[i] * q[j] - p[j] * q[i]) % prime;
        if (minor == 0) {
            continue;
        }
        auto x_num = (d[i] * q[j] - d[j] * q[i]) % prime;
        auto y_num = (p[i] * d[j] - p[j] * d[i]) % prime;
        auto k = 3 - i - j;
        if (x_num == 0 || y_num == 0 || (d[k] * minor - p[k] * x_num - q[k] * y_num) % prime) {
            return -1;
        }
        return 2;
    }
    const Row zero = {0, 0, 0};
    if (p == zero && q == zero) {
        return d == zero ? 0 : -1;
    }
    const auto& v = p == zero ? q : p;
    for (auto [i, j] : {std::pair{0, 1}, std::pair{0, 2}, std::pair{1, 2}}) {
        if ((v[i] * d[j] - v[j] * d[i]) % prime) {
            return -1;
        }
    }
    return 1;
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::uint32_t count;
    std::vector<Match> matches;
    while (std::cin >> count) {
        std::vector<Family> bucket(count);
        for (auto& family : bucket) {
            for (auto& position : family.origin) {
                if (!(std::cin >> position)) {
                    return 1;
                }
            }
            for (auto& direction : family.direction) {
                if (!(std::cin >> direction)) {
                    return 1;
                }
            }
        }
        matches.clear();
        for (std::uint32_t i = 0; i < count; ++i) {
            for (std::uint32_t j = i; j < count; ++j) {
                auto rank = incidence(bucket[i], bucket[j]);
                if (rank >= 0) {
                    matches.push_back({i, j, static_cast<std::uint32_t>(rank)});
                }
            }
        }
        auto size = matches.size();
        std::cout.write(reinterpret_cast<const char*>(&size), sizeof(size));
        std::cout.write(reinterpret_cast<const char*>(matches.data()), size * sizeof(Match));
        std::cout.flush();
    }
}
