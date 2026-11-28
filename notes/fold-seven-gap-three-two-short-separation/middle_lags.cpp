#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

struct MiddleSearch {
    const int maximum_lag;
    std::vector<int> target;
    std::vector<int> expected_coefficients;
    std::vector<int> expected_gaps;
    std::vector<int> coefficients;
    std::vector<int> gaps;
    std::uint64_t tested = 0;
    std::uint64_t matched = 0;

    MiddleSearch(const std::vector<int>& block, int lag)
        : maximum_lag(lag), target(lag + 1) {
        for (int i = 0; i < static_cast<int>(block.size()); ++i) {
            for (int j = i; j < static_cast<int>(block.size()) && j-i <= lag; ++j) {
                target[j-i] += block[i]*block[j];
            }
        }
        int previous = -1;
        int sign = block.front() < 0 ? -1 : 1;
        for (int i = 0; i < static_cast<int>(block.size()); ++i) {
            if (block[i] == 0) {
                continue;
            }
            expected_coefficients.push_back(sign*block[i]);
            if (previous >= 0) {
                expected_gaps.push_back(i-previous);
                assert(i-previous <= maximum_lag);
            }
            previous = i;
        }
    }

    void check_lags() {
        std::vector<int> lags(maximum_lag + 1);
        for (int i = 0; i < static_cast<int>(coefficients.size()); ++i) {
            int distance = 0;
            for (int j = i+1; j < static_cast<int>(coefficients.size()); ++j) {
                distance += gaps[j-1];
                if (distance > maximum_lag) {
                    break;
                }
                lags[distance] += coefficients[i]*coefficients[j];
            }
        }
        ++tested;
        for (int lag = 1; lag <= maximum_lag; ++lag) {
            if (lags[lag] != target[lag]) {
                return;
            }
        }
        assert(coefficients == expected_coefficients && gaps == expected_gaps);
        ++matched;
    }

    void choose_nonadjacent_gaps(int index) {
        if (index == static_cast<int>(gaps.size())) {
            check_lags();
            return;
        }
        if (gaps[index] == 1) {
            choose_nonadjacent_gaps(index+1);
            return;
        }
        for (int gap = 2; gap <= maximum_lag+1; ++gap) {
            gaps[index] = gap;
            choose_nonadjacent_gaps(index+1);
        }
        gaps[index] = 0;
    }

    void choose_adjacent_gaps(int index, int lag_one) {
        if (index == static_cast<int>(gaps.size())) {
            if (lag_one == target[1]) {
                choose_nonadjacent_gaps(0);
            }
            return;
        }
        gaps[index] = 1;
        choose_adjacent_gaps(index+1, lag_one+coefficients[index]*coefficients[index+1]);
        gaps[index] = 0;
        choose_adjacent_gaps(index+1, lag_one);
    }

    void choose_coefficients(int remaining_weight) {
        if (remaining_weight == 0) {
            gaps.resize(coefficients.size()-1);
            choose_adjacent_gaps(0, 0);
            return;
        }
        for (int magnitude = 1; magnitude*magnitude <= remaining_weight; ++magnitude) {
            for (int sign : {1, -1}) {
                if (coefficients.empty() && sign < 0) {
                    continue;
                }
                coefficients.push_back(sign*magnitude);
                choose_coefficients(remaining_weight-magnitude*magnitude);
                coefficients.pop_back();
            }
        }
    }
};

void verify(char name, const std::vector<int>& block, int maximum_lag, std::uint64_t expected_count) {
    MiddleSearch search(block, maximum_lag);
    search.choose_coefficients(search.target[0]);
    assert(search.tested == expected_count && search.matched == 1);
    std::cout << name << ": weight " << search.target[0] << ", lag " << maximum_lag
              << ", tested " << search.tested << ", compatible " << search.matched << '\n';
}

int main() {
    verify('C', {-1, 0, 0, 2, 0, 0, -1}, 9, 2007722);
    verify('D', {-1, 0, 1, 0, 1, 0, -1}, 8, 4193);
    verify('E', {1, 1, 0, -1, -2, -1, 0, 1, 1}, 6, 150646);
}
