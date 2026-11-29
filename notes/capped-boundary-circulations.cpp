// Use pairs of free deletion partitions to compute integral circulation lattices.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <optional>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Mask = std::uint64_t;
using Run = std::pair<int, Mask>;
using Partition = std::vector<Mask>;
using PartitionPair = std::array<Partition, 2>;
using Basis = std::vector<std::vector<signed char>>;

void append_run(std::vector<Run>& result, Run run) {
    if (!result.empty() && result.back().first == run.first)
        result.back().second |= run.second;
    else
        result.push_back(run);
}

void canonical_runs(std::vector<Run>& runs) {
    if (runs.size() > 1 && runs.front().first == runs.back().first) {
        runs.front().second |= runs.back().second;
        runs.pop_back();
    }
    std::rotate(runs.begin(), std::min_element(runs.begin(), runs.end()), runs.end());
}

class DeletionPartitions {
    std::map<std::vector<Run>, std::vector<PartitionPair>> memo;

public:
    DeletionPartitions() {
        memo[{}] = {PartitionPair{}};
    }

    const std::vector<PartitionPair>& get(const std::vector<Run>& runs) {
        auto [entry, fresh] = memo.try_emplace(runs);
        if (!fresh)
            return entry->second;

        std::array<int, 2> count{};
        for (const auto& [color, mask] : runs)
            count[color] += std::popcount(mask);
        if (count[0] == 1 || count[1] == 1)
            return entry->second;

        std::set<PartitionPair> distinct;
        std::vector<Run> remaining;
        for (std::size_t i = 0; i < runs.size(); ++i) {
            const auto [color, mask] = runs[i];
            if (std::has_single_bit(mask))
                continue;
            remaining.clear();
            for (std::size_t j = 0; j < runs.size(); ++j)
                if (i != j)
                    append_run(remaining, runs[j]);
            canonical_runs(remaining);
            for (const auto& rest : get(remaining)) {
                auto restrictions = rest;
                auto& blocks = restrictions[color];
                blocks.insert(std::lower_bound(blocks.begin(), blocks.end(), mask), mask);
                distinct.insert(std::move(restrictions));
            }
        }
        entry->second.assign(distinct.begin(), distinct.end());
        return entry->second;
    }
};

int root(std::vector<int>& parent, int x) {
    if (parent[x] != x)
        parent[x] = root(parent, parent[x]);
    return parent[x];
}

struct ForestEdge {
    int endpoint;
    int position;
    signed char sign;
};

bool path(const std::vector<std::vector<ForestEdge>>& forest, int here, int goal,
          int previous, std::vector<signed char>& coordinates) {
    if (here == goal)
        return true;
    for (const auto& edge : forest[here]) {
        if (edge.endpoint != previous && path(forest, edge.endpoint, goal, here, coordinates)) {
            coordinates[edge.position] = edge.sign;
            return true;
        }
    }
    return false;
}

std::optional<Basis> flow_basis(const Partition& left, const Partition& right) {
    Mask support = 0;
    for (Mask mask : left)
        support |= mask;
    const int count = std::popcount(support);
    assert(support == (Mask(1) << count) - 1);
    std::vector<int> source(count, -1), target(count, -1);
    for (std::size_t v = 0; v < left.size(); ++v)
        for (Mask mask = left[v]; mask; mask &= mask - 1)
            source[std::countr_zero(mask)] = static_cast<int>(v);
    for (std::size_t v = 0; v < right.size(); ++v)
        for (Mask mask = right[v]; mask; mask &= mask - 1)
            target[std::countr_zero(mask)] = static_cast<int>(left.size() + v);

    std::vector<int> parent(left.size() + right.size());
    std::iota(parent.begin(), parent.end(), 0);
    std::vector<std::vector<ForestEdge>> forest(parent.size());
    Basis basis;
    Mask used = 0;
    for (int i = 0; i < count; ++i) {
        const int u = source[i], v = target[i];
        assert(u >= 0 && v >= 0);
        const int r = root(parent, u), s = root(parent, v);
        if (r != s) {
            parent[r] = s;
            forest[u].push_back({v, i, 1});
            forest[v].push_back({u, i, -1});
        } else {
            auto& vector = basis.emplace_back(count, 0);
            const bool connected = path(forest, v, u, -1, vector);
            assert(connected);
            vector[i] = 1;
            for (int j = 0; j < count; ++j)
                if (vector[j] != 0)
                    used |= Mask(1) << j;
        }
    }
    if (used != support)
        return std::nullopt;
    return basis;
}

class LatticeSearch {
    DeletionPartitions partitions;
    std::map<PartitionPair, std::optional<Basis>> flow_cache;

    const std::optional<Basis>& combine(const Partition& a, const Partition& b) {
        const auto key = a < b ? PartitionPair{a,b} : PartitionPair{b,a};
        auto [entry, fresh] = flow_cache.try_emplace(key);
        if (fresh)
            entry->second = flow_basis(key[0], key[1]);
        return entry->second;
    }

    const std::vector<PartitionPair>& project(const std::string& colors, int p, int q) {
        std::array<int,2> next{};
        std::vector<Run> runs;
        for (char digit : colors) {
            const int color = digit - '0';
            if (color != p && color != q)
                continue;
            const int projected = color == p ? 0 : 1;
            append_run(runs, {projected, Mask(1) << next[projected]++});
        }
        canonical_runs(runs);
        return partitions.get(runs);
    }

public:
    std::set<Basis> find(const std::string& colors) {
        const auto& p01 = project(colors, 0, 1);
        const auto& p02 = project(colors, 0, 2);
        const auto& p12 = project(colors, 1, 2);
        std::set<Basis> result;
        std::array<std::vector<std::size_t>, 3> positions;
        for (std::size_t i = 0; i < colors.size(); ++i)
            positions[colors[i] - '0'].push_back(i);
        for (const auto& a : p01) {
            for (const auto& b : p02) {
                const auto& first = combine(a[0], b[0]);
                if (!first)
                    continue;
                for (const auto& c : p12) {
                    const auto& second = combine(a[1], c[0]);
                    if (!second)
                        continue;
                    const auto& third = combine(b[1], c[1]);
                    if (!third)
                        continue;
                    Basis lattice;
                    const std::array<const Basis*, 3> axes{&*first, &*second, &*third};
                    for (int color = 0; color < 3; ++color) {
                        for (const auto& local : *axes[color]) {
                            auto& vector = lattice.emplace_back(colors.size(), 0);
                            for (std::size_t i = 0; i < local.size(); ++i)
                                vector[positions[color][i]] = local[i];
                        }
                    }
                    std::sort(lattice.begin(), lattice.end());
                    result.insert(std::move(lattice));
                }
            }
        }
        return result;
    }
};

int main() {
    LatticeSearch search;
    std::string colors;
    std::size_t patterns = 0, lattices = 0;
    while (std::cin >> colors) {
        if (colors.size() >= 63 || colors.find_first_not_of("012") != std::string::npos
            || colors.find('0') == std::string::npos || colors.find('1') == std::string::npos
            || colors.find('2') == std::string::npos)
            throw std::invalid_argument("Expected a word using all three colors of length below 63");
        auto result = search.find(colors);
        for (const auto& basis : result) {
            std::cout << colors;
            for (const auto& vector : basis) {
                std::cout << ' ';
                for (signed char value : vector)
                    std::cout << "-.+"[value+1];
            }
            std::cout << '\n';
        }
        ++patterns;
        lattices += result.size();
    }
    std::cerr << "patterns " << patterns << " lattices " << lattices << '\n';
}
