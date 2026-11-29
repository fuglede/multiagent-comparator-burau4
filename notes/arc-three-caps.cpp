#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

struct Face {
    int arm;
    int depth;
};

struct Chord {
    Face position;
    int direction;
};

struct Tripod {
    std::array<int, 4> boundaries;
    int start;

    int circumference() const {
        return boundaries.back();
    }

    Face locate(int token) const {
        int offset = token - start;
        if (offset < 0)
            offset += circumference();
        if (offset >= circumference())
            offset -= circumference();
        const int arm = offset < boundaries[1] ? 0 : (offset < boundaries[2] ? 1 : 2);
        return {arm, offset - boundaries[arm]};
    }

    int span(int arm) const {
        return boundaries[arm + 1] - boundaries[arm];
    }

    Face locate_gap(int gap) const {
        const auto [arm, offset] = locate(gap);
        return {arm, std::min(offset, span(arm) - offset)};
    }
};

// Follow alpha, crossing the cut by negating each arrival token. The
// two ends of gamma are fixed points of the switch.
bool trace(const Tripod& tripod, std::vector<Chord>& chords, std::vector<int>& signs) {
    const int pairs = tripod.circumference() / 2;
    int token = 0;
    for (int j = 0; j < pairs; ++j) {
        const auto [arm, offset] = tripod.locate(token);
        const int span = tripod.span(arm);
        int arrival = tripod.start + tripod.boundaries[arm + 1] - 1 - offset;
        if (arrival >= tripod.circumference())
            arrival -= tripod.circumference();
        token = arrival == 0 ? 0 : tripod.circumference() - arrival;
        chords[j] = {{arm, std::min(offset, span - 1 - offset)}, 2 * offset < span ? -1 : 1};
        if (token == pairs)
            return j + 1 == pairs;
        assert(token != 0);
        signs[j] = token > pairs ? 1 : -1;
    }
    throw std::logic_error("The open component did not end at the opposite token");
}

int parity(int value) {
    return value % 2 == 0 ? 1 : -1;
}

bool below(const Face& chord, const Face& mark) {
    return chord.arm == mark.arm && chord.depth < mark.depth;
}

bool same_face(const Face& a, const Face& b) {
    return a.depth == b.depth && (a.depth == 0 || a.arm == b.arm);
}

// The relation at the center is C B A = 1. Eliminate C and
// freely reduce in the two remaining meridians.
void read_arm_word(const std::vector<Chord>& chords, std::vector<int>& word) {
    word.clear();
    auto append = [&word](int letter) {
        if (!word.empty() && word.back() == -letter)
            word.pop_back();
        else
            word.push_back(letter);
    };
    for (const auto& [position, direction] : chords) {
        if (position.arm < 2) {
            append(direction * (position.arm + 1));
        } else if (direction > 0) {
            append(-1);
            append(-2);
        } else {
            append(2);
            append(1);
        }
    }
}

bool peripheral_word(const std::vector<int>& word, int arm) {
    std::size_t start = 0;
    std::size_t end = word.size();
    while (start + 1 < end && word[start] == -word[end - 1]) {
        ++start;
        --end;
    }
    if (arm < 2)
        return end - start == 1 && std::abs(word[start]) == arm + 1;
    return end - start == 2 && word[start] * word[start+1] == 2;
}

int mark_weight(int mark, int cap) {
    return mark == cap ? -4 : 1;
}

int chord_weight(const Face& position, const std::array<Face, 5>& marks, int cap) {
    return 1 + below(position, marks[0]) + below(position, marks[1])
             - 5 * below(position, marks[cap]);
}

struct Reference {
    int shift;
    int degree;
};

// Normalize the three leaf windings by their common minimum. A disjoint
// reference has one on each leaf on its terminal side and zero elsewhere.
std::array<Reference, 5> references(const std::vector<Chord>& chords,
                                    const std::array<Face, 5>& marks) {
    std::array<int, 5> windings{};
    for (const auto& [position, direction] : chords) {
        for (int mark = 0; mark < 5; ++mark) {
            if (below(position, marks[mark]))
                windings[mark] += direction;
        }
    }
    const int baseline = *std::min_element(windings.begin() + 2, windings.end());
    std::array<Reference, 5> result;
    for (int cap = 0; cap < 5; ++cap) {
        int degree = mark_weight(1, cap);
        for (int mark = 2; mark < 5; ++mark) {
            const int wind = windings[mark] - baseline;
            assert(wind == 0 || wind == 1);
            degree += mark_weight(mark, cap) * wind;
        }
        result[cap] = {mark_weight(0, cap) * (windings[0] - baseline), degree};
    }
    return result;
}

bool matches_minus_one_jet(const std::vector<Chord>& chords, const std::vector<int>& signs,
                           const std::array<Face, 5>& marks, int cap, const Reference& ref) {
    int degree = 0;
    long long interior = 0;
    long long interior_derivative = 0;
    for (std::size_t j = 0; j < chords.size(); ++j) {
        const auto& [position, direction] = chords[j];
        degree += direction * chord_weight(position, marks, cap);
        if (j < signs.size()) {
            const int signed_parity = signs[j] * parity(degree);
            interior += signed_parity;
            interior_derivative -= static_cast<long long>(degree) * signed_parity;
        }
    }
    const int a = mark_weight(0, cap);
    const int b = mark_weight(1, cap);
    const int A = 1 - parity(a);
    const int B = 1 - parity(b);
    const int dA = a * parity(a);
    const int dB = b * parity(b);
    const long long value = B + A * parity(degree) + A * B * interior;
    const long long derivative = dB + (dA - degree * A) * parity(degree)
                                 + (dA * B + A * dB) * interior + A * B * interior_derivative;
    const int reference_value = B + A * parity(ref.degree);
    const int reference_derivative = dB + (dA - ref.degree * A) * parity(ref.degree);
    return value == parity(ref.shift) * reference_value
        && derivative == parity(ref.shift) * (reference_derivative - ref.shift * reference_value);
}

// The first two roles are the endpoints. The remaining roles are the
// leaves, in the cyclic order of the three stacks.
struct Pairing {
    long long derivative_minus_one;
    bool target;
    int disjoint_gap;
    int low;
    int high;
};

Pairing pairing(const std::vector<Chord>& chords, const std::vector<int>& signs,
                const std::array<Face, 5>& marks, int cap,
                std::vector<int>& degrees, int* coefficients) {
    const int length = static_cast<int>(chords.size());
    const int start_weight = mark_weight(0, cap);
    const int end_weight = mark_weight(1, cap);
    int degree = 0;
    int raw_low = std::min(0, end_weight);
    int raw_high = std::max(0, end_weight);
    for (int j = 0; j < length; ++j) {
        const auto& [position, direction] = chords[j];
        degree += direction * chord_weight(position, marks, cap);
        degrees[j] = degree;
        raw_low = std::min(raw_low, degree + std::min(0, start_weight));
        raw_high = std::max(raw_high, degree + std::max(0, start_weight));
        if (j + 1 < length) {
            raw_low = std::min(raw_low, degree + std::min(0, start_weight) + std::min(0, end_weight));
            raw_high = std::max(raw_high, degree + std::max(0, start_weight) + std::max(0, end_weight));
        }
    }
    std::fill(coefficients + raw_low, coefficients + raw_high + 1, 0);
    ++coefficients[0];
    --coefficients[end_weight];
    ++coefficients[degree];
    --coefficients[degree + start_weight];
    for (int j = 0; j + 1 < length; ++j) {
        const int d = degrees[j];
        const int sign = signs[j];
        coefficients[d] += sign;
        coefficients[d + start_weight] -= sign;
        coefficients[d + end_weight] -= sign;
        coefficients[d + start_weight + end_weight] += sign;
    }
    const int target_exponent = start_weight + end_weight;
    int low = raw_low;
    int high = raw_high;
    while (coefficients[low] == 0)
        ++low;
    while (coefficients[high] == 0)
        --high;
    int support = 0;
    long long derivative_minus_one = 0;
    for (int d = low; d <= high; ++d) {
        const int coefficient = coefficients[d];
        support += coefficient != 0;
        derivative_minus_one -= static_cast<long long>(d) * parity(d) * coefficient;
    }
    const int low_sign = target_exponent > 0 ? 1 : -1;
    const bool target = support == 2 && high - low == std::abs(target_exponent)
                        && coefficients[low] == low_sign && coefficients[high] == -low_sign;
    int disjoint_gap = 0;
    if (cap >= 2 && support == 4 && high - low >= 3
        && coefficients[low] == 1 && coefficients[low+1] == -1
        && coefficients[high-1] == 1 && coefficients[high] == -1)
        disjoint_gap = high - low - 1;
    return {derivative_minus_one, target, disjoint_gap, low, high};
}

bool matches_reference(const Pairing& pairing, const int* coefficients, int cap, const Reference& ref) {
    const int a = mark_weight(0, cap);
    const int b = mark_weight(1, cap);
    const std::array<int, 4> degrees{ref.shift, ref.shift + b,
                                     ref.shift + ref.degree, ref.shift + ref.degree + a};
    const auto [low, high] = std::minmax_element(degrees.begin(), degrees.end());
    for (int d = std::min(pairing.low, *low); d <= std::max(pairing.high, *high); ++d) {
        const int expected = (d == degrees[0]) - (d == degrees[1]) + (d == degrees[2]) - (d == degrees[3]);
        if ((pairing.low <= d && d <= pairing.high ? coefficients[d] : 0) != expected)
            return false;
    }
    return true;
}

int slope(const std::vector<Chord>& chords, const std::vector<int>& signs,
          const std::array<Face, 5>& marks, int cap) {
    const int length = static_cast<int>(chords.size());
    int degree = 0;
    int sum = 1;
    for (int j = 0; j < length; ++j) {
        const auto& [position, direction] = chords[j];
        const int weight = 1 + below(position, marks[0]) + below(position, marks[1])
                             - 5 * below(position, marks[cap]);
        degree += direction * weight;
        if (j + 1 < length)
            sum += 2 * signs[j] * parity(degree);
    }
    return sum + parity(degree);
}

// Reversing the endpoints adds m to every token. Reflecting the
// circle sends a block boundary b to 1-b because blocks include
// their first token and stop just before the next boundary.
int orbit_size(int pairs, const std::array<int, 3>& original) {
    const int circumference = 2 * pairs;
    std::array<std::array<int, 3>, 4> orbit{};
    orbit[0] = original;
    for (int transformation = 1; transformation < 4; ++transformation) {
        auto& image = orbit[transformation];
        for (int j = 0; j < 3; ++j) {
            const int b = original[j];
            const int shifted = (transformation & 1) ? b + pairs : b;
            int token = (transformation & 2) ? 1 - shifted : shifted;
            if (token < 0)
                token += circumference;
            if (token < 0)
                token += circumference;
            if (token >= circumference)
                token -= circumference;
            image[j] = token;
        }
        std::sort(image.begin(), image.end());
        if (image < original)
            return 0;
    }
    std::sort(orbit.begin(), orbit.end());
    return static_cast<int>(std::unique(orbit.begin(), orbit.end()) - orbit.begin());
}

bool search(int pairs, bool companion) {
    std::vector<Chord> chords(pairs);
    std::vector<int> signs(pairs - 1), degrees(pairs);
    std::vector<int> arm_word;
    arm_word.reserve(2 * pairs);
    std::vector<int> buffer(8 * pairs + 13);
    int* const coefficients = buffer.data() + 4 * pairs + 6;
    long long matchings = 0;
    long long parity_matches = 0;
    long long all_slopes = 0;
    long long common_endpoint_faces = 0;
    long long trivial_words = 0;
    long long all_leaf_derivatives = 0;
    long long trivial_with_derivatives = 0;
    long long all_leaf_pairings = 0;
    long long all_pairings = 0;
    long long disjoint_profiles = 0;
    long long peripheral_profiles = 0;
    long long peripheral_endpoint_jets = 0;
    long long peripheral_leaf_jets = 0;
    long long peripheral_joint_jets = 0;
    long long peripheral_joint_profiles = 0;

    for (int a = 1; a + 1 < pairs; ++a) {
        for (int b = 1; a + b < pairs; ++b) {
            const int c = pairs - a - b;
            for (int start = 0; start < 2 * c; ++start) {
                const int multiplicity = orbit_size(pairs, {start, start + 2*a, start + 2*(a+b)});
                if (!multiplicity)
                    continue;
                const Tripod tripod{{0, 2*a, 2*(a+b), 2*pairs}, start};
                if (!trace(tripod, chords, signs))
                    continue;
                matchings += multiplicity;
                const std::array<Face, 5> marks = {
                    tripod.locate_gap(1), tripod.locate_gap(pairs + 1), Face{0, a}, Face{1, b}, Face{2, c}
                };
                const int endpoint_parity = (marks[0].depth + marks[1].depth) % 2;
                int matching_parities = 0;
                int odd_gap_cap = -1;
                for (int cap = 2; cap <= 4; ++cap) {
                    if (marks[cap].depth % 2 == endpoint_parity) {
                        ++matching_parities;
                        odd_gap_cap = cap;
                    }
                }
                if (matching_parities != (companion ? 1 : 3))
                    continue;
                parity_matches += multiplicity;
                bool slopes_match = true;
                for (int cap = 2; cap <= 4 && slopes_match; ++cap) {
                    const int expected = companion && cap != odd_gap_cap ? 2 : 0;
                    slopes_match = std::abs(slope(chords, signs, marks, cap)) == expected;
                }
                if (!slopes_match)
                    continue;
                all_slopes += multiplicity;
                if (companion) {
                    read_arm_word(chords, arm_word);
                    const bool peripheral = peripheral_word(arm_word, odd_gap_cap - 2);
                    peripheral_profiles += peripheral * multiplicity;
                    bool matches = true;
                    for (int cap = 2; cap <= 4 && matches; ++cap) {
                        const int expected = cap == odd_gap_cap ? 3 : 2;
                        matches = pairing(chords, signs, marks, cap, degrees, coefficients).disjoint_gap
                                  == expected;
                    }
                    if (matches) {
                        disjoint_profiles += multiplicity;
                        std::cout << "companion candidate " << a << ' ' << b << ' ' << c << ' ' << start
                                  << " gap three cap " << odd_gap_cap - 2
                                  << " peripheral word " << peripheral << '\n';
                    }
                    if (peripheral) {
                        const auto ref = references(chords, marks);
                        bool leaves = true;
                        bool endpoints = true;
                        for (int cap = 0; cap < 5; ++cap) {
                            const bool jet = matches_minus_one_jet(chords, signs, marks, cap, ref[cap]);
                            (cap < 2 ? endpoints : leaves) &= jet;
                        }
                        peripheral_endpoint_jets += endpoints * multiplicity;
                        peripheral_leaf_jets += leaves * multiplicity;
                        peripheral_joint_jets += (endpoints && leaves) * multiplicity;
                        bool exact = endpoints && leaves;
                        int first_failed_cap = -1;
                        for (int cap = 0; cap < 5 && exact; ++cap) {
                            const auto actual = pairing(chords, signs, marks, cap, degrees, coefficients);
                            exact = matches_reference(actual, coefficients, cap, ref[cap]);
                            if (!exact)
                                first_failed_cap = cap;
                        }
                        if (endpoints && leaves) {
                            std::cout << "companion jet match " << a << ' ' << b << ' ' << c << ' ' << start
                                      << " first failed cap " << first_failed_cap << '\n';
                        }
                        peripheral_joint_profiles += exact * multiplicity;
                    }
                    continue;
                }
                const Face before_start = tripod.locate_gap(0);
                const Face before_end = tripod.locate_gap(pairs);
                const bool shared_face = same_face(marks[0], marks[1]) || same_face(marks[0], before_end)
                                         || same_face(before_start, marks[1]) || same_face(before_start, before_end);
                common_endpoint_faces += shared_face * multiplicity;
                read_arm_word(chords, arm_word);
                const bool trivial = arm_word.empty();
                trivial_words += trivial * multiplicity;

                bool leaf_derivatives = true;
                bool leaf_pairings = true;
                for (int cap = 2; cap <= 4; ++cap) {
                    const auto result = pairing(chords, signs, marks, cap, degrees, coefficients);
                    // At -1 the numerator is (1-t) times the leaf pairing.
                    leaf_derivatives &= std::abs(result.derivative_minus_one) == 2;
                    leaf_pairings &= result.target;
                }
                all_leaf_derivatives += leaf_derivatives * multiplicity;
                trivial_with_derivatives += (trivial && leaf_derivatives) * multiplicity;
                if (trivial) {
                    std::cout << "arm word candidate " << a << ' ' << b << ' ' << c << ' ' << start
                              << " leaf derivatives " << leaf_derivatives << '\n';
                }
                if (leaf_pairings) {
                    all_leaf_pairings += multiplicity;
                    const bool endpoint_pairings = pairing(chords, signs, marks, 0, degrees, coefficients).target
                                                   && pairing(chords, signs, marks, 1, degrees, coefficients).target;
                    all_pairings += endpoint_pairings * multiplicity;
                    std::cout << "axis candidate " << a << ' ' << b << ' ' << c << ' ' << start
                              << " endpoint pairings " << endpoint_pairings << '\n';
                }
            }
        }
    }
    if (companion) {
        std::cout << "companion crossings " << pairs - 1 << " matchings " << matchings
                  << " parity " << parity_matches << " capped " << all_slopes << " profiles "
                  << disjoint_profiles << " peripheral words " << peripheral_profiles
                  << " endpoint jets " << peripheral_endpoint_jets << " leaf jets " << peripheral_leaf_jets
                  << " joint jets " << peripheral_joint_jets << " joint profiles " << peripheral_joint_profiles
                  << std::endl;
        return false;
    }
    std::cout << "crossings " << pairs - 1 << " matchings " << matchings << " parity " << parity_matches
              << " capped " << all_slopes << " trivial words " << trivial_words
              << " derivative " << all_leaf_derivatives << " both " << trivial_with_derivatives
              << " leaf axes " << all_leaf_pairings << " five axes " << all_pairings
              << " common endpoint face " << common_endpoint_faces << std::endl;
    return all_leaf_pairings != 0;
}

int main(int argc, char** argv) {
    const bool companion = argc == 4 && std::string(argv[1]) == "--companion";
    if (argc != 3 && !companion) {
        std::cerr << "Usage: arc-three-caps [--companion] MINIMUM_CROSSINGS MAXIMUM_CROSSINGS\n";
        return 2;
    }
    try {
        const int minimum = std::stoi(argv[companion ? 2 : 1]);
        const int maximum = std::stoi(argv[companion ? 3 : 2]);
        if (minimum < 0 || maximum < minimum || maximum > 10000)
            throw std::invalid_argument("Require 0 <= MINIMUM_CROSSINGS <= MAXIMUM_CROSSINGS <= 10000");
        for (int crossings = std::max(2, minimum); crossings <= maximum; ++crossings) {
            if (search(crossings + 1, companion))
                return 1;
        }
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
