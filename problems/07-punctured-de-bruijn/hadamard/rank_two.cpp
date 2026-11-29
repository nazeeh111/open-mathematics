// Enumerate quadratic feedback tables whose quadratic part has rank two.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

struct Summary {
    std::uint64_t punctured = 0;
    std::uint64_t balanced = 0;
    std::uint64_t multiplier = 0;
    int latest_failure = 0;
    std::array<unsigned, 3> latest_parameters{};
    int latest_correlation = 0;
    std::map<int, std::uint64_t> first_failures;
};

int parity(unsigned value) {
    return std::popcount(value) & 1;
}

unsigned next_state(unsigned n, unsigned state, unsigned a, unsigned b, unsigned c) {
    unsigned tail = state >> 1;
    unsigned feedback = parity(c & tail) ^ (parity(a & tail) & parity(b & tail));
    return tail | (((state ^ feedback) & 1) << (n - 1));
}

int scaled_walsh_return(unsigned n, unsigned t, const std::array<unsigned, 4>& plane) {
    // The first n-1 steps are deterministic. Scale all remaining updates
    // by two, retaining integral path weights.
    const unsigned state_count = 1U << n;
    std::vector<int> current(state_count), next(state_count);
    current[state_count >> 1] = 1;
    for (unsigned step = n; step <= t; ++step) {
        std::fill(next.begin(), next.end(), 0);
        for (unsigned mask = 0; mask < state_count; ++mask) {
            const unsigned shifted = (mask << 1) & (state_count - 1);
            const int weight = current[mask];
            if (weight == 0) {
                continue;
            }
            if (mask < state_count / 2) {
                next[shifted] += 2 * weight;
            } else {
                for (unsigned index = 0; index < plane.size(); ++index) {
                    const unsigned target = shifted ^ 1U ^ (plane[index] << 1);
                    next[target] += index == 3 ? -weight : weight;
                }
            }
        }
        current.swap(next);
    }
    return current[1];
}

Summary enumerate(unsigned n) {
    const unsigned tail_count = 1U << (n - 1);
    const unsigned period = (1U << n) - 1;
    Summary result;
    std::vector<unsigned> symbols(period);
    for (unsigned a = 1; a < tail_count; ++a) {
        for (unsigned b = a + 1; b < tail_count; ++b) {
            if ((a ^ b) < b) {
                continue;
            }
            // A rank-two alternating form has a unique two-dimensional
            // row space. The two smallest nonzero elements give its basis.
            for (unsigned c = 0; c < tail_count; ++c) {
                unsigned state = 1;
                unsigned length = 0;
                do {
                    symbols[length++] = state & 1;
                    state = next_state(n, state, a, b, c);
                } while (state != 1);
                if (length != period) {
                    continue;
                }
                ++result.punctured;
                const std::array<unsigned, 4> plane = {c, c ^ a, c ^ b, c ^ a ^ b};
                const bool balanced = std::find(plane.begin(), plane.end(), 0) == plane.end();
                result.balanced += balanced;
                // If 2D = D+t for the support D of the ones, summing the
                // positions gives t |D| = sum(D) modulo the period.
                unsigned sum = 0;
                for (unsigned index = 0; index < period; ++index) {
                    if (symbols[index]) {
                        sum += index;
                    }
                }
                const unsigned phase = (2 * sum) % period;
                bool multiplier = true;
                for (unsigned index = 0; index < period; ++index) {
                    if (symbols[index] != symbols[(2 * index + period - phase) % period]) {
                        multiplier = false;
                        break;
                    }
                }
                result.multiplier += multiplier;

                int first_failure = 0;
                int failed_correlation = 0;
                for (unsigned lag = n; lag <= period / 2; ++lag) {
                    unsigned distance = 0;
                    unsigned shifted = lag;
                    for (unsigned index = 0; index < period; ++index) {
                        distance += symbols[index] ^ symbols[shifted];
                        if (++shifted == period) {
                            shifted = 0;
                        }
                    }
                    if (lag <= n + 4) {
                        const int direct = int(tail_count) - int(distance);
                        const int divisor = 1 << (lag - n + 1);
                        const int walsh = scaled_walsh_return(n, lag, plane);
                        if (direct * divisor != int(tail_count) * walsh) {
                            throw std::logic_error("Walsh formula disagrees with direct correlation");
                        }
                    }
                    if (distance != tail_count && first_failure == 0) {
                        first_failure = lag;
                        failed_correlation = int(period) - 2 * int(distance);
                    }
                    if (first_failure != 0 && lag >= n + 4) {
                        break;
                    }
                }
                ++result.first_failures[first_failure];
                if (first_failure > result.latest_failure) {
                    result.latest_failure = first_failure;
                    result.latest_parameters = {a, b, c};
                    result.latest_correlation = failed_correlation;
                }
            }
        }
    }
    return result;
}

int main(int argc, char** argv) {
    const unsigned maximum_order = argc > 1 ? unsigned(std::stoi(argv[1])) : 9;
    if (maximum_order < 4 || maximum_order > 12) {
        throw std::invalid_argument("maximum order must be between 4 and 12");
    }
    for (unsigned order = 4; order <= maximum_order; ++order) {
        const auto result = enumerate(order);
        std::cout << "order " << order << " rank-two punctured " << result.punctured
                  << ", balanced feedback " << result.balanced
                  << ", doubling multiplier " << result.multiplier << '\n';
        for (const auto& [lag, count] : result.first_failures) {
            std::cout << "  first failure " << lag << ": " << count << '\n';
        }
        const auto& [a, b, c] = result.latest_parameters;
        std::cout << "  latest witness (" << a << ", " << b << ", " << c
                  << "), correlation " << result.latest_correlation << std::endl;
    }
}
