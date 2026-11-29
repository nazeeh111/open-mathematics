#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int degree = 11;
constexpr int period = (1 << degree) - 1;
constexpr int target_weight = (period + 1) / 2;
constexpr int word_count = (period + 63) / 64;
using Bits = std::array<uint64_t, word_count>;

constexpr int modulus = (1 << degree) | (1 << 2) | 1;

std::array<int, period> field_powers() {
    std::array<int, period> powers{};
    std::array<bool, period + 1> seen{};
    int x = 1;
    for (auto& element : powers) {
        if (x == 0 || seen[x]) throw std::logic_error("Nonprimitive modulus");
        seen[x] = true;
        element = x;
        x <<= 1;
        if (x > period) x ^= modulus;
    }
    if (x != 1) throw std::logic_error("Incomplete field cycle");
    return powers;
}

struct TraceTerm {
    int exponent;
    Bits bits;
};

std::vector<TraceTerm> trace_terms() {
    const auto powers = field_powers();
    std::array<bool, period> seen{};
    std::vector<TraceTerm> terms;
    for (int e = 1; e < period; ++e) {
        if (seen[e]) continue;
        int conjugate = e;
        int orbit_size = 0;
        do {
            seen[conjugate] = true;
            conjugate = (conjugate * 2) % period;
            ++orbit_size;
        } while (conjugate != e);
        if (orbit_size != degree) throw std::logic_error("Unexpected coset size");
        TraceTerm term{e, {}};
        for (int i = 0; i < period; ++i) {
            int j = (e * i) % period;
            int trace = 0;
            for (int k = 0; k < degree; ++k) {
                trace ^= powers[j];
                j = (j * 2) % period;
            }
            if (trace != 0 && trace != 1) throw std::logic_error("Trace escaped F_2");
            term.bits[i / 64] |= uint64_t(trace) << (i % 64);
        }
        terms.push_back(term);
    }
    return terms;
}

int weight(const Bits& bits) {
    int count = 0;
    for (auto word : bits) count += std::popcount(word);
    return count;
}

int xor_weight(const Bits& bits, const Bits& shifted) {
    int count = 0;
    for (int i = 0; i < word_count; ++i) count += std::popcount(bits[i] ^ shifted[i]);
    return count;
}

void shift_once(Bits& bits) {
    const auto head = bits[0] & 1;
    for (int i = 0; i < word_count - 1; ++i)
        bits[i] = (bits[i] >> 1) | (bits[i + 1] << 63);
    bits.back() = (bits.back() >> 1) | (head << ((period - 1) % 64));
}

bool ideal(const Bits& bits) {
    Bits shifted = bits;
    for (int lag = 1; lag <= period / 2; ++lag) {
        shift_once(shifted);
        if (xor_weight(bits, shifted) != target_weight) return false;
    }
    return true;
}

int bit_at(const Bits& bits, int index) {
    return (bits[index / 64] >> (index % 64)) & 1;
}

bool punctured(const Bits& bits, int d) {
    std::array<bool, period + 1> seen{};
    int index = 0;
    int window = 0;
    for (int i = 0; i < period + degree - 1; ++i) {
        window = ((window << 1) | bit_at(bits, index)) & period;
        index = (index + d) % period;
        if (i < degree - 1) continue;
        if (window == 0 || seen[window]) return false;
        seen[window] = true;
    }
    return true;
}

bool linear_feedback(const Bits& bits, int d) {
    int index = 0;
    int window = 0;
    int mask = 0;
    std::array<int, period + 1> feedback{};
    for (int i = 0; i < period + degree; ++i) {
        const int next = bit_at(bits, index);
        if (i >= degree) {
            feedback[window] = next;
            if (std::has_single_bit(unsigned(window)) && next) mask |= window;
        }
        window = ((window << 1) | next) & period;
        index = (index + d) % period;
    }
    for (int state = 1; state <= period; ++state)
        if (feedback[state] != std::popcount(unsigned(state & mask)) % 2) return false;
    return true;
}

struct Counts {
    uint64_t subsets = 0;
    uint64_t balanced = 0;
    uint64_t ideal = 0;
    uint64_t units = 0;
    uint64_t punctured = 0;
    uint64_t linear = 0;
};

class Search {
public:
    explicit Search(int size)
        : max_size(size), terms(trace_terms()), counts(max_size + 1) {}

    void run() {
        std::cout << "period=" << period << " field=" << modulus
                  << " nonzero_cosets=" << terms.size() << '\n';
        verify_known();
        support.push_back(1);
        visit(terms.front().bits, 1);
        for (int size = 1; size <= max_size; ++size) {
            const auto& row = counts[size];
            std::cout << "terms=" << size << " subsets=" << row.subsets
                      << " balanced=" << row.balanced << " ideal=" << row.ideal
                      << " unit_decimations=" << row.units << " punctured=" << row.punctured
                      << " linear=" << row.linear << '\n';
        }
    }

private:
    void verify_known() const {
        Bits wg{};
        for (int e : {1, 17, 137, 121, 143}) {
            int representative = e;
            int conjugate = (2 * e) % period;
            while (conjugate != e) {
                if (conjugate < representative) representative = conjugate;
                conjugate = (2 * conjugate) % period;
            }
            for (const TraceTerm& term : terms) {
                if (term.exponent != representative) continue;
                for (int i = 0; i < word_count; ++i) wg[i] ^= term.bits[i];
            }
        }
        if (weight(wg) != target_weight || !ideal(wg) || punctured(wg, 1))
            throw std::logic_error("WG trace control failed");
    }

    void visit(const Bits& bits, size_t next) {
        auto& row = counts[support.size()];
        ++row.subsets;
        if (weight(bits) == target_weight) {
            ++row.balanced;
            if (ideal(bits)) report(bits, row);
        }
        if (support.size() == size_t(max_size)) return;
        for (size_t j = next; j < terms.size(); ++j) {
            Bits extended{};
            for (int i = 0; i < word_count; ++i) extended[i] = bits[i] ^ terms[j].bits[i];
            support.push_back(terms[j].exponent);
            visit(extended, j + 1);
            support.pop_back();
        }
    }

    void report(const Bits& bits, Counts& row) {
        ++row.ideal;
        std::cout << "IDEAL support";
        for (int e : support) std::cout << ' ' << e;
        int punctured_count = 0;
        int linear_count = 0;
        std::vector<int> nonlinear_decimations;
        for (int d = 1; d < period; ++d) {
            if (std::gcd(d, period) != 1) continue;
            ++row.units;
            if (!punctured(bits, d)) continue;
            ++punctured_count;
            if (linear_feedback(bits, d)) ++linear_count;
            else nonlinear_decimations.push_back(d);
        }
        row.punctured += punctured_count;
        row.linear += linear_count;
        std::cout << " punctured=" << punctured_count << " linear=" << linear_count;
        for (int d : nonlinear_decimations) std::cout << " COUNTEREXAMPLE_DECIMATION=" << d;
        std::cout << std::endl;
    }

    int max_size;
    std::vector<TraceTerm> terms;
    std::vector<Counts> counts;
    std::vector<int> support;
};
} // namespace

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "Usage: search MAX_TERMS (1 through 5)\n";
        return 2;
    }
    const int n = std::stoi(argv[1]);
    if (n < 1 || n > 5) {
        std::cerr << "MAX_TERMS must be 1 through 5\n";
        return 2;
    }
    Search(n).run();
}
