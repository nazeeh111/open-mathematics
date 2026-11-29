#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Bits = std::vector<uint8_t>;

class Field {
public:
    Field(int degree) : n(degree), order((1 << degree) - 1),
                        exp(order), log(order + 1) {
        // Search odd monic moduli until X visits every nonzero residue.
        // Full period itself certifies that the residue ring is a field.
        for (modulus = (order + 1) | 1; modulus <= 2 * order + 1; modulus += 2) {
            int x = 1;
            int i = 0;
            do {
                exp[i] = x;
                log[x] = i;
                x <<= 1;
                if (x & (order + 1)) x ^= modulus;
                ++i;
            } while (x != 1 && x != 0 && i < order);
            if (i == order && x == 1) return;
        }
        throw std::logic_error("No primitive modulus found");
    }

    int power(int x, int r) const {
        if (!x) return 0;
        return exp[(int64_t(log[x]) * r) % order];
    }

    int trace(int x, int step, int count) const {
        int result = 0;
        for (int i = 0; i < count; ++i) {
            result ^= x;
            x = power(x, 1 << step);
        }
        return result;
    }

    int n, order, modulus;
    std::vector<int> exp, log;
};

std::vector<int> decimations(int order) {
    std::vector<bool> seen(order);
    std::vector<int> result;
    for (int d = 1; d < order; ++d) {
        if (seen[d] || std::gcd(d, order) != 1) continue;
        result.push_back(d);
        int doubled = d;
        do {
            seen[doubled] = seen[order - doubled] = true;
            doubled = (2 * doubled) % order;
        } while (doubled != d);
    }
    return result;
}

class WindowSearch {
public:
    WindowSearch(const Field& field)
        : n(field.n), order(field.order), decs(decimations(order)),
          stamps(order + 1) {}

    void test(const Bits& sequence, const char* family, int m = 0, int r = 0) {
        if (std::count(sequence.begin(), sequence.end(), 1) != (order + 1) / 2)
            throw std::logic_error("Unexpected weight");
        if (n <= 11) {
            for (int d = 1; d < order; ++d) {
                int disagreements = 0;
                for (int i = 0; i < order; ++i)
                    disagreements += sequence[i] != sequence[(i + d) % order];
                if (disagreements != (order + 1) / 2)
                    throw std::logic_error("Unexpected autocorrelation");
            }
        }
        int pass = 0;
        for (int d : decs) {
            if (!punctured(sequence, d)) continue;
            ++pass;
            std::cout << "PASS n=" << n << " family=" << family << " m=" << m
                      << " r=" << r << " decimation=" << d
                      << " linear=" << linear_feedback(sequence, d) << '\n';
        }
        std::cout << "n=" << n << " family=" << family << " m=" << m
                  << " r=" << r << " tested=" << decs.size()
                  << " passed=" << pass << std::endl;
        if ((family == std::string("m-sequence")) && pass != int(decs.size()))
            throw std::logic_error("m-sequence positive control failed");
    }

private:
    bool linear_feedback(const Bits& sequence, int d) const {
        int mask = 0;
        int window = 0;
        int index = 0;
        for (int i = 0; i < n; ++i) {
            window = (window << 1) | sequence[index];
            index = (index + d) % order;
        }
        std::vector<int> next_bit(order + 1);
        for (int i = 0; i < order; ++i) {
            next_bit[window] = sequence[index];
            if (std::has_single_bit(unsigned(window)) && sequence[index]) mask |= window;
            window = ((window << 1) | sequence[index]) & order;
            index = (index + d) % order;
        }
        for (int state = 1; state <= order; ++state)
            if (next_bit[state] != (std::popcount(unsigned(state & mask)) % 2)) return false;
        return true;
    }

    bool punctured(const Bits& sequence, int d) {
        ++stamp;
        int window = 0;
        int index = 0;
        for (int i = 0; i < n - 1; ++i) {
            window = (window << 1) | sequence[index];
            index += d;
            if (index >= order) index -= order;
        }
        for (int i = 0; i < order; ++i) {
            window = ((window << 1) | sequence[index]) & order;
            if (window == 0 || stamps[window] == stamp) return false;
            stamps[window] = stamp;
            index += d;
            if (index >= order) index -= order;
        }
        return true;
    }

    int n, order;
    std::vector<int> decs;
    std::vector<uint32_t> stamps;
    uint32_t stamp = 0;
};

void search_degree(int n) {
    Field field(n);
    const int length = field.order;
    WindowSearch search(field);
    Bits seq(length);
    std::cout << "field n=" << n << " modulus=" << field.modulus << '\n';

    if (n <= 11) {
        for (int i = 0; i < length; ++i) seq[i] = field.trace(field.exp[i], 1, n);
        search.test(seq, "m-sequence");
    }

    for (int m = 3; m < n; ++m) {
        if (n % m != 0) continue;
        const int suborder = (1 << m) - 1;
        std::vector<int> relative_trace(length);
        for (int i = 0; i < length; ++i)
            relative_trace[i] = field.trace(field.exp[i], m, n / m);

        for (int r = 3; r < suborder; r += 2) {
            if (std::gcd(r, suborder) != 1) continue;
            int rotated = (2 * r) % suborder;
            while (rotated > r) rotated = (2 * rotated) % suborder;
            if (rotated != r) continue;
            for (int i = 0; i < length; ++i)
                seq[i] = field.trace(field.power(relative_trace[i], r), 1, m);
            search.test(seq, "GMW", m, r);
        }
    }

    if (n >= 5 && n % 3 != 0) {
        const int k = (n + 2) / 3;
        const int a = 1 << (k - 1);
        const int b = a * a;
        const bool upper = n % 3 == 2;
        const int q1 = (upper ? 2 * a : a) + 1;
        const int center = upper ? 2 * b : b;
        const int q2 = center + a + 1;
        const int q3 = center - a + 1;
        const int q4 = upper ? center + 2 * a - 1 : 2 * b - a + 1;

        for (int i = 0; i < length; ++i) {
            const int x = field.exp[i];
            seq[i] = field.trace(x ^ field.power(x, q1) ^ field.power(x, q2)
                                 ^ field.power(x, q3) ^ field.power(x, q4), 1, n);
        }
        search.test(seq, "WG-trace");
        const Bits trace = seq;
        for (int i = 0; i < length; ++i) {
            const int translated = field.exp[i] ^ 1;
            seq[i] = (translated ? trace[field.log[translated]] : 0) ^ (n & 1);
        }
        search.test(seq, "WG-transform");
    }
}

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "Usage: search FIRST_DEGREE LAST_DEGREE\n";
        return 2;
    }
    const int first = std::stoi(argv[1]);
    const int last = std::stoi(argv[2]);
    if (first < 3 || first > last || last > 20) {
        std::cerr << "Require 3 <= FIRST_DEGREE <= LAST_DEGREE <= 20\n";
        return 2;
    }
    for (int n = first; n <= last; ++n) search_degree(n);
}
