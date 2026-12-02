// Regenerate the retained prefixes for the six-tap computation at 17.
// See six-tap-primes.md and six_tap_degree17.py for the complete replay.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>

using Coefficients = std::array<int, 6>;
constexpr int prime = 17;
constexpr int root = 4;
constexpr int node_limit = 40000;

struct Term {
    int delay;
    int first;
    int second;
};

struct PrefixSearch {
    int target;
    std::vector<Term> terms;
    int nodes = 0;

    bool retain(std::uint64_t a, std::uint64_t b, int length) {
        if (length >= target || ++nodes > node_limit) return true;
        int residual = 0;
        for (const auto& term : terms) {
            if (term.delay > length) break;
            const auto bit = std::uint64_t(1) << (term.delay - 1);
            residual += (a & bit) ? -term.first : term.first;
            residual += (b & bit) ? -term.second : term.second;
        }
        residual = (residual % prime + prime) % prime;
        a <<= 1;
        b <<= 1;
        if (residual == 0) return retain(a, b, length+1) || retain(a|1, b|1, length+1);
        if (residual == 2*root) return retain(a|1, b, length+1);
        if (residual == prime-2*root) return retain(a, b|1, length+1);
        return false;
    }
};

struct Support {
    Coefficients taps;
    std::string shape;
    std::vector<int> delays;

    explicit Support(Coefficients positions) : taps(positions) {
        const int d = taps.back();
        for (int t=0; 2*t<=d; ++t) {
            bool left = std::binary_search(taps.begin(), taps.end(), t);
            bool right = std::binary_search(taps.begin(), taps.end(), d-t);
            if (!left && !right) continue;
            char kind = left ? 'L' : 'R';
            if (left && right) kind = (2*t == d) ? 'M' : 'P';
            shape.push_back(kind);
            if (t) delays.push_back(t);
            if (2*t != d) delays.push_back(d-t);
        }
        std::sort(delays.begin(), delays.end());
    }

    PrefixSearch search(const Coefficients& w) const {
        const int d = taps.back();
        PrefixSearch result{3*d+2, {}};
        for (int delay : delays) {
            int a = 0, b = 0;
            for (int j=0; j<6; ++j) {
                if (taps[j] == d-delay) a = w[j];
                if (taps[j] == delay) b = (-root*w[j])%prime;
            }
            result.terms.push_back({delay,a,b});
        }
        return result;
    }
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::ifstream inputs(argv[1]);
    if (!inputs) return 2;
    std::map<std::string, std::vector<Coefficients>> coefficients;
    std::string shape;
    while (inputs >> shape) {
        Coefficients w;
        for (int& x : w) if (!(inputs >> x)) return 2;
        coefficients[shape].push_back(w);
    }
    for (int d=5; d<=27; ++d) {
        std::uint64_t tested=0, retained=0, capped=0;
        for (int i=1; i<d; ++i)
        for (int j=i+1; j<d; ++j)
        for (int k=j+1; k<d; ++k)
        for (int l=k+1; l<d; ++l) {
            if (std::gcd(d,std::gcd(i,std::gcd(j,std::gcd(k,l)))) != 1) continue;
            Support support({0,i,j,k,l,d});
            for (const auto& w : coefficients.at(support.shape)) {
                auto search = support.search(w);
                ++tested;
                // Bits encode negative letters; the normalized initial column is (+,+).
                if (!search.retain(0,0,1)) continue;
                ++retained;
                if (search.nodes > node_limit) ++capped;
                std::cout << "survivor " << d;
                for (int x : {i,j,k,l}) std::cout << " " << x;
                for (int x : w) std::cout << " " << x;
                std::cout << " " << search.nodes << "\n";
            }
        }
        std::cout << "degree " << d << " " << tested << " " << retained << " " << capped << std::endl;
    }
}
