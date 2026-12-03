// Enumerate seven-element sets that are dependent in all three factor lists.
#include <array>
#include <cstdint>
#include <iostream>

struct Ternary {
    unsigned one = 0, two = 0;
    Ternary negative() const {return {two, one};}
    Ternary operator+(Ternary y) const {
        return {(one & ~(y.one | y.two)) | (y.one & ~(one | two)) | (two & y.two),
                (two & ~(y.one | y.two)) | (y.two & ~(one | two)) | (one & y.one)};
    }
};

using Basis = std::array<Ternary, 16>;
std::array<std::array<Ternary, 3>, 48> factors;
std::array<Basis, 3> bases;
std::array<int, 7> selected;
unsigned long long checked = 0, exceptions = 0;

// Return the new pivot position, or -1 for a dependent extension.
int insert(Basis &basis, Ternary x, bool store) {
    while (x.one | x.two) {
        int pivot = 31 - __builtin_clz(x.one | x.two);
        if (x.two >> pivot) x = x.negative();
        auto y = basis[pivot];
        if (!(y.one | y.two)) {
            if (store) basis[pivot] = x;
            return pivot;
        }
        x = x + y.negative();
    }
    return -1;
}

void enumerate(int depth, int first, unsigned active) {
    for (int t = first; t <= 48 - (7-depth); ++t) {
        selected[depth] = t;
        unsigned next = active;
        std::array<int, 3> pivots = {-1,-1,-1};
        for (int a = 0; a < 3; ++a) {
            if (!(active & (1u << a))) continue;
            pivots[a] = insert(bases[a], factors[t][a], depth < 6);
            if (pivots[a] < 0) next &= ~(1u << a);
            else if (depth == 6) break;
        }
        if (depth == 6) {
            ++checked;
            if (!next) {
                ++exceptions;
                for (int i : selected) std::cout << i << ' ';
                std::cout << '\n';
            }
        } else {
            enumerate(depth+1, t+1, next);
            for (int a = 0; a < 3; ++a)
                if (pivots[a] >= 0) bases[a][pivots[a]] = {};
        }
    }
}

int main() {
    for (auto &term : factors) for (auto &v : term)
        if (!(std::cin >> v.one >> v.two)) return 1;
    enumerate(0, 0, 7);
    std::cerr << checked << " subsets, " << exceptions << " exceptions\n";
    return checked == 73629072 ? 0 : 1;
}
