#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Mask = std::uint32_t;

class GroupSearch {
    int order;
    Mask diversity;
    int table[27][27]{};
    Mask left_product[27][1 << 13]{};
    Mask left_product_high[27][1 << 13]{};
    std::vector<Mask> inverse_orbits;
    std::uint64_t tested = 0;
    static constexpr Mask low_mask = (1 << 13) - 1;

    Mask left_multiply(int a, Mask subset) const {
        return left_product[a][subset & low_mask] |
               left_product_high[a][subset >> 13];
    }

    Mask product(Mask first, Mask second) const {
        Mask result = 0;
        while (first) {
            int a = __builtin_ctz(first);
            first &= first - 1;
            result |= left_multiply(a, second);
        }
        return result;
    }

    bool search(std::size_t index, Mask a, Mask aa) {
        if ((aa & diversity) == diversity) return false;
        if (index == inverse_orbits.size()) {
            ++tested;
            if ((a & aa) != a) return false;
            Mask b = aa & ~(a | 1u);
            Mask c = diversity & ~aa;
            if (!a || !b || !c) return false;
            if (product(a, b) != diversity) return false;
            if (product(a, c) != (b | c)) return false;
            if (product(b, b) != (diversity | 1u)) return false;
            if (product(b, c) != diversity) return false;
            if (product(c, c) != (diversity | 1u)) return false;
            std::cout << "colors";
            for (int i = 1; i < order; ++i) {
                Mask point = 1u << i;
                std::cout << ' ' << ((a & point) ? 1 : (b & point) ? 2 : 3);
            }
            std::cout << '\n';
            return true;
        }
        Mask orbit = inverse_orbits[index];
        return search(index + 1, a, aa) ||
               search(index + 1, a | orbit, aa | product(orbit, a | orbit) | product(a, orbit));
    }

public:
    explicit GroupSearch(int size) : order(size), diversity((1u << size) - 2) {
        for (int a = 0; a < order; ++a) {
            for (int b = 0; b < order; ++b) std::cin >> table[a][b];
        }
        Mask seen = 1;
        for (int a = 1; a < order; ++a) {
            if (seen & (1u << a)) continue;
            int inverse = 0;
            while (table[a][inverse] != 0) ++inverse;
            Mask orbit = (1u << a) | (1u << inverse);
            inverse_orbits.push_back(orbit);
            seen |= orbit;
        }
        for (int a = 0; a < order; ++a) {
            for (Mask subset = 1; subset <= low_mask; ++subset) {
                int index = __builtin_ctz(subset);
                Mask rest = subset & (subset - 1);
                left_product[a][subset] = left_product[a][rest] | (1u << table[a][index]);
                left_product_high[a][subset] = left_product_high[a][rest] | (1u << table[a][index + 13]);
            }
        }
    }

    bool run() {
        bool found = search(0, 0, 0);
        std::cout << "inverse orbits " << inverse_orbits.size() << ", candidates checked " << tested << '\n';
        return found;
    }
};

int main() {
    std::string name;
    int order;
    while (std::cin >> name >> order) {
        if (order < 2 || order > 26) return 1;
        std::cout << name << ' ' << order << '\n';
        GroupSearch group(order);
        if (group.run()) return 0;
    }
}
