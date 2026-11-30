#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <unordered_set>
#include <vector>

using Mask = std::uint64_t;

struct Gate {
    int outer;
    Mask cycle;
    Mask q;
    Mask fiber;
    std::vector<Mask> output;
    std::vector<int> table;

    explicit Gate(const std::vector<int>& row)
        : outer(static_cast<int>(row.size()) - 1), cycle((Mask{1} << outer) - 1),
          q(Mask{1} << outer), fiber(0), table(row) {
        for (int i = 0; i <= outer; ++i) {
            output.push_back(Mask{1} << row[i]);
            if (row[i] == outer) fiber |= Mask{1} << i;
        }
    }

    Mask shift(Mask image, int advance) const {
        return (image & q) | (((image & cycle) << advance) & cycle) |
            ((image & cycle) >> (outer - advance));
    }

    Mask apply(Mask image) const {
        Mask next = 0;
        while (image != 0) {
            const int bit = __builtin_ctzll(image);
            image &= image - 1;
            next |= output[bit];
        }
        return next;
    }

    int avoidance(int cap) const {
        std::unordered_set<Mask> seen;
        std::vector<Mask> frontier{apply(cycle | q)};
        seen.insert(frontier.front());
        for (int depth = 1; depth <= cap && !frontier.empty(); ++depth) {
            std::vector<Mask> next;
            for (Mask image : frontier) {
                for (int t = 0; t < outer; ++t) {
                    const Mask shifted = shift(image, t);
                    if (!(shifted & fiber)) return depth + 1;
                    const Mask destination = apply(shifted);
                    if (seen.insert(destination).second) next.push_back(destination);
                }
            }
            frontier.swap(next);
        }
        return frontier.empty() ? -1 : 0;
    }

    bool synchronizing() const {
        auto shift_state = [this](int state) {
            return state == outer ? outer : (state + 1) % outer;
        };
        std::vector<std::vector<int>> previous((outer + 1) * (outer + 1));
        const int n = outer + 1;
        auto pair_index = [n](int x, int y) {
            if (x > y) std::swap(x, y);
            return x * n + y;
        };
        std::vector<int> queue;
        std::vector<bool> seen(n * n);
        for (int x = 0; x < n; ++x) {
            queue.push_back(pair_index(x, x));
            seen[queue.back()] = true;
            for (int y = x + 1; y < n; ++y) {
                const int from = pair_index(x, y);
                previous[pair_index(shift_state(x), shift_state(y))].push_back(from);
                previous[pair_index(table[x], table[y])].push_back(from);
            }
        }
        for (std::size_t i = 0; i < queue.size(); ++i) {
            for (const int parent : previous[queue[i]]) {
                if (!seen[parent]) {
                    seen[parent] = true;
                    queue.push_back(parent);
                }
            }
        }
        return queue.size() == static_cast<std::size_t>(n * (n + 1) / 2);
    }
};

int main(int argc, char** argv) {
    const int n = argc > 1 ? std::atoi(argv[1]) : 14;
    const int trials = argc > 2 ? std::atoi(argv[2]) : 200000;
    const int seed = argc > 3 ? std::atoi(argv[3]) : 174;
    if (n < 4 || n > 63 || trials < 1) return 2;
    std::mt19937 engine(seed);
    std::vector<int> row(n), choice(n - 1), positions(n - 1);
    std::iota(choice.begin(), choice.end(), 0);
    std::iota(positions.begin(), positions.end(), 0);
    int candidates = 0;
    for (int trial = 0; trial < trials; ++trial) {
        std::shuffle(choice.begin(), choice.end(), engine);
        std::shuffle(positions.begin(), positions.end(), engine);
        // Start with a bijection of the outer states. Pin several inputs
        // to q and periodically add further collisions outside the fiber.
        for (int i = 0; i < n - 1; ++i) row[i] = choice[i];
        row[n - 1] = choice[engine() % choice.size()];
        const int mode = trial % 4;
        const int count = 2 + engine() % (n - 3);
        const int stride = 1 + engine() % (n - 2);
        const int start = engine() % (n - 1);
        for (int i = 0; i < count; ++i) {
            const int index = mode == 1 ? (start + i) % (n - 1)
                : mode == 2 ? (start + stride * i) % (n - 1) : positions[i];
            row[index] = n - 1;
        }
        if (mode == 3) {
            for (int i = 0; i < n / 4; ++i) {
                const int index = engine() % (n - 1);
                if (row[index] != n - 1) row[index] = choice[engine() % choice.size()];
            }
        }
        Gate gate(row);
        if (gate.avoidance(3) != 0) continue;
        ++candidates;
        if (!gate.synchronizing()) continue;
        int hit = gate.avoidance(160);
        if (hit <= 0) continue;
        std::cout << "hit " << n << ' ' << hit << " trial=" << trial << " seed=" << seed;
        for (int state : row) std::cout << ' ' << state;
        std::cout << '\n';
        return 0;
    }
    std::cout << "none " << n << " trials=" << trials << " seed=" << seed
              << " candidates=" << candidates << '\n';
}
