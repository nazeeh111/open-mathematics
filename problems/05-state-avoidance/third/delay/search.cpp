#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using Mask = uint32_t;
using Row = std::vector<int>;

class Search {
public:
    explicit Search(int anchors)
        : m(anchors), outer((Mask(1) << m) - 1), q(Mask(1) << m),
          z(q << 1), full(outer | q | z), reps(outer + 1),
          acted((2 * m - 1) * (outer + 1)), guard(2 * m - 1), seen(full + 1) {
        for (Mask mask = 0; mask <= outer; ++mask) {
            reps[mask] = mask;
            Mask shifted = mask;
            for (int i = 1; i < m; ++i) {
                shifted = rot(shifted);
                reps[mask] = std::min(reps[mask], shifted);
            }
        }
    }

    Mask rot(Mask mask) const {
        return ((mask << 1) & outer) | (mask >> (m - 1));
    }

    Mask canon(Mask mask) const {
        const Mask special = mask & ~outer;
        return reps[mask & outer] | (special == z ? q : special);
    }

    void prepare(const Row& map, const Row& active) {
        for (int offset = -m + 1; offset < m; ++offset) {
            const int window = offset + m - 1;
            Mask* action = acted.data() + (outer + 1) * window;
            action[0] = 0;
            for (Mask mask = 1; mask <= outer; ++mask) {
                const int index = __builtin_ctz(mask) + offset;
                const int destination = index >= 0 && index < m ? map[index] : (index + m) % m;
                action[mask] = action[mask & (mask - 1)] | (Mask(1) << destination);
            }
            guard[window] = Mask(1) << active[window];
        }
    }

    std::pair<int, bool> evaluate(const Row& map, const Row& active, bool exact) {
        prepare(map, active);
        seen.assign(seen.size(), false);
        frontier.clear();
        frontier.push_back({full, 0});
        seen[full] = true;
        int first = -1;
        bool sync = false;
        for (size_t i = 0; i < frontier.size(); ++i) {
            const auto [state, depth] = frontier[i];
            const Mask sentinel = state & ~outer;
            if (first < 0 && sentinel != (q | z)) {
                first = depth;
                if (!exact) {
                    return {first, false};
                }
            }
            if ((state & (state - 1)) == 0) {
                sync = true;
                if (first >= 0) {
                    return {first, sync};
                }
            }
            Mask bits = state & outer;
            for (int turn = 0; turn < m; ++turn) {
                for (int window = 0; window < 2 * m - 1; ++window) {
                    const Mask after = acted[(outer + 1) * window + bits];
                    if (sentinel == q) {
                        // The cheap swap allows the sole special state to be either q or z.
                        add(after | z, depth);
                        add(after | guard[window], depth);
                    } else {
                        const Mask special = ((sentinel & q) ? z : 0) |
                            ((sentinel & z) ? guard[window] : 0);
                        add(after | special, depth);
                    }
                }
                bits = rot(bits);
                if (bits == (state & outer)) {
                    break;
                }
            }
        }
        return {first, sync};
    }

private:
    void add(Mask state, int depth) {
        state = canon(state);
        if (!seen[state]) {
            seen[state] = true;
            frontier.push_back({state, depth + 1});
        }
    }

    const int m;
    const Mask outer, q, z, full;
    std::vector<Mask> reps, acted, guard;
    std::vector<bool> seen;
    std::vector<std::pair<Mask, int>> frontier;
};

void print(int m, const Row& map, const Row& active, int distance) {
    std::cout << m << " " << distance;
    for (int destination : map) {
        std::cout << " " << destination;
    }
    std::cout << " /";
    for (int index = 0; index < 2 * m - 1; ++index) {
        if (active[index] != m) {
            std::cout << " " << index - m + 1 << ":" << active[index];
        }
    }
    std::cout << std::endl;
}

int main(int argc, char** argv) {
    if (argc != 5) {
        return 1;
    }
    const int m = std::stoi(argv[1]);
    const int trials = std::stoi(argv[2]);
    const int max_active = std::stoi(argv[3]);
    if (m < 2 || m > 15 || trials < 1 || max_active < 1 || max_active > 2 * m - 1) {
        return 1;
    }
    Search search(m);
    std::mt19937_64 random(std::stoull(argv[4]));
    Row current_map, current_active;
    int current = -1;
    int best = 0;
    for (int trial = 0; trial < trials; ++trial) {
        const bool restart = current < 0 || trial % 2000 == 0;
        Row map = current_map;
        Row active = current_active;
        if (restart) {
            map.resize(m);
            std::iota(map.begin(), map.end(), 0);
            for (int i = 0; i < m; ++i) {
                if (random() % 3 != 0) {
                    map[i] = random() % (m + 2);
                }
            }
            map[random() % m] = m;
            active.assign(2 * m - 1, m);
            active[m - 1] = random() % m;
        } else {
            switch (random() % 8) {
            case 0:
                std::swap(map[random() % m], map[random() % m]);
                break;
            case 1:
                std::rotate(map.begin(), map.begin() + random() % m, map.end());
                break;
            case 2:
            case 3: {
                const int place = max_active == 1 ? m - 1 : random() % active.size();
                active[place] = random() % (m + 2);
                if (max_active == 1 && active[place] >= m) {
                    active[place] = random() % m;
                }
                break;
            }
            default:
                map[random() % m] = random() % (m + 2);
                break;
            }
        }
        if (std::count_if(active.begin(), active.end(), [m](int state) { return state != m; }) >
                max_active ||
            std::none_of(active.begin(), active.end(), [m](int state) { return state < m; }) ||
            std::none_of(map.begin(), map.end(), [m](int state) { return state >= m; })) {
            continue;
        }
        const int distance = search.evaluate(map, active, false).first;
        if (distance < 0) {
            continue;
        }
        if (distance > best && search.evaluate(map, active, true).second) {
            best = distance;
            print(m, map, active, best);
            if (best >= 5) {
                return 0;
            }
        }
        if (restart || distance >= current ||
            (random() % 35 == 0 && distance + 1 >= current)) {
            current_map = std::move(map);
            current_active = std::move(active);
            current = distance;
        }
    }
}
