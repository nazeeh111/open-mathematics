#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using Row = std::vector<int>;
using Table = std::vector<Row>;

struct Result {
    int avoiding;
    bool synchronizing;
};

class RegisterSearch {
public:
    explicit RegisterSearch(Row periods)
        : lengths(std::move(periods)), n(1 + std::accumulate(lengths.begin(), lengths.end(), 0)),
          registers(lengths.size()), full((1 << (registers + 1)) - 1) {
        period = 1;
        for (int length : lengths) {
            period = std::lcm(period, length);
        }
    }

    int number_of_states() const { return n; }

    Table fresh(std::mt19937_64& random) const {
        Table rows(registers);
        for (int r = 0; r < registers; ++r) {
            rows[r].resize(lengths[r], 0);
            if (random() % 2 == 0) {
                for (int& output : rows[r]) {
                    if (random() % 3 == 0) {
                        output = random() % (registers + 1);
                    }
                }
                rows[r][random() % lengths[r]] = r + 1;
            } else {
                for (int& output : rows[r]) {
                    output = random() % (registers + 1);
                }
            }
        }
        return rows;
    }

    void mutate(Table& rows, std::mt19937_64& random) const {
        const int reg = random() % registers;
        auto& row = rows[reg];
        const int position = random() % row.size();
        const int move = random() % 14;
        if (move <= 8) {
            row[position] = random() % (registers + 1);
        } else if (move <= 11) {
            std::swap(row[position], row[random() % row.size()]);
        } else if (move == 12) {
            std::rotate(row.begin(), row.begin() + position, row.end());
        } else {
            const int prior = row[position];
            const int next = random() % (registers + 1);
            std::replace(row.begin(), row.end(), prior, next);
        }
    }

    bool connected(const Table& rows) const {
        Row edges(registers + 1, 0);
        edges[0] = 1 << 1;
        for (int r = 0; r < registers; ++r) {
            for (int output : rows[r]) {
                edges[r + 1] |= 1 << output;
            }
        }
        for (int initial = 0; initial <= registers; ++initial) {
            int reached = 1 << initial;
            while (true) {
                int next = reached;
                for (int left = reached; left; left &= left - 1) {
                    next |= edges[__builtin_ctz(left)];
                }
                if (next == reached) {
                    break;
                }
                reached = next;
            }
            if (reached != full) {
                return false;
            }
        }
        return true;
    }

    Result distance(const Table& rows, bool exact) {
        const int t_limit = exact ? period : std::min(period, 2 * n - 2);
        const int limit = exact ? (full - 1) * period + 1 : 2 * n - 2;
        int start = 1 << 1;
        for (const auto& row : rows) {
            for (int output : row) {
                start |= 1 << output;
            }
        }

        const int size = full + 1;
        if (step.size() < static_cast<size_t>(t_limit * size)) {
            step.resize(t_limit * size);
        }
        for (int t = 0; t < t_limit; ++t) {
            int* action = step.data() + size * t;
            int output[9] = {1 << 1};
            for (int r = 0; r < registers; ++r) {
                output[r + 1] = 1 << rows[r][t % lengths[r]];
            }
            action[0] = 0;
            for (int mask = 1; mask <= full; ++mask) {
                action[mask] = action[mask & (mask - 1)] | output[__builtin_ctz(mask)];
            }
        }
        shortest.assign(size, limit + 1);
        shortest[start] = 1;
        int avoiding = limit + 1;
        bool sync = false;
        for (;;) {
            int current = 0;
            int depth = limit + 1;
            for (int mask = 1; mask <= full; ++mask) {
                if (shortest[mask] >= 0 && shortest[mask] < depth) {
                    current = mask;
                    depth = shortest[mask];
                }
            }
            if (current == 0) {
                break;
            }
            if ((current & 1) == 0 && avoiding > depth) {
                avoiding = depth;
                if (!exact) {
                    break;
                }
            }
            if ((current & (current - 1)) == 0) {
                sync = true;
                if (avoiding <= limit) {
                    break;
                }
            }
            shortest[current] = -1;
            for (int t = 0; t < t_limit && depth + t < limit; ++t) {
                const int image = step[size * t + current];
                shortest[image] = std::min(shortest[image], depth + t + 1);
            }
        }
        return {avoiding, sync};
    }

    void print(const Table& rows, int avoiding) const {
        std::cout << n << " " << avoiding;
        for (const auto& row : rows) {
            std::cout << " ";
            for (int value : row) {
                std::cout << value;
            }
        }
        std::cout << std::endl;
    }

private:
    Row lengths;
    int n;
    int period;
    int registers;
    int full;
    Row step;
    Row shortest;
};

int main(int argc, char** argv) {
    if (argc < 5 || argc > 11) {
        return 1;
    }
    const int trials = std::stoi(argv[1]);
    const uint64_t seed = std::stoull(argv[2]);
    Row periods;
    for (int i = 3; i < argc; ++i) {
        periods.push_back(std::stoi(argv[i]));
    }
    if (std::any_of(periods.begin(), periods.end(), [](int value) {
            return value < 1 || value > 30;
        })) {
        return 1;
    }
    uint64_t joint_period = 1;
    for (int length : periods) {
        joint_period = std::lcm(joint_period, uint64_t(length));
    }
    if (joint_period * (1ULL << (periods.size() + 1)) > 20000000) {
        return 1;
    }
    RegisterSearch search(periods);
    const int conjectured_bound = 2 * search.number_of_states() - 2;
    if (trials == 0) {
        if (periods.size() != 3 || search.number_of_states() > 10) {
            return 1;
        }
        Table rows;
        std::vector<int*> entries;
        for (int length : periods) {
            rows.emplace_back(length, 0);
        }
        for (auto& row : rows) {
            for (int& output : row) {
                entries.push_back(&output);
            }
        }
        uint64_t total = 0;
        uint64_t connected = 0;
        uint64_t synchronizing = 0;
        uint64_t excess = 0;
        int maximum = 0;
        Table witness;
        do {
            ++total;
            if (search.connected(rows)) {
                ++connected;
                const Result exact = search.distance(rows, true);
                if (exact.synchronizing) {
                    ++synchronizing;
                    if (exact.avoiding > conjectured_bound) {
                        ++excess;
                    }
                    if (exact.avoiding > maximum) {
                        maximum = exact.avoiding;
                        witness = rows;
                    }
                }
            }
            size_t i = 0;
            while (i < entries.size() && *entries[i] == 3) {
                *entries[i] = 0;
                ++i;
            }
            if (i == entries.size()) {
                break;
            }
            ++*entries[i];
        } while (true);
        for (int length : periods) {
            std::cerr << length << " ";
        }
        std::cerr << total << " " << connected << " " << synchronizing
                  << " " << excess << std::endl;
        if (maximum != 0) {
            search.print(witness, maximum);
        }
        return 0;
    }
    std::mt19937_64 random(seed);
    Table current;
    int current_distance = -1;
    int best = -1;
    for (int trial = 0; trial < trials; ++trial) {
        const bool restart = current_distance == -1 || trial % 1600 == 0;
        Table next = restart ? search.fresh(random) : current;
        if (!restart) {
            search.mutate(next, random);
        }
        if (!search.connected(next)) {
            continue;
        }
        const int length = search.distance(next, false).avoiding;
        if (length > best) {
            const Result exact = search.distance(next, true);
            if (exact.synchronizing) {
                best = exact.avoiding;
                search.print(next, best);
                if (best > conjectured_bound) {
                    return 0;
                }
            }
        }
        if (restart || length >= current_distance ||
            (random() % 30 == 0 && length + 4 >= current_distance)) {
            current = std::move(next);
            current_distance = length;
        }
    }
}
