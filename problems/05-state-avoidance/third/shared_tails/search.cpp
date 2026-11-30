#include <algorithm>
#include <array>
#include <iostream>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <vector>

using Row = std::vector<int>;
using Random = std::mt19937_64;

struct Table {
    Row clock;
    Row gate;
    std::array<int, 4> anchor{};
};

class Search {
public:
    Search(int circumference, int tails)
        : length(circumference), tails(tails), n(1 + length + tails),
          actions(n), orbit(n) {}

    Table seed(Random& random, bool stretched) const {
        Table table{Row(n), Row(n), {0, 0, 0, 0}};
        for (int i = 1; i <= length; ++i) {
            table.clock[i] = i % length + 1;
        }
        for (int i = length + 1; i < n; ++i) {
            table.clock[i] = 1 + random() % (i - 1);
        }
        for (int i = 1; i < n; ++i) {
            table.gate[i] = random() % 4;
        }
        Row choices;
        for (int i = 1; i < n; ++i) {
            choices.push_back(i);
        }
        std::shuffle(choices.begin(), choices.end(), random);
        std::copy_n(choices.begin(), 3, table.anchor.begin() + 1);
        table.gate[0] = 1;
        if (stretched && tails >= 3 && length >= 3) {
            table.anchor = {0, length + 3, length + 2, length + 1};
            table.clock[length + 1] = 1;
            table.clock[length + 2] = length + 1;
            table.clock[length + 3] = 2;
            for (int i = 1; i <= length; ++i) {
                table.gate[i] = i == 1 ? 2 : 0;
            }
            table.gate[length + 1] = 3;
            table.gate[length + 2] = 2;
            table.gate[length + 3] = 0;
        }
        return table;
    }

    void mutate(Table& table, Random& random) const {
        const int choice = random() % 18;
        if (choice < 10) {
            table.gate[1 + random() % (n - 1)] = random() % 4;
        } else if (choice < 13) {
            const int start = 1 + random() % length;
            const int width = 1 + random() % length;
            const int replacement = random() % 4;
            for (int i = 0; i < width; ++i) {
                table.gate[1 + (start + i - 1) % length] = replacement;
            }
        } else if (choice < 15 && tails != 0) {
            const int state = 1 + length + random() % tails;
            table.clock[state] = 1 + random() % (state - 1);
        } else {
            const int index = 1 + random() % 3;
            const int state = 1 + random() % (n - 1);
            const auto other = std::find(table.anchor.begin(), table.anchor.end(), state);
            if (other == table.anchor.end()) {
                table.anchor[index] = state;
            } else {
                std::swap(table.anchor[index], *other);
            }
        }
    }

    bool connected(const Table& table) const {
        if (n > 63) {
            return false;
        }
        const uint64_t full = (uint64_t(1) << n) - 1;
        for (int source : {0, 1}) {
            uint64_t seen = uint64_t(1) << source;
            uint64_t frontier = seen;
            while (frontier) {
                const int state = __builtin_ctzll(frontier);
                frontier &= frontier - 1;
                const uint64_t next = ((uint64_t(1) << table.clock[state]) |
                    (uint64_t(1) << table.anchor[table.gate[state]])) & ~seen;
                seen |= next;
                frontier |= next;
            }
            if (seen != full) {
                return false;
            }
        }
        // Every outer starting state reaches the common cycle by clock edges.
        return true;
    }

    std::pair<int, bool> measure(const Table& table) {
        const int unlimited = 16 * n + 1;
        std::array<int, 16> distance;
        distance.fill(unlimited);
        for (int i = 0; i < n; ++i) {
            orbit[i] = i;
        }
        for (int t = 0; t < n; ++t) {
            auto& row = actions[t];
            std::array<int, 4> output;
            for (int i = 0; i < 4; ++i) {
                output[i] = 1 << table.gate[orbit[table.anchor[i]]];
            }
            row[0] = 0;
            for (int mask = 1; mask < 16; ++mask) {
                row[mask] = row[mask & (mask - 1)] | output[__builtin_ctz(mask)];
            }
            int first_image = 0;
            for (int i = 0; i < n; ++i) {
                first_image |= 1 << table.gate[orbit[i]];
                orbit[i] = table.clock[orbit[i]];
            }
            distance[first_image] = std::min(distance[first_image], t + 1);
        }
        int avoiding = unlimited;
        bool sync = false;
        for (;;) {
            int current = 0;
            int depth = unlimited;
            for (int mask = 1; mask < 16; ++mask) {
                if (distance[mask] >= 0 && distance[mask] < depth) {
                    current = mask;
                    depth = distance[mask];
                }
            }
            if (current == 0) {
                break;
            }
            if ((current & 1) == 0) {
                avoiding = std::min(avoiding, depth);
            }
            if ((current & (current - 1)) == 0) {
                sync = true;
            }
            if (sync && avoiding < unlimited) {
                break;
            }
            distance[current] = -1;
            for (int t = 0; t < n; ++t) {
                const int image = actions[t][current];
                distance[image] = std::min(distance[image], depth + t + 1);
            }
        }
        return {avoiding == unlimited ? -1 : avoiding, sync};
    }

    void print(const Table& table, int avoiding) const {
        std::cout << length << " " << tails << " " << avoiding;
        for (int i = 1; i < 4; ++i) {
            std::cout << " " << table.anchor[i];
        }
        for (int i = length + 1; i < n; ++i) {
            std::cout << " " << table.clock[i];
        }
        std::cout << " ";
        for (int output : table.gate) {
            std::cout << output;
        }
        std::cout << std::endl;
    }

private:
    int length;
    int tails;
    int n;
    std::vector<std::array<int, 16>> actions;
    Row orbit;
};

Table insert_phase(const Table& prior, int length, int position, int output) {
    const int size = prior.clock.size() + 1;
    Table table{Row(size), Row(size), {0, 0, 0, 0}};
    auto lift = [position](int state) { return state + (state >= position ? 1 : 0); };
    for (int i = 1; i <= length + 1; ++i) {
        table.clock[i] = i % (length + 1) + 1;
    }
    for (int i = length + 1; i < size - 1; ++i) {
        table.clock[lift(i)] = lift(prior.clock[i]);
    }
    for (int i = 0; i < size - 1; ++i) {
        table.gate[lift(i)] = prior.gate[i];
    }
    table.gate[position] = output;
    for (int i = 1; i < 4; ++i) {
        table.anchor[i] = lift(prior.anchor[i]);
    }
    return table;
}

std::string key(const Table& table) {
    std::string encoded;
    for (const int state : table.clock) {
        encoded += static_cast<char>(state);
    }
    for (const int state : table.gate) {
        encoded += static_cast<char>(state);
    }
    for (const int state : table.anchor) {
        encoded += static_cast<char>(state);
    }
    return encoded;
}

int stretch(int maximum, int width) {
    if (maximum < 3 || maximum > 57 || width < 1) {
        return 1;
    }
    std::vector<std::vector<Table>> seeds(maximum + 1);
    std::string line;
    while (std::getline(std::cin, line)) {
        std::istringstream input(line);
        int length, tails, distance;
        input >> length >> tails >> distance;
        const int size = length + tails + 1;
        if (tails != 3 || length > maximum) {
            continue;
        }
        Table table{Row(size), Row(size), {0, 0, 0, 0}};
        for (int i = 1; i < 4; ++i) {
            input >> table.anchor[i];
        }
        for (int i = 1; i <= length; ++i) {
            table.clock[i] = i % length + 1;
        }
        for (int i = length + 1; i < size; ++i) {
            input >> table.clock[i];
        }
        std::string gate;
        input >> gate;
        for (int i = 0; i < size; ++i) {
            table.gate[i] = gate[i] - '0';
        }
        seeds[length].push_back(std::move(table));
    }

    std::vector<Table> prior;
    for (int length = 3; length <= maximum; ++length) {
        Search search(length, 3);
        std::set<std::string> seen;
        std::vector<std::pair<int, Table>> scored;
        auto consider = [&](Table candidate) {
            if (!seen.insert(key(candidate)).second || !search.connected(candidate)) {
                return;
            }
            const auto [distance, sync] = search.measure(candidate);
            if (sync) {
                scored.push_back({distance, std::move(candidate)});
            }
        };
        for (const auto& candidate : seeds[length]) {
            consider(candidate);
        }
        for (const auto& candidate : prior) {
            for (int position = 1; position <= length; ++position) {
                for (int output = 0; output < 4; ++output) {
                    consider(insert_phase(candidate, length - 1, position, output));
                }
            }
        }
        std::stable_sort(scored.begin(), scored.end(), [](const auto& a, const auto& b) {
            return a.first > b.first;
        });
        if (!scored.empty()) {
            search.print(scored.front().second, scored.front().first);
            if (scored.front().first > 2 * (length + 3)) {
                return 0;
            }
        }
        prior.clear();
        const size_t count = std::min(scored.size(), static_cast<size_t>(width));
        for (size_t i = 0; i < count; ++i) {
            prior.push_back(std::move(scored[i].second));
        }
    }
    return 0;
}

int exhaust_chain(int length) {
    if (length < 3 || length > 8) {
        return 1;
    }
    Search search(length, 3);
    const int n = length + 4;
    int best = 0;
    uint64_t total = 0;
    uint64_t connected = 0;
    uint64_t sync_count = 0;
    uint64_t excess = 0;
    for (int entry = 1; entry <= length; ++entry) {
        for (int exit_anchor = length + 1; exit_anchor < n; ++exit_anchor) {
            Table table{Row(n), Row(n), {0, exit_anchor, 0, 0}};
            table.gate[0] = 1;
            int other = 2;
            for (int tail = length + 1; tail < n; ++tail) {
                if (tail != exit_anchor) {
                    table.anchor[other++] = tail;
                }
            }
            for (int i = 1; i <= length; ++i) {
                table.clock[i] = i % length + 1;
            }
            table.clock[length + 1] = entry;
            table.clock[length + 2] = length + 1;
            table.clock[length + 3] = 1;
            for (;;) {
                ++total;
                if (search.connected(table)) {
                    ++connected;
                    const auto [distance, sync] = search.measure(table);
                    if (sync) {
                        ++sync_count;
                        if (distance > 2 * n - 2) {
                            ++excess;
                        }
                        if (distance > best) {
                            best = distance;
                            search.print(table, best);
                        }
                    }
                }
                int digit = 1;
                while (digit < n && table.gate[digit] == 3) {
                    table.gate[digit++] = 0;
                }
                if (digit == n) {
                    break;
                }
                ++table.gate[digit];
            }
        }
    }
    std::cerr << length << " " << total << " " << connected << " "
              << sync_count << " " << excess << std::endl;
    return 0;
}

int main(int argc, char** argv) {
    if (argc == 3 && std::string(argv[1]) == "exhaust") {
        return exhaust_chain(std::stoi(argv[2]));
    }
    if (argc == 4 && std::string(argv[1]) == "stretch") {
        return stretch(std::stoi(argv[2]), std::stoi(argv[3]));
    }
    if (argc != 5) {
        return 1;
    }
    const int length = std::stoi(argv[1]);
    const int tails = std::stoi(argv[2]);
    const int trials = std::stoi(argv[3]);
    Random random(std::stoull(argv[4]));
    if (length < 1 || tails < 1 || length + tails < 3 || length + tails > 60 || trials < 1) {
        return 1;
    }
    Search search(length, tails);
    int best = 0;
    Table current;
    int current_dist = -1;
    for (int trial = 0; trial < trials; ++trial) {
        const bool restart = current_dist == -1 || trial % 2500 == 0;
        Table next = restart ? search.seed(random, trial % 5000 == 0) : current;
        if (!restart) {
            search.mutate(next, random);
        }
        if (!search.connected(next)) {
            continue;
        }
        const auto [distance, sync] = search.measure(next);
        if (!sync) {
            continue;
        }
        if (distance > best) {
            best = distance;
            search.print(next, best);
            if (best > 2 * (length + tails)) {
                return 0;
            }
        }
        if (restart || distance >= current_dist ||
            (random() % 47 == 0 && distance + 3 >= current_dist)) {
            current = std::move(next);
            current_dist = distance;
        }
    }
}
