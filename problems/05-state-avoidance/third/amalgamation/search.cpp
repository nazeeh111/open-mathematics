#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using Mask = uint32_t;
using Row = std::vector<int>;

struct Candidate {
    std::vector<Row> rows;
    Mask target;
    int representative;
};

Mask fiber(const Row& row, int destination) {
    Mask found = 0;
    for (size_t i = 0; i < row.size(); ++i) {
        if (row[i] == destination) {
            found |= Mask(1) << i;
        }
    }
    return found;
}

class Score {
public:
    explicit Score(int size, bool collapse) : n(size), full((Mask(1) << n) - 1),
                                                    seen(full + 1), use_collapse(collapse) {}

    int operator()(const Candidate& candidate) {
        if (candidate.target == 0 || candidate.target == full ||
            (use_collapse && (candidate.target & (Mask(1) << candidate.representative)) == 0)) {
            return -1;
        }
        const auto& rows = candidate.rows;
        std::vector<Row> inverse(rows.size(), Row(n));
        for (size_t letter = 0; letter < rows.size(); ++letter) {
            for (int source = 0; source < n; ++source) {
                inverse[letter][rows[letter][source]] |= Mask(1) << source;
            }
        }
        ++epoch;
        queue.clear();
        queue.push_back({candidate.target, 0});
        seen[candidate.target] = epoch;
        const Mask representative = Mask(1) << candidate.representative;
        for (size_t i = 0; i < queue.size(); ++i) {
            const auto [current, distance] = queue[i];
            if (current == 0) {
                return distance;
            }
            for (const auto& row : inverse) {
                Mask preimage = 0;
                for (Mask left = current; left != 0; left &= left - 1) {
                    preimage |= row[__builtin_ctz(left)];
                }
                add(preimage, distance + 1);
            }
            if (use_collapse) {
                const Mask preimage = (current & ~candidate.target) |
                    ((current & representative) != 0 ? candidate.target : 0);
                add(preimage, distance + 1);
            }
        }
        return -1;
    }

private:
    void add(Mask image, int distance) {
        if (seen[image] != epoch) {
            seen[image] = epoch;
            queue.push_back({image, distance});
        }
    }

    const int n;
    const Mask full;
    uint32_t epoch = 0;
    std::vector<uint32_t> seen;
    std::vector<std::pair<Mask, int>> queue;
    const bool use_collapse;
};

bool connected_and_synchronizing(const Candidate& candidate, bool sync, bool use_collapse) {
    auto rows = candidate.rows;
    const int n = rows[0].size();
    Row collapse(n);
    std::iota(collapse.begin(), collapse.end(), 0);
    for (int i = 0; i < n; ++i) {
        if ((candidate.target >> i) & 1) {
            collapse[i] = candidate.representative;
        }
    }
    if (use_collapse) {
        rows.push_back(collapse);
    }

    for (int source = 0; source < n; ++source) {
        Mask reachable = Mask(1) << source;
        while (true) {
            Mask expanded = reachable;
            for (const auto& row : rows) {
                for (Mask left = reachable; left != 0; left &= left - 1) {
                    expanded |= Mask(1) << row[__builtin_ctz(left)];
                }
            }
            if (reachable == expanded) {
                break;
            }
            reachable = expanded;
        }
        if (reachable != ((Mask(1) << n) - 1)) {
            return false;
        }
    }
    if (!sync) {
        return true;
    }

    std::vector<bool> merged(n * n);
    int known = n;
    for (int i = 0; i < n; ++i) {
        merged[i * n + i] = true;
    }
    for (;;) {
        const int old_known = known;
        for (int a = 0; a < n; ++a) {
            for (int b = 0; b < n; ++b) {
                if (merged[a * n + b]) {
                    continue;
                }
                for (const auto& row : rows) {
                    if (merged[row[a] * n + row[b]]) {
                        merged[a * n + b] = true;
                        ++known;
                        break;
                    }
                }
            }
        }
        if (old_known == known) {
            return known == n * n;
        }
    }
}

Candidate extension(Candidate candidate, bool use_collapse) {
    const int n = candidate.rows[0].size();
    Row splitting = candidate.rows[0];
    if (use_collapse) {
        std::iota(splitting.begin(), splitting.end(), 0);
        for (int i = 0; i < n; ++i) {
            if ((candidate.target >> i) & 1) {
                splitting[i] = candidate.representative;
            }
        }
        candidate.rows.push_back(splitting);
    }
    for (auto& row : candidate.rows) {
        row.push_back(n);
    }
    for (int i = 0; i < n; ++i) {
        if ((candidate.target >> i) & 1) {
            splitting[i] = n;
        }
    }
    splitting.push_back(candidate.representative);
    candidate.rows.push_back(splitting);
    return candidate;
}

Candidate random_candidate(int n, int alphabet, std::mt19937_64& rng) {
    std::vector<Row> rows;
    for (int letter = 0; letter < alphabet; ++letter) {
        Row row(n);
        std::iota(row.begin(), row.end(), 0);
        std::shuffle(row.begin(), row.end(), rng);
        rows.push_back(row);
    }
    const int representative = rng() % n;
    return {rows, Mask(rng() % (Mask(1) << n)) | (Mask(1) << representative),
            representative};
}

void print(const Candidate& candidate, int score) {
    std::cout << candidate.rows[0].size() << " " << candidate.rows.size()
              << " " << score << " " << candidate.target
              << " " << candidate.representative;
    for (const auto& row : candidate.rows) {
        std::cout << " ";
        for (const int state : row) {
            std::cout << static_cast<char>('a' + state);
        }
    }
    std::cout << std::endl;
}

bool has_full_cycle(const Row& row) {
    size_t length = 1;
    int next = row[0];
    while (next != 0 && length < row.size()) {
        next = row[next];
        ++length;
    }
    return next == 0 && length == row.size();
}

int split_binary(const Row& first, const Row& second, int old_target) {
    const int old_n = first.size();
    const int n = old_n + 1;
    const std::vector<Row> old_rows{first, second};
    Score score(n, false);
    int record = 0;
    uint64_t tested = 0;
    uint64_t excess = 0;
    for (int copied = 0; copied < old_n; ++copied) {
        std::vector<std::pair<int, int>> incoming;
        for (int letter = 0; letter < 2; ++letter) {
            for (int state = 0; state < old_n; ++state) {
                if (old_rows[letter][state] == copied) {
                    incoming.push_back({letter, state});
                }
            }
        }
        for (Mask redirects = 1; redirects < (Mask(1) << incoming.size()); ++redirects) {
            Candidate candidate{old_rows, Mask(1) << old_target, old_target};
            for (auto& row : candidate.rows) {
                row.push_back(0);
            }
            for (Mask left = redirects; left; left &= left - 1) {
                const auto [letter, state] = incoming[__builtin_ctz(left)];
                candidate.rows[letter][state] = old_n;
            }
            for (int x = 0; x < n; ++x) {
                candidate.rows[0][old_n] = x;
                for (int y = 0; y < n; ++y) {
                    candidate.rows[1][old_n] = y;
                    for (int target : {old_target, old_n}) {
                        if (target == old_n && copied != old_target) {
                            continue;
                        }
                        candidate.target = Mask(1) << target;
                        candidate.representative = target;
                        ++tested;
                        const int distance = score(candidate);
                        if (distance <= record ||
                            !connected_and_synchronizing(candidate, true, false)) {
                            continue;
                        }
                        if (distance > 2 * n - 2) {
                            ++excess;
                        }
                        record = distance;
                        print(candidate, record);
                    }
                }
            }
        }
    }
    std::cout << "trials " << tested << " increasing-excess-records " << excess << std::endl;
    return 0;
}

int series_search(int n, int iterations, int alphabet, bool keep_lift) {
    if (n < 4 || n > 18 || iterations <= 0 || alphabet < 2) {
        return 1;
    }
    std::mt19937_64 rng(n * 9599 + alphabet + (keep_lift ? 1 : 0));
    Score score(n + 1, false);
    Score base_score(n, false);
    int best = 0;
    Candidate current;
    int current_distance = -1;
    for (int trial = 0; trial < iterations; ++trial) {
        const bool restart = current_distance < 0 || trial % 2500 == 0;
        Candidate next;
        if (restart) {
            next = random_candidate(n, alphabet, rng);
            auto& h = next.rows[0];
            const int p = next.representative;
            h[p] = p;
            const int x = (p + 1 + rng() % (n - 1)) % n;
            h[x] = p;
            next.target = Mask(1) << x;
            if (rng() % 2 == 0) {
                h[rng() % n] = p;
            }
        } else {
            next = current;
            const int move = rng() % 12;
            const int p = next.representative;
            if (move < 6) {
                auto& row = next.rows[rng() % alphabet];
                const int x = rng() % n;
                const int y = rng() % n;
                if (move < 3) {
                    std::swap(row[x], row[y]);
                } else {
                    row[x] = y;
                }
            } else if (move < 10) {
                const int x = rng() % n;
                if (x != p) {
                    const Mask bit = Mask(1) << x;
                    next.target ^= bit;
                    if ((next.target & bit) != 0) {
                        next.rows[0][x] = p;
                    }
                }
            } else {
                next.representative = rng() % n;
                next.rows[0][next.representative] = next.representative;
            }
        }
        const int p = next.representative;
        if (next.rows[0][p] != p) {
            continue;
        }
        next.target &= fiber(next.rows[0], p) & ~(Mask(1) << p);
        if (next.target == 0) {
            continue;
        }
        Candidate first = extension(next, false);
        first.target = fiber(first.rows.back(), p);
        first.representative = p;
        if (!keep_lift) {
            first.rows.erase(first.rows.begin());
        }
        const int distance = score(first);
        if (distance < 0 ||
            (!restart && distance < current_distance - int(rng() % 45 == 0 ? 4 : 0))) {
            continue;
        }
        if (!connected_and_synchronizing(first, false, false)) {
            continue;
        }
        const int bound = 2 * n + 2;
        if (distance > best && connected_and_synchronizing(first, true, false)) {
            best = distance;
            std::cout << base_score(next) << " " << first.target << " ";
            print(next, distance);
            if (distance + 1 > bound) {
                return 0;
            }
        }
        current = next;
        current_distance = distance;
    }
    return 0;
}

int main(int argc, char** argv) {
    if (argc == 6 && std::string(argv[1]) == "series") {
        return series_search(std::stoi(argv[2]), std::stoi(argv[3]), std::stoi(argv[4]),
                             std::string(argv[5]) == "keep");
    }
    if (argc == 2 && std::string(argv[1]) == "split-binary") {
        return split_binary({5, 3, 1, 2, 3, 1, 6}, {0, 0, 6, 6, 6, 5, 4}, 6);
    }
    if (argc != 4 && argc != 5) {
        return 1;
    }
    const int n = std::stoi(argv[1]);
    const int iterations = std::stoi(argv[2]);
    const int alphabet = std::stoi(argv[3]);
    if (n < 3 || n > 20 || iterations <= 0 || alphabet <= 0) {
        return 1;
    }
    std::mt19937_64 rng(n * 8131 + alphabet);
    const std::string mode = argc == 5 ? argv[4] : "collapse";
    const bool use_collapse = mode != "fiber" && mode != "fiber-direct";
    const bool permutation_mode = mode == "perm-twocomplement";
    const bool complement_two = mode == "twocomplement" || permutation_mode;
    const bool direct = mode == "fiber-direct" || complement_two;
    Score score(n, use_collapse);
    int record = 0;
    Candidate current;
    int current_score = -1;
    for (int trial = 0; trial < iterations; ++trial) {
        Candidate next;
        if (current_score < 0 || trial % 4000 == 0) {
            next = random_candidate(n, alphabet, rng);
            if (!use_collapse) {
                auto& first = next.rows[0];
                for (int i = 0; i < 2; ++i) {
                    first[rng() % n] = next.representative;
                }
            }
        } else {
            next = current;
            const int kind = rng() % 12;
            if (kind < 6) {
                auto& row = next.rows[rng() % alphabet];
                const auto first = rng() % n;
                const auto second = rng() % n;
                if (kind < 3 || permutation_mode) {
                    std::swap(row[first], row[second]);
                } else {
                    row[first] = second;
                }
            } else if (kind < 10) {
                next.target ^= Mask(1) << (rng() % n);
                if (complement_two) {
                    next.target ^= Mask(1) << (rng() % n);
                }
            } else {
                next.representative = rng() % n;
                next.target |= Mask(1) << next.representative;
            }
        }

        if (permutation_mode &&
            std::any_of(next.rows.begin(), next.rows.end(), has_full_cycle)) {
            continue;
        }
        if (!use_collapse) {
            next.target = fiber(next.rows[0], next.representative);
        }
        if (complement_two && __builtin_popcount(next.target) != n - 2) {
            continue;
        }
        const int next_score = score(next);
        const bool restart = trial % 4000 == 0;
        if (next_score < 0 ||
            (!restart && next_score < current_score - int(rng() % 80 == 0 ? 4 : 0))) {
            continue;
        }
        if (!connected_and_synchronizing(next, false, use_collapse && !permutation_mode)) {
            continue;
        }
        if (next_score > record &&
            (direct ? connected_and_synchronizing(extension(next, use_collapse), true, false)
                    : connected_and_synchronizing(next, true, use_collapse))) {
            record = next_score;
            print(next, record);
            if (record >= 2 * n) return 0;
        }
        current = next;
        current_score = next_score;
    }
}
