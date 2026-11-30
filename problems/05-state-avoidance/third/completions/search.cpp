#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

using Mask = uint32_t;
using Row = std::vector<int>;
using Table = std::vector<Mask>;
using Alphabet = std::vector<Table>;
constexpr int infinity = std::numeric_limits<int>::max() / 2;

template<class Callback>
void bits(Mask mask, const Callback& callback) {
    while (mask) {
        const int i = std::countr_zero(mask);
        callback(i);
        mask &= mask - 1;
    }
}

Table image_table(const Row& row, int n) {
    Table table(Mask(1) << n);
    for (Mask mask = 1; mask < table.size(); ++mask) {
        table[mask] = table[mask & (mask - 1)] | (Mask(1) << row[std::countr_zero(mask)]);
    }
    return table;
}

struct Orbit {
    std::vector<int> distance;
    std::vector<Mask> order;
};

Orbit orbit(const Alphabet& alphabet, Mask start, int limit = infinity) {
    Orbit result{std::vector<int>(alphabet.front().size(), infinity), {start}};
    result.distance[start] = 0;
    for (size_t i = 0; i < result.order.size(); ++i) {
        const Mask mask = result.order[i];
        if (result.distance[mask] == limit) break;
        for (const auto& table : alphabet) {
            const Mask next = table[mask];
            if (result.distance[next] != infinity) continue;
            result.distance[next] = result.distance[mask] + 1;
            result.order.push_back(next);
        }
    }
    return result;
}

std::vector<int> avoiding_distances(const Orbit& orbit, int n) {
    const Mask full = (Mask(1) << n) - 1;
    std::vector<int> distance(full + 1, infinity);
    for (Mask mask : orbit.order) distance[full ^ mask] = orbit.distance[mask];
    for (int i = 0; i < n; ++i) {
        const Mask bit = Mask(1) << i;
        for (Mask mask = 0; mask <= full; ++mask) {
            if (!(mask & bit)) distance[mask] = std::min(distance[mask], distance[mask | bit]);
        }
    }
    return distance;
}

std::vector<int> subset_minima(std::vector<int> distance, int n) {
    for (int i = 0; i < n; ++i) {
        const Mask bit = Mask(1) << i;
        for (Mask mask = 0; mask < distance.size(); ++mask) {
            if (mask & bit) distance[mask] = std::min(distance[mask], distance[mask ^ bit]);
        }
    }
    return distance;
}

int proper_subset_minimum(Mask mask, const std::vector<int>& subset_distance) {
    int result = infinity;
    bits(mask, [&](int i) { result = std::min(result, subset_distance[mask ^ (Mask(1) << i)]); });
    return result;
}

struct Clause {
    Mask variables;
    Mask values;
};

struct Counts {
    uint64_t targets = 0;
    uint64_t done = 0;
    uint64_t nodes = 0;
    uint64_t leaves = 0;
    uint64_t survivors = 0;
    uint64_t clauses = 0;
    uint64_t learned = 0;
};

struct Search {
    int n;
    int threshold;
    const Alphabet& old;
    const Orbit& preimages;
    const std::vector<int>& tail;
    Mask target;
    Mask full;
    std::vector<int> variable;
    std::vector<Clause> clauses;
    std::vector<std::vector<Mask>> learned;
    std::vector<uint64_t> seen;
    std::vector<int> depth, via;
    std::vector<Mask> parent;
    uint64_t generation = 0;
    int vars = 0;
    uint64_t nodes = 0;
    uint64_t budget;
    Counts& counts;

    Search(int n_, int threshold_, const Alphabet& old_, const Orbit& prefixes_,
           const Orbit& preimages, const std::vector<int>& tail_, Mask target_,
           uint64_t budget_, Counts& counts_)
        : n(n_), threshold(threshold_), old(old_), preimages(preimages), tail(tail_),
          target(target_), full((Mask(1) << n) - 1), variable(n),
          seen(full + 1), depth(full + 1), via(full + 1),
          parent(full + 1), budget(budget_), counts(counts_) {
        for (int i = 0; i < n; ++i) {
            if (!(target & (Mask(1) << i))) variable[i] = ++vars;
        }
        ++vars;
        const Mask all_variables = (Mask(1) << vars) - 1;
        std::vector<int> projected(all_variables + 1, infinity);
        for (Mask mask : prefixes_.order) {
            if (prefixes_.distance[mask] + 1 >= threshold) break;
            Mask source = 0;
            bits(mask, [&](int i) { source |= Mask(1) << variable[i]; });
            projected[source] = std::min(projected[source], prefixes_.distance[mask]);
        }
        auto projected_min = subset_minima(projected, vars);
        auto preimage_min = subset_minima(preimages.distance, n);
        std::vector<int> last_needed(preimages.order.size());
        for (size_t i = 0; i < preimages.order.size(); ++i) {
            last_needed[i] = proper_subset_minimum(preimages.order[i], preimage_min);
        }
        for (Mask source = 1; source <= all_variables; ++source) {
            if (projected[source] >= proper_subset_minimum(source, projected_min)) continue;
            const int available = threshold - projected[source] - 2;
            for (size_t i = 0; i < preimages.order.size(); ++i) {
                const Mask values = preimages.order[i];
                if (preimages.distance[values] > available) break;
                if (last_needed[i] > available) clauses.push_back({source, values});
            }
        }
        // Shorter clauses imply supersets of their variables and accepted values.
        auto strength = [](const Clause& c) {
            return std::popcount(c.variables) + std::popcount(c.values);
        };
        std::sort(clauses.begin(), clauses.end(), [&](const Clause& a, const Clause& b) {
            return strength(a) < strength(b);
        });
        std::vector<Clause> irredundant;
        for (const auto& c : clauses) {
            if (std::none_of(irredundant.begin(), irredundant.end(), [&](const Clause& stronger) {
                return !(stronger.variables & ~c.variables) && !(stronger.values & ~c.values);
            })) irredundant.push_back(c);
        }
        clauses = std::move(irredundant);
        counts.clauses += clauses.size();
    }

    bool propagate(std::vector<Mask>& domains) const {
        bool changed;
        do {
            changed = false;
            for (const auto& c : clauses) {
                int candidates = 0, last = -1;
                bool satisfied = false;
                bits(c.variables, [&](int i) {
                    if (!(domains[i] & c.values)) return;
                    satisfied |= !(domains[i] & ~c.values);
                    ++candidates;
                    last = i;
                });
                if (satisfied) continue;
                if (!candidates) return false;
                if (candidates == 1) {
                    domains[last] &= c.values;
                    changed = true;
                }
            }
            for (const auto& c : learned) {
                int candidates = 0, last = -1;
                bool satisfied = false;
                for (int i = 0; i < vars; ++i) {
                    if (!(domains[i] & c[i])) continue;
                    satisfied |= !(domains[i] & ~c[i]);
                    ++candidates;
                    last = i;
                }
                if (satisfied) continue;
                if (!candidates) return false;
                if (candidates == 1) {
                    domains[last] &= c[last];
                    changed = true;
                }
            }
        } while (changed);
        return true;
    }

    void learn(const std::vector<Mask>& domains, Mask at, Mask image) {
        std::vector<Mask> clause(vars);
        Mask suffix = 0;
        for (Mask set : preimages.order) {
            if (!(set & image)) {
                suffix = set;
                break;
            }
        }
        if (preimages.distance[suffix] != tail[image]) std::abort();
        // With the same earlier entries, the witness reaches the same last h input.
        bits(at, [&](int i) { clause[variable[i]] |= suffix; });
        for (Mask s = at; s != full; s = parent[s]) {
            if (via[s] != -1) continue;
            bits(parent[s], [&](int i) {
                const int v = variable[i];
                clause[v] |= full ^ domains[v];
            });
        }
        for (int i = 0; i < vars; ++i) {
            if (clause[i] & domains[i]) std::abort();
        }
        learned.push_back(std::move(clause));
        ++counts.learned;
    }

    void leaf(const std::vector<Mask>& domains) {
        ++counts.leaves;
        ++generation;
        std::vector<Mask> queue{full};
        seen[full] = generation;
        depth[full] = 0;
        for (size_t k = 0; k < queue.size(); ++k) {
            const Mask state = queue[k];
            if (depth[state] + 1 >= threshold) break;
            Mask h_image = 0;
            bits(state, [&](int i) { h_image |= domains[variable[i]]; });
            if (depth[state] + 1 + tail[h_image] < threshold) {
                learn(domains, state, h_image);
                return;
            }
            for (int i = -1; i < int(old.size()); ++i) {
                const Mask next = i < 0 ? h_image : old[i][state];
                if (seen[next] == generation) continue;
                seen[next] = generation;
                depth[next] = depth[state] + 1;
                parent[next] = state;
                via[next] = i;
                queue.push_back(next);
            }
        }
        ++counts.survivors;
        std::cout << "survivor target=" << target << " threshold=" << threshold << " h=";
        for (int v : variable) std::cout << char('a' + std::countr_zero(domains[v]));
        std::cout << '\n';
    }

    bool enumerate(std::vector<Mask> domains) {
        if (nodes >= budget) return false;
        ++nodes;
        if (!propagate(domains)) return true;
        int next = -1, remaining = n + 1;
        for (int i = 0; i < vars; ++i) {
            const int size = std::popcount(domains[i]);
            if (size > 1 && size < remaining) {
                remaining = size;
                next = i;
            }
        }
        if (next < 0) {
            leaf(domains);
            return true;
        }
        auto choices = domains[next];
        while (choices) {
            const Mask bit = choices & -choices;
            choices ^= bit;
            domains[next] = bit;
            if (!enumerate(domains)) return false;
        }
        return true;
    }
};

Alphabet reverse_tables(const std::vector<Row>& rows, int n) {
    Alphabet result;
    for (const auto& row : rows) {
        Table inverse(Mask(1) << n);
        for (int i = 0; i < n; ++i) inverse[Mask(1) << row[i]] |= Mask(1) << i;
        for (Mask s = 1; s < inverse.size(); ++s) {
            const Mask bit = s & -s;
            if (s != bit) inverse[s] = inverse[s ^ bit] | inverse[bit];
        }
        result.push_back(std::move(inverse));
    }
    return result;
}

int main(int argc, char* argv[]) {
    if (argc < 7) {
        std::cerr << "usage: search name threshold max-complement budget row row [row ...]\n";
        return 2;
    }
    const std::string name = argv[1];
    const int limit = std::stoi(argv[2]);
    const int max_complement = std::stoi(argv[3]);
    const uint64_t budget = std::stoull(argv[4]);
    const int n = std::string(argv[5]).size();
    if (n < 3 || n > 18 || limit < 2 || max_complement < 1 || max_complement >= n) return 2;
    const Mask full = (Mask(1) << n) - 1;
    std::vector<Row> rows;
    Alphabet old;
    for (int i = 5; i < argc; ++i) {
        Row row;
        for (const char d : std::string(argv[i])) row.push_back(d - 'a');
        if (int(row.size()) != n ||
            std::any_of(row.begin(), row.end(), [&](int d) { return d < 0 || d >= n; })) return 2;
        old.push_back(image_table(row, n));
        rows.push_back(std::move(row));
    }
    auto prefixes = orbit(old, full, limit - 1);
    auto initial_distances = avoiding_distances(prefixes, n);
    auto reverse = reverse_tables(rows, n);
    std::vector<Counts> by_complement(max_complement + 1);
    uint64_t skipped = 0;
    for (Mask target = 1; target < full; ++target) {
        if (initial_distances[target] < limit) continue;
        const auto complement = n - std::popcount(target);
        if (complement > max_complement) {
            ++skipped;
            continue;
        }
        auto& counts = by_complement[complement];
        ++counts.targets;
        auto preimages = orbit(reverse, target, limit - 2);
        auto tail = avoiding_distances(preimages, n);
        Search search(n, limit, old, prefixes, preimages, tail, target, budget, counts);
        counts.done += search.enumerate(std::vector<Mask>(search.vars, full));
        counts.nodes += search.nodes;
    }
    std::cout << "case " << name << " size=" << n << " threshold=" << limit
              << " max_complement=" << max_complement << " budget=" << budget << " outside_slice=" << skipped << '\n';
    for (int c = 1; c <= max_complement; ++c) {
        const auto& count = by_complement[c];
        if (count.targets == 0) continue;
        std::cout << "complement=" << c << " targets=" << count.targets << " exhausted=" << count.done
                  << " nodes=" << count.nodes << " leaves=" << count.leaves << " survivors=" << count.survivors
                  << " clauses=" << count.clauses << " learned=" << count.learned << '\n';
    }
}
