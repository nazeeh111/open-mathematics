#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <span>
#include <string>
#include <vector>

using Alphabet = std::vector<int>;
constexpr int max_n = 7;
constexpr int max_subsets = 1 << max_n;

struct Letter {
    std::array<uint8_t, max_n> row{};
    std::array<uint8_t, max_subsets> image{};
    uint64_t edges = 0;
};

struct Search {
    int n;
    int bound;
    int min_rank;
    int full;
    std::vector<Letter> letters;

    template<bool seek_avoidance>
    bool walk(std::span<const int> alphabet) const {
        std::array<uint64_t, 2> seen{};
        std::array<uint8_t, max_subsets> queue;
        queue[0] = full;
        seen[full >> 6] |= uint64_t(1) << (full & 63);
        int back = 1, front = 0;
        for (int depth = 0; front < back; ++depth) {
            if (seek_avoidance && depth == bound) return false;
            const int end_of_layer = back;
            while (front < end_of_layer) {
                const int set = queue[front++];
                for (int id : alphabet) {
                    const int image = letters[id].image[set];
                    if (seek_avoidance ? !(image & 1) : std::has_single_bit(unsigned(image))) {
                        return true;
                    }
                    const uint64_t bit = uint64_t(1) << (image & 63);
                    uint64_t& seen_word = seen[image >> 6];
                    if (!(seen_word & bit)) {
                        seen_word |= bit;
                        queue[back++] = image;
                    }
                }
            }
        }
        return false;
    }

    int connectivity_cut(std::span<const int> alphabet) const {
        uint64_t edges = 0;
        for (int id : alphabet) edges |= letters[id].edges;
        std::array<unsigned, max_n> adjacent{};
        for (int i = 0; i < n; ++i) {
            adjacent[i] = ((edges >> (i * n)) & full) | (1u << i);
        }
        for (int k = 0; k < n; ++k) {
            for (int i = 0; i < n; ++i) {
                if (adjacent[i] & (1u << k)) adjacent[i] |= adjacent[k];
            }
        }
        unsigned smallest = full;
        for (int i = 0; i < n; ++i) {
            if (std::popcount(adjacent[i]) < std::popcount(smallest)) smallest = adjacent[i];
        }
        return smallest == unsigned(full) ? 0 : int(smallest);
    }

    void generate(int s, Letter& letter) {
        if (s != n) {
            for (int t = 0; t < n; ++t) {
                letter.row[s] = t;
                generate(s + 1, letter);
            }
            return;
        }
        unsigned range = 0;
        for (int i = 0; i < n; ++i) range |= 1u << letter.row[i];
        if (!(range & 1) || std::popcount(range) < min_rank) return;
        for (int set = 1; set <= full; ++set) {
            const int i = std::countr_zero(unsigned(set));
            letter.image[set] = letter.image[set & (set - 1)] | (1u << letter.row[i]);
        }
        int image = full;
        for (int i = 0; i < bound; ++i) {
            const int next = letter.image[image];
            if (!(next & 1)) return;
            if (next == image) break;
            image = next;
        }
        letter.edges = 0;
        for (int i = 0; i < n; ++i) letter.edges |= uint64_t(1) << (i * n + letter.row[i]);
        letters.push_back(letter);
    }

    bool canonical(int id) const {
        const auto& row = letters[id].row;
        std::array<int, max_n> rename{}, inverse{};
        std::iota(rename.begin(), rename.end(), 0);
        do {
            for (int i = 0; i < n; ++i) inverse[rename[i]] = i;
            for (int i = 0; i < n; ++i) {
                const int destination = rename[row[inverse[i]]];
                if (destination < row[i]) return false;
                if (destination > row[i]) break;
            }
        } while (std::next_permutation(rename.begin() + 1, rename.begin() + n));
        return true;
    }

    void print_hit(std::span<const int> alphabet) const {
        std::cout << "hit";
        for (int id : alphabet) {
            std::cout << ' ';
            for (int s = 0; s < n; ++s) std::cout << char('a' + letters[id].row[s]);
        }
        std::cout << '\n';
    }

    struct Counts {
        uint64_t nodes = 0;
        uint64_t incompatible = 0;
        uint64_t disconnected = 0;
        uint64_t nonsync = 0;
        uint64_t hits = 0;
    };

    void assess(std::span<const int> alphabet, Counts& counts) const {
        if (connectivity_cut(alphabet)) {
            ++counts.disconnected;
        } else if (!walk<false>(alphabet)) {
            ++counts.nonsync;
        } else {
            ++counts.hits;
            print_hit(alphabet);
        }
    }

    std::vector<int> reachable(const Alphabet& alphabet, int start) const {
        std::array<bool, max_subsets> seen{};
        seen[start] = true;
        std::vector<int> queue{start};
        for (size_t i = 0; i < queue.size(); ++i) {
            for (int id : alphabet) {
                const int next = letters[id].image[queue[i]];
                if (!seen[next]) {
                    seen[next] = true;
                    queue.push_back(next);
                }
            }
        }
        return queue;
    }

    std::vector<int> obstruction(const Alphabet& required) const {
        std::vector<int> smallest;
        for (int i = 0; i < n; ++i) {
            auto reachable_states = reachable(required, 1 << i);
            if (reachable_states.size() < size_t(n) &&
                (smallest.empty() || reachable_states.size() < smallest.size())) {
                smallest = std::move(reachable_states);
            }
        }
        if (!smallest.empty()) return smallest;
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < i; ++j) {
                auto reachable_pairs = reachable(required, (1 << i) | (1 << j));
                const bool mergeable = std::any_of(reachable_pairs.begin(), reachable_pairs.end(),
                                                   [](int mask) { return std::has_single_bit(unsigned(mask)); });
                if (!mergeable && (smallest.empty() || reachable_pairs.size() < smallest.size())) {
                    smallest = std::move(reachable_pairs);
                }
            }
        }
        return smallest;
    }

    // Every solution must add a letter leaving the closed reachability set.
    // Branch on the first such letter that the solution contains.
    bool complete(Alphabet& required, const Alphabet& optional,
                  uint64_t budget, Counts& counts) const {
        if (counts.nodes >= budget) return false;
        ++counts.nodes;
        const auto closed = obstruction(required);
        if (closed.empty()) {
            ++counts.hits;
            print_hit(required);
            return true;
        }

        std::array<bool, max_subsets> in_closed{};
        for (int set : closed) in_closed[set] = true;
        Alphabet remaining, repairs;
        for (int id : optional) {
            const bool repair = std::any_of(closed.begin(), closed.end(),
                                            [&](int set) { return !in_closed[letters[id].image[set]]; });
            if (repair) repairs.push_back(id);
            else remaining.push_back(id);
        }
        if (repairs.empty()) {
            if (std::has_single_bit(unsigned(closed.front()))) ++counts.disconnected;
            else ++counts.nonsync;
            return true;
        }
        const auto repairs_start = remaining.size();
        for (int id : repairs) {
            required.push_back(id);
            if (!walk<true>(required)) remaining.push_back(id);
            else ++counts.incompatible;
            required.pop_back();
        }
        const auto repairs_end = remaining.size();
        for (size_t i = repairs_end; i > repairs_start; --i) {
            required.push_back(remaining.back());
            remaining.pop_back();
            const bool exhausted = complete(required, remaining, budget, counts);
            required.pop_back();
            if (!exhausted) return false;
        }
        return true;
    }
};

int main(int argc, char** argv) {
    if (argc != 6) {
        std::cerr << "usage: synthesize n bound min-rank binary|ternary|all nodes-per-anchor\n";
        return 2;
    }
    const int n = std::stoi(argv[1]);
    const int bound = std::stoi(argv[2]);
    const int rank = std::stoi(argv[3]);
    const std::string mode = argv[4];
    const uint64_t budget = std::stoull(argv[5]);
    if (n < 2 || n > max_n || bound < 1 || rank < 1 || rank > n ||
        (mode != "binary" && mode != "ternary" && mode != "all")) return 2;
    Search search{n, bound, rank, (1 << n) - 1, {}};
    Letter letter{};
    search.generate(0, letter);
    Search::Counts counts;
    uint64_t pair_trials = 0, pair_survivors = 0, triple_trials = 0;
    int anchors = 0, completed = 0;
    size_t max_interval = 0;
    for (int a = 0; a < int(search.letters.size()); ++a) {
        if (search.letters[a].row[0] == 0 || !search.canonical(a)) continue;
        ++anchors;
        Alphabet allowed{a};
        for (int b = 0; b < int(search.letters.size()); ++b) {
            if (a == b) continue;
            ++pair_trials;
            const std::array two{a, b};
            if (search.walk<true>(two)) continue;
            ++pair_survivors;
            if (mode != "all") search.assess(two, counts);
            allowed.push_back(b);
        }
        max_interval = std::max(max_interval, allowed.size());
        if (mode == "ternary") {
            for (size_t i = 1; i < allowed.size(); ++i) {
                const int cut = search.connectivity_cut(std::array{a, allowed[i]});
                for (size_t j = i + 1; j < allowed.size(); ++j) {
                    const std::array three{a, allowed[i], allowed[j]};
                    ++triple_trials;
                    if ((cut && !(search.letters[allowed[j]].image[cut] & ~cut)) ||
                        search.connectivity_cut(three)) {
                        ++counts.disconnected;
                    } else if (search.walk<true>(three)) {
                        ++counts.incompatible;
                    } else if (!search.walk<false>(three)) {
                        ++counts.nonsync;
                    } else {
                        ++counts.hits;
                        search.print_hit(three);
                    }
                }
            }
        }
        if (mode != "all") {
            ++completed;
        } else {
            Search::Counts local;
            Alphabet required{a};
            const Alphabet optional(allowed.begin() + 1, allowed.end());
            completed += search.complete(required, optional, budget, local);
            counts.nodes += local.nodes;
            counts.disconnected += local.disconnected;
            counts.nonsync += local.nonsync;
            counts.incompatible += local.incompatible;
            counts.hits += local.hits;
        }
    }
    std::cout << "summary n=" << n << " bound=" << bound << " min_rank=" << rank
              << " mode=" << mode << " budget=" << budget << " letters=" << search.letters.size()
              << " anchors=" << anchors << " completed=" << completed
              << " pair_trials=" << pair_trials << " pair_survivors=" << pair_survivors
              << " triple_trials=" << triple_trials << " max_interval=" << max_interval << " nodes=" << counts.nodes
              << " disconnected=" << counts.disconnected << " nonsync=" << counts.nonsync
              << " conflicts=" << counts.incompatible << " hits=" << counts.hits << '\n';
}
