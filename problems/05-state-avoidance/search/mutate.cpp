#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint32_t;
using Letter = std::vector<int>;
using Automaton = std::vector<Letter>;

// Ferens–Szykuła–Vorel, MFCS 2021, Section 2. The states here are zero-based.
Automaton lower_bound_family(int n) {
    Automaton letters(2, Letter(n));
    letters[0] = {1, 0, 0};
    letters[1] = {0, 2, 3};
    for (int i = 3; i < n - 1; ++i) {
        for (auto& letter : letters) letter.push_back(i + 1);
    }
    letters[0].push_back(3);
    letters[1].push_back(1);
    return letters;
}

bool strongly_connected(const Automaton& letters) {
    int n = int(letters.front().size());
    for (bool reverse : {false, true}) {
        std::array<Mask, 24> edges{};
        for (const auto& letter : letters) {
            for (int i = 0; i < n; ++i) {
                int j = letter[i];
                if (reverse) edges[j] |= Mask(1) << i;
                else edges[i] |= Mask(1) << j;
            }
        }
        Mask seen = 1, pending = 1;
        while (pending) {
            Mask next = edges[std::countr_zero(pending)] & ~seen;
            pending &= pending - 1;
            seen |= next;
            pending |= next;
        }
        if (seen != (Mask(1) << n) - 1) return false;
    }
    return true;
}

// All unordered pairs merge iff the automaton synchronizes. Propagate
// mergeability from the diagonal in the reverse graph of pairs.
bool synchronizing(const Automaton& letters) {
    int n = int(letters.front().size());
    std::vector<std::array<Mask, 24>> preimages(letters.size());
    for (size_t a = 0; a < letters.size(); ++a) {
        for (int i = 0; i < n; ++i) preimages[a][letters[a][i]] |= Mask(1) << i;
    }
    std::array<Mask, 24> seen{};
    std::vector<std::pair<int, int>> queue;
    queue.reserve(n * (n + 1) / 2);
    for (int i = 0; i < n; ++i) {
        seen[i] = Mask(1) << i;
        queue.emplace_back(i, i);
    }
    for (size_t at = 0; at < queue.size(); ++at) {
        auto [i, j] = queue[at];
        for (const auto& preimage : preimages) {
            for (Mask left = preimage[i]; left; left &= left - 1) {
                int source = std::countr_zero(left);
                Mask unseen = preimage[j] & ~seen[source];
                for (; unseen; unseen &= unseen - 1) {
                    int other = std::countr_zero(unseen);
                    seen[source] |= Mask(1) << other;
                    seen[other] |= Mask(1) << source;
                    queue.emplace_back(source, other);
                }
            }
        }
    }
    return queue.size() == size_t(n * (n + 1) / 2);
}

struct Result {
    // Distances beyond the depth limit, including infinity, are all represented
    // by limit + 1. Such an entry triggers the exact Python verifier.
    int distance;
    int target;
};

class ImageSearch {
public:
    explicit ImageSearch(int n) : n(n), full((Mask(1) << n) - 1), seen(full + 1) {}

    Result avoid(const Automaton& letters, int limit, Mask targets = 0) {
        if (++generation == 0) {
            std::fill(seen.begin(), seen.end(), 0);
            generation = 1;
        }
        queue.clear();
        queue.push_back(full);
        seen[full] = generation;
        Mask remaining = targets ? targets : full;
        constexpr int chunk_bits = 4;
        constexpr int chunk_values = 1 << chunk_bits;
        int chunks = (n + chunk_bits - 1) / chunk_bits;
        std::array<std::array<std::array<Mask, chunk_values>, 5>, 5> images;
        for (size_t a = 0; a < letters.size(); ++a) {
            for (int chunk = 0; chunk < chunks; ++chunk) {
                auto& row = images[a][chunk];
                row[0] = 0;
                for (int value = 1; value < chunk_values; ++value) {
                    int state = chunk * chunk_bits + std::countr_zero(unsigned(value));
                    Mask bit = state < n ? Mask(1) << letters[a][state] : 0;
                    row[value] = row[value & (value - 1)] | bit;
                }
            }
        }
        size_t read = 0;
        for (int depth = 1; depth <= limit && read < queue.size(); ++depth) {
            size_t end = queue.size();
            while (read < end) {
                Mask states = queue[read++];
                for (size_t a = 0; a < letters.size(); ++a) {
                    Mask image = 0;
                    for (int chunk = 0; chunk < chunks; ++chunk) {
                        image |= images[a][chunk][(states >> (chunk * chunk_bits))
                                                 & (chunk_values - 1)];
                    }
                    Mask next = remaining & image;
                    if (!next) return {depth, std::countr_zero(remaining)};
                    remaining = next;
                    if (seen[image] != generation) {
                        seen[image] = generation;
                        queue.push_back(image);
                    }
                }
            }
        }
        return {limit + 1, std::countr_zero(remaining)};
    }

    const int n;

private:
    const Mask full;
    std::uint32_t generation = 0;
    std::vector<std::uint32_t> seen;
    std::vector<Mask> queue;
};

bool distinct_letters(const Automaton& letters) {
    for (size_t a = 0; a < letters.size(); ++a) {
        for (size_t b = 0; b < a; ++b) {
            if (letters[a] == letters[b]) return false;
        }
    }
    return true;
}

bool all_letters_essential(const Automaton& letters) {
    auto reduced = letters;
    for (size_t a = 0; a < letters.size(); ++a) {
        reduced.erase(reduced.begin() + a);
        if (strongly_connected(reduced) && synchronizing(reduced)) return false;
        reduced.insert(reduced.begin() + a, letters[a]);
    }
    return true;
}

struct Best {
    ImageSearch& search;
    std::uint64_t tried = 0;
    std::uint64_t distinct = 0;
    std::uint64_t rejected = 0;
    std::uint64_t above = 0;
    Result result{0, 0};
    Automaton witness;
    std::array<Result, 6> essential_results{};
    std::array<Automaton, 6> essential_witnesses;

    explicit Best(ImageSearch& search) : search(search) {}

    int consider(const Automaton& letters) {
        ++tried;
        if (!distinct_letters(letters)) return 0;
        ++distinct;
        Result current = search.avoid(letters, 2 * search.n - 2);
        size_t alphabet = letters.size();
        bool possible_essential = alphabet > 2
            && current.distance > essential_results[alphabet].distance;
        if (current.distance > result.distance || possible_essential
                || current.distance == 2 * search.n - 1) {
            if (!strongly_connected(letters) || !synchronizing(letters)) {
                ++rejected;
                return 0;
            }
            if (current.distance > result.distance) {
                result = current;
                witness = letters;
            }
            if (possible_essential && all_letters_essential(letters)) {
                essential_results[alphabet] = current;
                essential_witnesses[alphabet] = letters;
            }
            if (current.distance == 2 * search.n - 1) {
                ++above;
                print("above-bound", current, letters);
            }
        }
        return current.distance;
    }

    void report(const std::string& phase) const {
        std::cout << "count " << search.n << ' ' << phase << ' ' << tried << ' '
                  << distinct << ' ' << rejected << ' ' << above << '\n';
        if (!witness.empty()) print(phase, result, witness);
        for (size_t alphabet = 3; alphabet < essential_witnesses.size(); ++alphabet) {
            if (!essential_witnesses[alphabet].empty()) {
                print(phase + "-essential", essential_results[alphabet],
                      essential_witnesses[alphabet]);
            }
        }
    }

    void print(const std::string& phase, Result item, const Automaton& letters) const {
        std::cout << "witness " << search.n << ' ' << phase << ' '
                  << item.target << ' ' << item.distance;
        for (const auto& letter : letters) {
            std::cout << ' ';
            for (int state : letter) std::cout << char('a' + state);
        }
        std::cout << '\n';
    }
};

// A letter may begin as a duplicate that becomes distinct after edits.
void edit_neighborhood(Automaton& letters, Best& best, int start, int edits) {
    best.consider(letters);
    if (edits == 0) return;
    int n = best.search.n;
    int entries = int(letters.size()) * n;
    for (int entry = start; entry < entries; ++entry) {
        int& destination = letters[entry / n][entry % n];
        int original = destination;
        for (destination = 0; destination < n; ++destination) {
            if (destination == original) continue;
            edit_neighborhood(letters, best, entry + 1, edits - 1);
        }
        destination = original;
    }
}

void two_edits(Automaton letters, Best& best) {
    edit_neighborhood(letters, best, 0, 2);
}

Letter identity(int n) {
    Letter letter(n);
    std::iota(letter.begin(), letter.end(), 0);
    return letter;
}

Letter compose(const Letter& first, const Letter& second) {
    Letter result;
    for (int state : first) result.push_back(second[state]);
    return result;
}

std::vector<Automaton> extensions(const Automaton& binary) {
    int n = int(binary[0].size());
    std::vector<Automaton> seeds;
    for (Letter third : {binary[0], binary[1], identity(n),
                         compose(binary[0], binary[1]), compose(binary[1], binary[0])}) {
        seeds.push_back({binary[0], binary[1], std::move(third)});
    }
    return seeds;
}

void new_state_arrows(Automaton& letters, size_t at, Best& best) {
    if (at == letters.size()) {
        best.consider(letters);
        return;
    }
    int& arrow = letters[at].back();
    int prior = arrow;
    for (arrow = 0; arrow < best.search.n; ++arrow) {
        new_state_arrows(letters, at + 1, best);
    }
    arrow = prior;
}

void split_state(const Automaton& smaller, Best& best, bool all_arrows = false) {
    int n = best.search.n;
    for (int cloned = 0; cloned < n - 1; ++cloned) {
        Automaton base = smaller;
        std::vector<std::pair<int, int>> incoming;
        for (size_t a = 0; a < base.size(); ++a) {
            base[a].push_back(base[a][cloned]);
            for (int i = 0; i < n; ++i) {
                if (base[a][i] == cloned) incoming.emplace_back(int(a), i);
            }
        }
        std::uint64_t choices = std::uint64_t(1) << incoming.size();
        for (std::uint64_t selected = 1; selected < choices; ++selected) {
            Automaton letters = base;
            for (size_t i = 0; i < incoming.size(); ++i) {
                if ((selected & (std::uint64_t(1) << i)) != 0) {
                    auto [a, source] = incoming[i];
                    letters[a][source] = n - 1;
                }
            }
            if (all_arrows) {
                new_state_arrows(letters, 0, best);
                continue;
            }
            best.consider(letters);
            // Vary one outgoing arrow of the new state as well.
            for (auto& letter : letters) {
                int prior = letter.back();
                for (int target = 0; target < n; ++target) {
                    if (target == prior) continue;
                    letter.back() = target;
                    best.consider(letters);
                }
                letter.back() = prior;
            }
        }
    }
}

void climb(std::vector<Automaton> seeds, Best& best, std::mt19937& generator,
           int iterations) {
    // Restart regularly. At a quarter of moves propose two through eight
    // simultaneous edits. Occasionally accept a lower-scoring candidate.
    for (int step = 0, score = 0; step < iterations;) {
        auto trial = seeds[generator() % seeds.size()];
        score = best.consider(trial);
        for (int round = 0; round < 256 && step < iterations; ++round, ++step) {
            auto next = trial;
            int edits = generator() % 4 == 0 ? 2 + int(generator() % 7) : 1;
            for (int edit = 0; edit < edits; ++edit) {
                size_t letter = generator() % next.size();
                int state = generator() % best.search.n;
                next[letter][state] = generator() % best.search.n;
            }
            int next_score = best.consider(next);
            if (next_score > 0 && (next_score >= score || generator() % 29 == 0)) {
                trial = std::move(next);
                score = next_score;
            }
        }
    }
}

void common_chain(int first, int last) {
    for (int n = first; n <= last; ++n) {
        ImageSearch search(n);
        int limit = 2 * n - 2;
        std::vector<Letter> letters;
        for (int code = 0; code < 256; ++code) {
            Letter letter(n);
            int at = code;
            for (int i : {0, 1, 2, n - 1}) {
                letter[i] = at % 4;
                at /= 4;
            }
            for (int i = 3; i < n - 1; ++i) letter[i] = i + 1;
            // A letter in a counterexample must have the target on a cycle,
            // or repetitions of that letter avoid the target in <= n steps.
            int q = 0;
            for (int length = 1; length <= n; ++length) {
                q = letter[q];
                if (q == 0) {
                    letters.push_back(std::move(letter));
                    break;
                }
            }
        }

        std::vector<std::vector<bool>> compatible(
            letters.size(), std::vector<bool>(letters.size()));
        unsigned pairs = 0, triples = 0, eligible = 0, above = 0;
        Best output(search);
        for (size_t b = 0; b < letters.size(); ++b) {
            for (size_t a = 0; a < b; ++a) {
                const Automaton pair = {letters[a], letters[b]};
                auto result = search.avoid(pair, limit, 1);
                if (result.distance > limit) {
                    compatible[a][b] = true;
                    ++pairs;
                    if (strongly_connected(pair) && synchronizing(pair)) {
                        ++above;
                        output.print("above-bound", result, pair);
                    }
                }
            }
        }
        for (size_t c = 0; c < letters.size(); ++c) {
            for (size_t b = 0; b < c; ++b) {
                if (!compatible[b][c]) continue;
                for (size_t a = 0; a < b; ++a) {
                    if (!compatible[a][b] || !compatible[a][c]) continue;
                    ++triples;
                    const Automaton trial = {letters[a], letters[b], letters[c]};
                    if (!strongly_connected(trial) || !synchronizing(trial)) continue;
                    ++eligible;
                    auto result = search.avoid(trial, limit, 1);
                    if (result.distance > limit) {
                        ++above;
                        output.print("above-bound", result, trial);
                    }
                }
            }
        }
        std::cout << "chain " << n << ' ' << letters.size() << ' ' << pairs << ' '
                  << triples << ' ' << eligible << ' ' << above << std::endl;
    }
}

Automaton exceptional_seven() {
    // Ferens–Szykuła–Vorel, Figure 3, q1 through q7.
    return {{5, 0, 2, 3, 2, 0, 0}, {0, 2, 3, 4, 5, 6, 1}};
}

void exception_search(int last) {
    std::mt19937 generator(0x5A7E7007);
    const auto original = exceptional_seven();
    Automaton former_binary = original;
    Automaton former_essential;
    for (int n = 7; n <= last; ++n) {
        ImageSearch search(n);
        if (n == 7) {
            Best base(search);
            base.consider(original);
            if (base.result.distance != 12) {
                throw std::runtime_error("unexpected threshold for exceptional seven-state DFA");
            }
            base.report("exception-reference");
        }
        std::vector<Automaton> seeds;
        if (n == 7) {
            seeds.push_back(original);
        } else {
            Best binary_split(search);
            split_state(former_binary, binary_split, n <= 9);
            binary_split.report("exception-binary-split");
            if (!binary_split.witness.empty()) seeds.push_back(binary_split.witness);
            Best ternary_split(search);
            for (const auto& seed : extensions(former_binary)) {
                split_state(seed, ternary_split, n == 8);
            }
            if (!former_essential.empty()) split_state(former_essential, ternary_split, n <= 9);
            ternary_split.report("exception-ternary-split");
            if (!ternary_split.essential_witnesses[3].empty()) {
                seeds.push_back(ternary_split.essential_witnesses[3]);
            }
            // Insert a block of states at each edge of the six-cycle of b.
            // The added states are fixed by a, as are q3 and q4 of Figure 3.
            for (int source = 1; source < 7; ++source) {
                auto elongated = original;
                elongated[0] = identity(n);
                std::copy(original[0].begin(), original[0].end(), elongated[0].begin());
                int dest = elongated[1][source];
                elongated[1][source] = 7;
                for (int added = 7; added < n - 1; ++added) {
                    elongated[1].push_back(added + 1);
                }
                elongated[1].push_back(dest);
                seeds.push_back(std::move(elongated));
            }
        }
        Best binary_edits(search);
        Best ternary_edits(search);
        std::vector<Automaton> walk_seeds;
        for (const auto& seed : seeds) {
            if (seed.size() == 2) {
                two_edits(seed, binary_edits);
                for (const auto& extension : extensions(seed)) {
                    two_edits(extension, ternary_edits);
                }
            } else {
                two_edits(seed, ternary_edits);
            }
            walk_seeds.push_back(seed);
        }
        binary_edits.report("exception-binary-two-edits");
        ternary_edits.report("exception-ternary-two-edits");
        if (!binary_edits.witness.empty()) {
            former_binary = binary_edits.witness;
            for (const auto& extension : extensions(former_binary)) {
                walk_seeds.push_back(extension);
            }
        }
        former_essential = ternary_edits.essential_witnesses[3];
        if (n == 8 && !former_essential.empty()) {
            Best focused(search);
            auto focus = former_essential;
            edit_neighborhood(focus, focused, 0, 3);
            focused.report("exception-essential-three-edits");
        }
        if (!former_essential.empty()) walk_seeds.push_back(former_essential);
        Best walk(search);
        climb(walk_seeds, walk, generator, 40'000);
        walk.report("exception-walk");
        std::cout.flush();
    }
}

void run(int first, int last, int iterations) {
    std::mt19937 generator(0x5A7E2026);
    for (int n = first; n <= last; ++n) {
        ImageSearch search(n);
        const auto family = lower_bound_family(n);
        auto seeds = extensions(family);
        Best base(search);
        base.consider(family);
        if (base.result.distance != (n == 5 ? 8 : 2 * n - 3)) {
            throw std::runtime_error("unexpected threshold in the reference family");
        }
        base.report("reference");
        Best binary(search);
        two_edits(family, binary);
        binary.report("binary-two-edits");
        Best ternary(search);
        for (const auto& seed : seeds) two_edits(seed, ternary);
        ternary.report("ternary-two-edits");
        if (n >= 6) {
            Best split(search);
            const auto previous = lower_bound_family(n - 1);
            split_state(previous, split);
            for (const auto& seed : extensions(previous)) split_state(seed, split);
            split.report("split-state");
            if (!split.essential_witnesses[3].empty()) {
                Best split_edits(search);
                two_edits(split.essential_witnesses[3], split_edits);
                split_edits.report("split-state-two-edits");
                seeds.push_back(split.essential_witnesses[3]);
                if (!split_edits.essential_witnesses[3].empty()) {
                    seeds.push_back(split_edits.essential_witnesses[3]);
                }
            }
        }
        if (!ternary.witness.empty()) seeds.push_back(ternary.witness);
        if (!ternary.essential_witnesses[3].empty()) {
            seeds.push_back(ternary.essential_witnesses[3]);
        }
        seeds.push_back({family[0], family[1], identity(n), compose(family[1], family[0])});
        seeds.push_back({family[0], family[1], identity(n), compose(family[1], family[0]),
                         compose(family[0], family[1])});
        Best walk(search);
        climb(seeds, walk, generator, iterations);
        walk.report("mutation-walk");
        std::cout.flush();
    }
}

int main(int argc, char** argv) {
    int first = argc > 1 ? std::stoi(argv[1]) : 5;
    int last = argc > 2 ? std::stoi(argv[2]) : 16;
    std::string mode = argc == 4 ? argv[3] : "";
    bool chain = mode == "chain";
    bool exception = mode == "exception";
    int iterations = argc > 3 && !chain && !exception ? std::stoi(argv[3]) : 40'000;
    if (argc > 4 || first < 5 || first > last || last > 20 || iterations < 0) {
        std::cerr << "Usage: mutate [first n >= 5] [last n <= 20] [walk steps per n | chain | exception]\n";
        return 2;
    }
    if (chain) common_chain(first, last);
    else if (exception) exception_search(last);
    else run(first, last, iterations);
}
