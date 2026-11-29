#include <algorithm>
#include <array>
#include <deque>
#include <fstream>
#include <functional>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {
using Morphism = std::array<std::string, 5>;
using Words = std::vector<std::string>;
using Dictionary = std::unordered_set<std::string>;

const Morphism source{"01", "23", "4", "21", "0"};
const Morphism coding{"0000", "1011", "0011", "1101", "10"};
const Words initial{"ABCDADC", "CDADCBA"};

bool variable(char ch) {
    return ch >= 'A' && ch <= 'D';
}

std::string image(const std::string& word, const Morphism& morphism) {
    std::string result;
    for (char symbol : word) result += morphism.at(symbol - '0');
    return result;
}

std::set<std::string> pair_language() {
    std::set<std::string> pairs;
    for (const auto& block : source) {
        for (std::size_t i = 1; i < block.size(); ++i) pairs.insert(block.substr(i - 1, 2));
    }
    for (;;) {
        auto next = pairs;
        for (const auto& pair : pairs) {
            next.insert(std::string{source[pair[0] - '0'].back(), source[pair[1] - '0'].front()});
        }
        if (next == pairs) return pairs;
        pairs = std::move(next);
    }
}

class Language {
public:
    explicit Language(Morphism coding) : coding(std::move(coding)), pairs(pair_language()) {}

    std::vector<std::pair<std::string, std::vector<bool>>> cover(std::size_t length) const {
        Morphism parents{"0", "1", "2", "3", "4"};
        for (;;) {
            bool covers = std::all_of(parents.begin(), parents.end(), [&](const auto& parent) {
                return image(parent, coding).size() + 1 >= length;
            });
            if (covers) break;
            Morphism next;
            for (int i = 0; i < 5; ++i) next[i] = image(source[i], parents);
            parents = std::move(next);
        }

        std::vector<std::pair<std::string, std::vector<bool>>> result;
        for (const auto& pair : pairs) {
            auto parent = image(pair, parents);
            auto child = image(parent, coding);
            std::vector<bool> boundaries(child.size() + 1);
            boundaries[0] = true;
            std::size_t i = 0;
            for (char ch : parent) {
                i += coding[ch - '0'].size();
                boundaries[i] = true;
            }
            result.emplace_back(std::move(child), std::move(boundaries));
        }
        return result;
    }

    const Dictionary& factors(std::size_t length) {
        auto [entry, inserted] = by_length.try_emplace(length);
        if (inserted) {
            for (const auto& [word, boundaries] : cover(length)) {
                for (std::size_t i = 0; i + length <= word.size(); ++i) {
                    entry->second.insert(word.substr(i, length));
                }
            }
        }
        return entry->second;
    }

    bool has(const std::string& word) {
        return word.empty() || factors(word.size()).count(word);
    }

private:
    const Morphism coding;
    const std::set<std::string> pairs;
    std::unordered_map<std::size_t, Dictionary> by_length;
};

struct Edge {
    int before;
    std::string literal;
    int after;
};

using Trim = std::pair<std::string, std::string>;
using Fragments = std::vector<std::string>;

class Layer {
public:
    Layer(Morphism morphism, Language& parent, int window, int threshold)
        : morphism(std::move(morphism)), parent(parent), output(this->morphism) {
        std::set<std::string> starts, ends, partial_prefixes, partial_suffixes;
        std::map<std::string, std::vector<int>> profiles;
        if (std::set<std::string>(this->morphism.begin(), this->morphism.end()).size() != 5) {
            throw std::runtime_error("codeword images must be distinct");
        }
        for (const auto& [word, boundaries] : output.cover(window)) {
            for (std::size_t i = 0; i + window <= word.size(); ++i) {
                auto factor = word.substr(i, window);
                std::vector<int> profile;
                for (int offset = 0; offset < window; ++offset) {
                    if (boundaries[i + offset]) profile.push_back(offset);
                }
                auto [entry, inserted] = profiles.emplace(factor, profile);
                if (profile.empty() || entry->second != profile) {
                    throw std::runtime_error("cut profile is ambiguous or empty");
                }
                starts.insert(factor.substr(0, profile.front()));
                ends.insert(factor.substr(profile.back()));
            }
        }
        for (const auto& begin : starts) {
            for (const auto& finish : ends) {
                if (begin.size() + finish.size() >= static_cast<std::size_t>(threshold)) {
                    throw std::runtime_error("trims could erase a long variable");
                }
                trims.emplace_back(begin, finish);
            }
        }
        if (window > threshold) throw std::runtime_error("window exceeds threshold");
        for (const auto& image : this->morphism) {
            for (std::size_t i = 0; i < image.size(); ++i) partial_prefixes.insert(image.substr(0, i));
            for (std::size_t i = 1; i <= image.size(); ++i) partial_suffixes.insert(image.substr(i));
        }
        prefixes.assign(partial_prefixes.begin(), partial_prefixes.end());
        suffixes.assign(partial_suffixes.begin(), partial_suffixes.end());
        for (int i = 1; i < threshold; ++i) {
            const auto& short_factors = output.factors(i);
            shorts.insert(shorts.end(), short_factors.begin(), short_factors.end());
        }
    }

    bool compatible(const Fragments& state, int alphabet_size) {
        struct Constraint {
            int before;
            int after;
            const std::array<unsigned, 5>* allowed;
        };
        const unsigned full = (1U << alphabet_size) - 1;
        std::array<unsigned, 8> domain;
        domain.fill(full);
        std::vector<Constraint> constraints;
        for (const auto& fragment : state) {
            int before = -1;
            std::string literal;
            for (char ch : fragment + "~") {
                if (!variable(ch) && ch != '~') {
                    literal += ch;
                    continue;
                }
                const int after = ch == '~' ? -1 : 2 * (ch - 'A');
                if (before >= 0 && after >= 0) {
                    auto [entry, inserted] = seam_masks.try_emplace(literal);
                    if (inserted) {
                        for (int a = 0; a < alphabet_size; ++a) {
                            for (int b = 0; b < alphabet_size; ++b) {
                                if (output.has(char('0' + a) + literal + char('0' + b))) {
                                    entry->second[a] |= 1U << b;
                                }
                            }
                        }
                    }
                    constraints.push_back({before, after, &entry->second});
                } else {
                    unsigned options = 0;
                    for (int a = 0; a < alphabet_size; ++a) {
                        const char symbol = char('0' + a);
                        if (output.has(before < 0 ? literal + symbol : symbol + literal)) {
                            options |= 1U << a;
                        }
                    }
                    unsigned& choices = domain[before < 0 ? after : before];
                    choices &= options;
                    if (!choices) return false;
                }
                before = after < 0 ? -1 : after + 1;
                literal.clear();
            }
        }
        bool changed;
        do {
            changed = false;
            for (const auto& [before, after, allowed] : constraints) {
                unsigned left = 0, right = 0;
                for (int a = 0; a < alphabet_size; ++a) {
                    const unsigned mask = (*allowed)[a] & domain[after];
                    if ((domain[before] & (1U << a)) && mask) {
                        left |= 1U << a;
                        right |= mask;
                    }
                }
                if (!left) return false;
                changed |= left != domain[before] || right != domain[after];
                domain[before] = left;
                domain[after] = right;
            }
        } while (changed);
        return true;
    }

    void freeze(const Fragments& state, int selected, const std::function<void(Fragments)>& add) {
        const char letter = char('A' + selected);
        std::set<std::string> runs;
        for (const auto& fragment : state) {
            std::string run;
            for (char ch : fragment + "~") {
                if (ch == '~' || (variable(ch) && ch != letter)) {
                    if (run.find(letter) != std::string::npos) runs.insert(run);
                    run.clear();
                } else {
                    run += ch;
                }
            }
        }
        auto replace = [letter](const std::string& word, const std::string& value) {
            std::string result;
            for (char ch : word) {
                if (ch == letter) result += value;
                else result += ch;
            }
            return result;
        };
        for (const auto& value : shorts) {
            const bool valid = std::all_of(runs.begin(), runs.end(), [&](const auto& run) {
                return output.has(replace(run, value));
            });
            if (!valid) continue;
            Fragments child;
            for (const auto& fragment : state) child.push_back(replace(fragment, value));
            add(std::move(child));
        }
    }

    void descend(const Fragments& state, std::vector<int> live, const std::function<void(Fragments)>& add) {
        std::vector<Edge> edges;
        std::vector<std::vector<std::size_t>> fragment_edges;
        for (const auto& fragment : state) {
            std::vector<std::size_t> refs;
            int before = -1;
            std::string literal;
            for (char ch : fragment + "~") {
                if (variable(ch) || ch == '~') {
                    int after = ch == '~' ? -1 : ch - 'A';
                    refs.push_back(edges.size());
                    edges.push_back({before, std::move(literal), after});
                    literal.clear();
                    before = after;
                } else {
                    literal += ch;
                }
            }
            fragment_edges.push_back(std::move(refs));
        }

        // Start at the rightmost variable name, independently of the degree order
        // in the research search. Check an edge as soon as both trims are known.
        std::reverse(live.begin(), live.end());
        std::array<int, 4> order{};
        for (std::size_t i = 0; i < live.size(); ++i) order[live[i]] = i;
        std::vector<std::vector<std::size_t>> ready(live.size());
        for (std::size_t i = 0; i < edges.size(); ++i) {
            const auto& edge = edges[i];
            int both_known = std::max(edge.before < 0 ? -1 : order[edge.before],
                                      edge.after < 0 ? -1 : order[edge.after]);
            ready.at(both_known).push_back(i);
        }
        std::vector<const Words*> choices(edges.size());
        std::array<const Trim*, 4> selected{};

        std::vector<std::string> built(fragment_edges.size());
        auto emit = [&](auto&& emit, std::size_t fragment, std::size_t offset) -> void {
            if (fragment == fragment_edges.size()) {
                add(built);
                return;
            }
            if (offset == fragment_edges[fragment].size()) {
                emit(emit, fragment + 1, 0);
                return;
            }
            const auto index = fragment_edges[fragment][offset];
            const int after = edges[index].after;
            for (const auto& value : *choices[index]) {
                auto size = built[fragment].size();
                built[fragment] += value;
                if (after >= 0) built[fragment] += char('A' + after);
                emit(emit, fragment, offset + 1);
                built[fragment].resize(size);
            }
        };
        auto assign = [&](auto&& assign, std::size_t position) -> void {
            if (position == live.size()) {
                emit(emit, 0, 0);
                return;
            }
            for (const auto& trim : trims) {
                selected[live[position]] = &trim;
                bool valid = true;
                for (const auto edge_index : ready[position]) {
                    const auto& edge = edges[edge_index];
                    std::string text = edge.before < 0 ? "" : selected[edge.before]->second;
                    text += edge.literal;
                    if (edge.after >= 0) text += selected[edge.after]->first;
                    const Words& parents = edge.before < 0 ? padded(text, true)
                                          : edge.after < 0 ? padded(text, false)
                                                           : decode(text);
                    if (parents.empty()) {
                        valid = false;
                        break;
                    }
                    choices[edge_index] = &parents;
                }
                if (valid) assign(assign, position + 1);
            }
        };
        assign(assign, 0);
    }

private:
    const Morphism morphism;
    Language& parent;
    Language output;
    Words prefixes, suffixes, shorts;
    std::vector<Trim> trims;
    std::map<std::size_t, std::unordered_map<std::string, Words>> decodings;
    std::unordered_map<std::string, Words> left_cache, right_cache;
    std::unordered_map<std::string, std::array<unsigned, 5>> seam_masks;
    const Words empty_literal{""}, impossible{};

    const Words& decode(const std::string& text) {
        if (text.empty()) return empty_literal;
        if (!output.has(text)) return impossible;
        auto [entry, inserted] = decodings.try_emplace(text.size());
        if (inserted) {
            const auto minmax = std::minmax_element(morphism.begin(), morphism.end(),
                [](const auto& a, const auto& b) { return a.size() < b.size(); });
            const auto shortest = minmax.first->size();
            const auto longest = minmax.second->size();
            for (std::size_t size = (text.size() + longest - 1) / longest;
                 size <= text.size() / shortest; ++size) {
                for (const auto& parent_word : parent.factors(size)) {
                    auto output_word = image(parent_word, morphism);
                    if (output_word.size() == text.size()) {
                        entry->second[std::move(output_word)].push_back(parent_word);
                    }
                }
            }
        }
        const auto found = entry->second.find(text);
        return found == entry->second.end() ? impossible : found->second;
    }

    const Words& padded(const std::string& text, bool left) {
        if (text.empty()) return empty_literal;
        auto& cache = left ? left_cache : right_cache;
        auto [entry, inserted] = cache.try_emplace(text);
        if (inserted) {
            std::set<std::string> results;
            for (const auto& pad : left ? prefixes : suffixes) {
                const auto& options = decode(left ? pad + text : text + pad);
                results.insert(options.begin(), options.end());
            }
            entry->second.assign(results.begin(), results.end());
        }
        return entry->second;
    }
};

using State = std::pair<int, Fragments>;

struct StateHash {
    std::size_t operator()(const State& state) const {
        std::size_t hash = state.first;
        for (const auto& fragment : state.second) {
            hash ^= std::hash<std::string>{}(fragment) + 0x9e3779b9 + (hash << 6) + (hash >> 2);
        }
        return hash;
    }
};

int search(std::size_t limit, const char* export_path, bool check_context, bool positive_control) {
    Language parent(Morphism{"0", "1", "2", "3", "4"});
    Layer binary(coding, parent, 10, 10);
    Layer alphabet(source, parent, 3, 4);
    std::unordered_set<State, StateHash> seen;
    std::deque<const State*> work;
    auto add = [&](int layer, Fragments state) {
        state.erase(std::remove_if(state.begin(), state.end(), [](const auto& fragment) {
            return std::none_of(fragment.begin(), fragment.end(), variable);
        }), state.end());
        std::sort(state.begin(), state.end());
        state.erase(std::unique(state.begin(), state.end()), state.end());
        if (state.empty()) throw std::runtime_error("reachable satisfied terminal");
        if (check_context) {
            Layer& target = layer == 0 ? binary : alphabet;
            if (!target.compatible(state, layer == 0 ? 2 : 5)) return;
        }
        auto [entry, inserted] = seen.emplace(layer, std::move(state));
        if (inserted) work.push_back(&*entry);
    };
    add(0, positive_control ? Words{"AAA", "AAA"} : initial);

    std::size_t processed = 0;
    while (!work.empty() && processed < limit) {
        const int level = work.front()->first;
        const auto& fragments = work.front()->second;
        work.pop_front();
        std::set<int> used;
        for (const auto& fragment : fragments) {
            for (char ch : fragment) if (variable(ch)) used.insert(ch - 'A');
        }
        Layer& layer = level == 0 ? binary : alphabet;
        for (int selected : used) {
            layer.freeze(fragments, selected, [&](Fragments next) { add(level, std::move(next)); });
        }
        layer.descend(fragments, {used.begin(), used.end()},
                      [&](Fragments next) { add(1, std::move(next)); });
        ++processed;
        if (processed % 10000 == 0) {
            std::cerr << "processed " << processed << ", discovered " << seen.size() << '\n';
        }
    }
    if (!work.empty()) {
        std::cout << "INCOMPLETE processed " << processed << ", discovered " << seen.size() << '\n';
        return 1;
    }
    std::cout << "CLOSED " << seen.size() << " states\n";
    if (export_path) {
        std::vector<const State*> ordered;
        for (const auto& state : seen) ordered.push_back(&state);
        std::sort(ordered.begin(), ordered.end(), [](auto left, auto right) { return *left < *right; });
        std::ofstream output(export_path);
        if (!output) throw std::runtime_error("cannot open state export");
        for (const auto* state : ordered) {
            const auto& [level, fragments] = *state;
            output << level;
            for (const auto& fragment : fragments) output << ' ' << fragment;
            output << '\n';
        }
        if (!output) throw std::runtime_error("could not write state export");
    }
    return 0;
}
}  // namespace

int main(int argc, char** argv) {
    bool check_context = false;
    bool positive_control = false;
    while (argc > 1) {
        std::string option(argv[argc - 1]);
        if (option == "--context") check_context = true;
        else if (option == "--positive-control") positive_control = true;
        else break;
        --argc;
    }
    if (argc > 3) {
        std::cerr << "usage: verify [state-limit [state-export]] [--context] [--positive-control]\n";
        return 2;
    }
    try {
        auto limit = argc >= 2 ? std::stoull(argv[1]) : std::numeric_limits<std::size_t>::max();
        return search(limit, argc == 3 ? argv[2] : nullptr, check_context, positive_control);
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
