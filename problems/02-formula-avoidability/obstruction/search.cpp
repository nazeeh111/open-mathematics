#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <string>
#include <string_view>
#include <vector>

namespace {
constexpr std::array fragments{std::string_view("ABCDADC"), std::string_view("CDADCBA")};

struct Layout {
    std::array<std::uint8_t, 4> lengths;
    std::array<std::array<std::uint8_t, 7>, 2> offset;
};

std::vector<std::vector<Layout>> make_layouts(int limit) {
    std::vector<std::vector<Layout>> by_length(limit + 1);
    for (int length = 7; length <= limit; ++length) {
        for (int a = 1; 2 * a + 5 <= length; ++a) {
            for (int c = 1; 2 * (a + c) + 3 <= length; ++c) {
                for (int d = 1; 2 * (a + c + d) + 1 <= length; ++d) {
                    Layout layout{{std::uint8_t(a), std::uint8_t(length - 2 * (a + c + d)),
                                   std::uint8_t(c), std::uint8_t(d)}, {}};
                    for (int side = 0; side < 2; ++side) {
                        int offset = 0;
                        for (int i = 0; i < 7; ++i) {
                            layout.offset[side][i] = offset;
                            offset += layout.lengths[fragments[side][i] - 'A'];
                        }
                    }
                    by_length[length].push_back(layout);
                }
            }
        }
    }
    return by_length;
}

class Search {
public:
    Search(int width, int depth, bool first_witness, bool no_triples)
        : counts(depth + 1), layouts(make_layouts(width)), first_witness(first_witness), no_triples(no_triples) {}

    bool visit() {
        int depth = word.size();
        ++counts[depth];
        if (depth > int(deepest.size())) deepest = word;
        if (depth + 1 == int(counts.size())) return first_witness;
        // Bit complementation preserves occurrence, so fix the first bit to 0.
        for (int bit = 0; bit <= (depth > 0); ++bit) {
            word.push_back(char('0' + bit));
            const bool triple = no_triples && depth >= 2
                && word[depth] == word[depth-1] && word[depth] == word[depth-2];
            if (!triple && !has_occurrence() && visit()) return true;
            word.pop_back();
        }
        return false;
    }

    std::vector<std::uint64_t> counts;
    std::string deepest;

private:
    const std::vector<std::vector<Layout>> layouts;
    const bool first_witness;
    const bool no_triples;
    std::string word;

    bool has_occurrence() const {
        int depth = word.size();
        const char* begin = word.data();
        for (int length = 7; length <= std::min(depth, int(layouts.size()) - 1); ++length) {
            const char* suffix = begin + depth - length;
            for (const auto& layout : layouts[length]) {
                for (int side = 0; side < 2; ++side) {
                    std::array<const char*, 4> values{};
                    bool matches = true;
                    for (int i = 0; i < 7; ++i) {
                        int v = fragments[side][i] - 'A';
                        const char* value = suffix + layout.offset[side][i];
                        if (values[v] && std::memcmp(values[v], value, layout.lengths[v]) != 0) {
                            matches = false;
                            break;
                        }
                        values[v] = value;
                    }
                    if (!matches) continue;
                    for (const char* start = begin; start <= suffix; ++start) {
                        bool counterpart_matches = true;
                        for (int i = 0; i < 7; ++i) {
                            int v = fragments[1 - side][i] - 'A';
                            const char* value = start + layout.offset[1 - side][i];
                            if (std::memcmp(values[v], value, layout.lengths[v]) != 0) {
                                counterpart_matches = false;
                                break;
                            }
                        }
                        if (counterpart_matches) return true;
                    }
                }
            }
        }
        return false;
    }
};

int parse(char* value) {
    std::string_view input(value);
    int number = 0;
    auto result = std::from_chars(input.data(), input.data() + input.size(), number);
    return result.ec == std::errc{} && result.ptr == input.data() + input.size() ? number : -1;
}
}  // namespace

int main(int argc, char** argv) {
    bool first_witness = argc == 4 && std::string_view(argv[3]) == "--witness";
    bool no_triples = argc == 4 && std::string_view(argv[3]) == "--no-triples";
    bool valid_arguments = argc == 3 || first_witness || no_triples;
    int width = valid_arguments ? parse(argv[1]) : -1;
    int depth = valid_arguments ? parse(argv[2]) : -1;
    if (width < 7 || width > 256 || depth < 1 || depth > (first_witness ? 256 : 64)) {
        std::cerr << "usage: search fragment-length-limit (7-256) word-length-limit (1-64, or 1-256 with --witness) [--witness|--no-triples]\n";
        return 2;
    }
    Search search(width, depth, first_witness, no_triples);
    bool found = search.visit();
    if (first_witness) {
        if (found) std::cout << search.deepest << '\n';
        return found ? 0 : 1;
    }
    for (int i = 0; i <= depth; ++i) std::cout << i << ' ' << search.counts[i] << '\n';
    std::cout << "Longest word found: " << search.deepest << '\n';
}
