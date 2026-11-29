#include <algorithm>
#include <array>
#include <charconv>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <string_view>
#include <unordered_map>

namespace {
using Morphism = std::array<std::string, 5>;
const Morphism source{"01", "23", "4", "21", "0"};
const std::array<Morphism, 2> codings{{
    {"0000", "1011", "0011", "1101", "10"},
    {"0000", "1101", "1100", "01", "1011"},
}};

std::set<std::string> source_pairs() {
    std::set<std::string> pairs;
    for (const auto& image : source) {
        for (std::size_t i = 1; i < image.size(); ++i) pairs.insert(image.substr(i - 1, 2));
    }
    for (;;) {
        auto next = pairs;
        for (const auto& pair : pairs) {
            next.insert({source[pair[0] - '0'].back(), source[pair[1] - '0'].front()});
        }
        if (next == pairs) return pairs;
        pairs = std::move(next);
    }
}

Morphism inflate(const Morphism& blocks) {
    Morphism next;
    for (std::size_t i = 0; i < next.size(); ++i) {
        for (char letter : source[i]) next[i] += blocks[letter - '0'];
    }
    return next;
}

struct Position {
    std::string pair;
    std::size_t start;
};

using Factors = std::unordered_map<std::string_view, Position>;

Factors factors_of_length(const std::map<std::string, std::string>& cover, int length) {
    Factors factors;
    for (const auto& [pair, block] : cover) {
        for (std::size_t i = 0; i + length <= block.size(); ++i) {
            factors.try_emplace(std::string_view(block).substr(i, length), Position{pair, i});
        }
    }
    return factors;
}

bool contains_formula(const Factors& factors, int length) {
    // Enumerate all positive image lengths in ABCDADC; the other fragment
    // is CDADCBA and has the same total length.
    for (int a = 1; 2 * a + 5 <= length; ++a) {
        for (int c = 1; 2 * (a + c) + 3 <= length; ++c) {
            for (int d = 1; 2 * (a + c + d) + 1 <= length; ++d) {
                int b = length - 2 * (a + c + d);
                for (const auto& [word, first] : factors) {
                    auto image_c = word.substr(a + b, c);
                    if (image_c != word.substr(length - c, c)) continue;
                    auto image_d = word.substr(a + b + c, d);
                    if (image_d != word.substr(length - c - d, d)) continue;
                    auto image_a = word.substr(0, a);
                    if (image_a != word.substr(a + b + c + d, a)) continue;
                    auto image_b = word.substr(a, b);
                    std::string other(word.substr(a + b));
                    other += image_b;
                    other += image_a;
                    const auto second = factors.find(other);
                    if (second == factors.end()) continue;
                    std::cout << "minimum occurrence length " << length << '\n'
                              << "A=" << image_a << " B=" << image_b
                              << " C=" << image_c << " D=" << image_d << '\n'
                              << word << " in pair " << first.pair << " at " << first.start << '\n'
                              << other << " in pair " << second->second.pair << " at "
                              << second->second.start << '\n';
                    return true;
                }
            }
        }
    }
    return false;
}

void check(int candidate, int bound) {
    auto blocks = codings[candidate - 1];
    int level = 0;
    auto compare_size = [](const auto& x, const auto& y) { return x.size() < y.size(); };
    while (std::min_element(blocks.begin(), blocks.end(), compare_size)->size() + 1
           < static_cast<std::size_t>(bound)) {
        blocks = inflate(blocks);
        ++level;
    }
    std::map<std::string, std::string> cover;
    for (const auto& pair : source_pairs()) cover.emplace(pair, blocks[pair[0] - '0'] + blocks[pair[1] - '0']);
    std::cout << "candidate " << candidate << ", iterate " << level << ", block lengths";
    for (const auto& block : blocks) std::cout << ' ' << block.size();
    std::cout << "\npairs";
    for (const auto& [pair, block] : cover) std::cout << ' ' << pair;
    std::cout << '\n';
    for (int length = 7; length <= bound; ++length) {
        const auto factors = factors_of_length(cover, length);
        if (contains_formula(factors, length)) return;
        std::cout << length << ' ' << factors.size() << '\n';
    }
    std::cout << "no occurrence of length <= " << bound << '\n';
}

int parse(const char* value) {
    std::string_view input(value);
    int number = 0;
    auto result = std::from_chars(input.data(), input.data() + input.size(), number);
    return result.ec == std::errc{} && result.ptr == input.data() + input.size() ? number : -1;
}
}  // namespace

int main(int argc, char** argv) {
    int candidate = argc == 3 ? parse(argv[1]) : -1;
    int bound = argc == 3 ? parse(argv[2]) : -1;
    if (candidate < 1 || candidate > 2 || bound < 7) {
        std::cerr << "usage: cover candidate (1 or 2) fragment-length-bound (at least 7)\n";
        return 2;
    }
    check(candidate, bound);
}
