#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <functional>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Morphism = std::vector<std::string>;

std::string image(const std::string& word, const Morphism& morphism) {
    std::string result;
    for (const char letter : word) {
        result += morphism.at(letter - '0');
    }
    return result;
}

std::string fixed_prefix(const Morphism& morphism, const std::size_t length) {
    std::string word = "0";
    while (word.size() < length) {
        std::string next = image(word, morphism);
        if (next.size() <= word.size()) {
            throw std::invalid_argument("The morphism must grow from 0");
        }
        word = std::move(next);
    }
    return word.substr(0, length);
}

struct Occurrence {
    std::array<std::string, 4> substitution;
    int first = -1;
    int second = -1;
};

Occurrence find_occurrence(const std::string& word, const int bound) {
    // Pack each image as a leading 1 followed by its binary symbols.
    // Four images fit in one key when each image has at most 15 symbols.
    if (bound < 1 || bound > 15) {
        throw std::invalid_argument("The image bound must be in 1..15");
    }
    const int n = static_cast<int>(word.size());
    const int field = bound + 1;
    std::vector<std::uint32_t> suffix(n + 1, 0);
    for (int start = n - 1; start >= 0; --start) {
        suffix[start] = (suffix[start + 1] << 1) | (word[start] - '0');
    }
    const auto pack = [&suffix](const int start, const int size) {
        const std::uint32_t marker = 1U << size;
        return (suffix[start] & (marker - 1)) | marker;
    };
    std::unordered_map<std::uint64_t, int> first_positions;
    std::unordered_map<std::uint64_t, int> second_positions;

    for (int start = 0; start <= n - 5; ++start) {
        for (int c = 1; c <= bound && start + 2 * c + 3 <= n; ++c) {
            for (int d = 1; d <= bound && start + 2 * (c + d) + 1 <= n; ++d) {
                const int inner = start + c + d;
                for (int a = 1; a <= bound && inner + a + d + c <= n; ++a) {
                    const int end = inner + a + d + c;
                    if (pack(start, c) != pack(end - c, c) ||
                        pack(start + c, d) != pack(inner + a, d)) {
                        continue;
                    }
                    const auto key = [&, base = static_cast<std::uint64_t>(pack(inner, a))]
                                     (const int b_start, const int b) {
                        return (base << (3 * field))
                            | (static_cast<std::uint64_t>(pack(b_start, b)) << (2 * field))
                            | (static_cast<std::uint64_t>(pack(start, c)) << field)
                            | pack(start + c, d);
                    };
                    for (int b = 1; b <= bound && start - b - a >= 0; ++b) {
                        const int first = start - b - a;
                        if (pack(first, a) != pack(inner, a)) {
                            continue;
                        }
                        const std::uint64_t substitution = key(start - b, b);
                        const auto second = second_positions.find(substitution);
                        if (second != second_positions.end()) {
                            return {{word.substr(inner, a), word.substr(start - b, b),
                                     word.substr(start, c), word.substr(start + c, d)},
                                    first, second->second};
                        }
                        first_positions.emplace(substitution, first);
                    }
                    for (int b = 1; b <= bound && end + b + a <= n; ++b) {
                        if (pack(end + b, a) != pack(inner, a)) {
                            continue;
                        }
                        const std::uint64_t substitution = key(end, b);
                        const auto first = first_positions.find(substitution);
                        if (first != first_positions.end()) {
                            return {{word.substr(inner, a), word.substr(end, b),
                                     word.substr(start, c), word.substr(start + c, d)},
                                    first->second, start};
                        }
                        second_positions.emplace(substitution, start);
                    }
                }
            }
        }
    }
    return {};
}

std::string binary_code(int value, const int width) {
    std::string word(width, '0');
    for (int position = width - 1; position >= 0; --position) {
        word[position] = static_cast<char>('0' + (value & 1));
        value >>= 1;
    }
    return word;
}

std::uint32_t unit_mask(const std::string& word) {
    std::uint32_t mask = 0;
    for (std::size_t i = 0; i + 7 <= word.size(); ++i) {
        const char* f = word.data() + i;
        if (f[0] == f[4] && f[2] == f[6] && f[3] == f[5]) {
            const int bit = (f[0] - '0') * 8 + (f[1] - '0') * 4
                          + (f[2] - '0') * 2 + (f[3] - '0');
            mask |= 1U << bit;
        }
        if (f[0] == f[4] && f[1] == f[3] && f[2] == f[6]) {
            const int bit = (f[2] - '0') * 8 + (f[5] - '0') * 4
                          + (f[0] - '0') * 2 + (f[1] - '0');
            mask |= 1U << (16 + bit);
        }
    }
    return mask;
}

void scan_variable(const Morphism& morphism, const int min_width, const int max_width,
                   const int source_length, const int bound) {
    if (min_width < 1 || min_width > max_width || max_width > 10) {
        throw std::invalid_argument("Require 1 <= min_width <= max_width <= 10");
    }
    std::vector<std::string> codewords;
    for (int width = min_width; width <= max_width; ++width) {
        for (int code = 0; code < 1 << width; ++code) {
            codewords.push_back(binary_code(code, width));
        }
    }
    const auto source = fixed_prefix(morphism, source_length);
    const auto sample = source.substr(0, 30);
    Morphism coding(morphism.size());
    std::uint64_t survivors = 0;
    std::function<void(std::size_t)> visit = [&](const std::size_t letter) {
        if (letter < coding.size()) {
            for (const auto& code : codewords) {
                if (letter == 0 && code.front() == '1') {
                    continue;
                }
                coding[letter] = code;
                visit(letter + 1);
            }
            return;
        }
        const auto sample_image = image(sample, coding);
        const auto mask = unit_mask(sample_image);
        if ((mask & (mask >> 16)) != 0 || find_occurrence(sample_image, 2).first >= 0
            || find_occurrence(sample_image, 3).first >= 0
            || find_occurrence(image(source, coding), bound).first >= 0) {
            return;
        }
        ++survivors;
        for (const auto& code : coding) {
            std::cout << code << ' ';
        }
        std::cout << '\n';
    };
    visit(0);
    std::cerr << "survivors " << survivors << '\n';
}

void scan_pure(const int min_width, const int max_width, const int length, const int bound) {
    if (min_width < 1 || min_width > max_width || max_width > 15) {
        throw std::invalid_argument("Require 1 <= min_width <= max_width <= 15");
    }
    std::uint64_t survivors = 0;
    for (int first_width = std::max(2, min_width); first_width <= max_width; ++first_width) {
        for (int first = 1; first < (1 << first_width) / 2; ++first) {
            const std::string first_code = binary_code(first, first_width);
            for (int second_width = min_width; second_width <= max_width; ++second_width) {
                for (int second = 0; second < 1 << second_width; ++second) {
                    if (second == (1 << second_width) - 1) {
                        continue;
                    }
                    const Morphism morphism = {first_code, binary_code(second, second_width)};
                    const auto sample = fixed_prefix(morphism, 50);
                    const auto mask = unit_mask(sample);
                    if ((mask & (mask >> 16)) != 0 || find_occurrence(sample, 2).first >= 0
                        || find_occurrence(sample, 3).first >= 0
                        || find_occurrence(fixed_prefix(morphism, length), bound).first >= 0) {
                        continue;
                    }
                    ++survivors;
                    std::cout << morphism[0] << ' ' << morphism[1] << '\n';
                }
            }
        }
    }
    std::cerr << "survivors " << survivors << '\n';
}

int main(int argc, char** argv) {
    if (argc == 4 && std::string(argv[1]) == "check") {
        const Occurrence occurrence = find_occurrence(argv[2], std::stoi(argv[3]));
        std::cout << occurrence.first << ' ' << occurrence.second;
        for (const auto& variable : occurrence.substitution) {
            std::cout << ' ' << variable;
        }
        std::cout << '\n';
        return 0;
    }
    if (argc == 6 && std::string(argv[1]) == "pure") {
        scan_pure(std::stoi(argv[2]), std::stoi(argv[3]), std::stoi(argv[4]), std::stoi(argv[5]));
        return 0;
    }
    const bool uniform_scan = argc == 6 && std::string(argv[1]) == "scan";
    const bool variable_scan = argc == 7 && std::string(argv[1]) == "mixed";
    if (!uniform_scan && !variable_scan) {
        std::cerr << "Usage: screen scan SOURCE WIDTH SOURCE_LENGTH IMAGE_BOUND\n";
        std::cerr << "Usage: screen mixed SOURCE MIN_WIDTH MAX_WIDTH SOURCE_LENGTH IMAGE_BOUND\n";
        std::cerr << "Usage: screen pure MIN_WIDTH MAX_WIDTH LENGTH IMAGE_BOUND\n";
        return 1;
    }
    const std::unordered_map<std::string, Morphism> sources = {
        {"z3", {"01", "2", "20"}},
        {"narayana", {"01", "2", "0"}},
        {"tribonacci", {"01", "02", "0"}},
        {"palindrome", {"01", "21", "0"}},
        {"hall2", {"012021", "0121", "02"}},
        {"b5", {"01", "23", "4", "21", "0"}},
        {"uniform", {"0121021201210", "1202102012021", "2010210120102"}},
    };
    const auto morphism = sources.at(argv[2]);
    if (variable_scan) {
        scan_variable(morphism, std::stoi(argv[3]), std::stoi(argv[4]),
                      std::stoi(argv[5]), std::stoi(argv[6]));
        return 0;
    }
    if (morphism.size() != 3) {
        throw std::invalid_argument("Uniform scan expects a ternary source");
    }
    const int width = std::stoi(argv[3]);
    if (width < 1 || width > 10) {
        throw std::invalid_argument("The code width must be in 1..10");
    }
    const std::string source = fixed_prefix(morphism, std::stoi(argv[4]));
    const int bound = std::stoi(argv[5]);
    const auto sample = source.substr(0, 40);
    std::vector<std::array<int, 2>> pairs;
    for (std::size_t i = 0; i + 1 < sample.size(); ++i) {
        const std::array<int, 2> pair = {sample[i] - '0', sample[i + 1] - '0'};
        if (std::find(pairs.begin(), pairs.end(), pair) == pairs.end()) {
            pairs.push_back(pair);
        }
    }
    const int codes = 1 << width;
    std::vector<std::string> codewords;
    for (int value = 0; value < codes; ++value) {
        codewords.push_back(binary_code(value, width));
    }
    std::vector<std::uint32_t> pair_masks(codes * codes);
    if (width >= 7) {
        for (int x = 0; x < codes; ++x) {
            for (int y = 0; y < codes; ++y) {
                pair_masks[x * codes + y] = unit_mask(codewords[x] + codewords[y]);
            }
        }
    }
    std::uint64_t survivors = 0;
    for (int x = 0; x < codes / 2; ++x) {
        for (int y = 0; y < codes; ++y) {
            for (int z = 0; z < codes; ++z) {
                if (width >= 7) {
                    const std::array<int, 3> labels = {x, y, z};
                    std::uint32_t mask = 0;
                    for (const auto& pair : pairs) {
                        mask |= pair_masks[labels[pair[0]] * codes + labels[pair[1]]];
                    }
                    if ((mask & (mask >> 16)) != 0) {
                        continue;
                    }
                }
                const Morphism coding = {codewords[x], codewords[y], codewords[z]};
                const auto sample_image = image(sample, coding);
                if (width < 7 && find_occurrence(sample_image, 1).first >= 0) {
                    continue;
                }
                if (find_occurrence(sample_image, 2).first >= 0
                    || find_occurrence(sample_image, 3).first >= 0
                    || find_occurrence(image(source, coding), bound).first >= 0) {
                    continue;
                }
                ++survivors;
                std::cout << coding[0] << ' ' << coding[1] << ' ' << coding[2] << '\n';
            }
        }
    }
    std::cerr << "survivors " << survivors << '\n';
}
