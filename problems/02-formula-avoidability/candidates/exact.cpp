#include <algorithm>
#include <array>
#include <cstdint>
#include <exception>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

struct Witness {
    int first = -1;
    int second = -1;
    std::array<std::string, 4> images;
};

Witness find_formula(const std::string& word, const int max_image) {
    const int n = static_cast<int>(word.size());
    const int stride = n + 1;
    std::vector<int> lcp(static_cast<std::size_t>(stride) * stride);
    const auto common = [&lcp, stride](const int left, const int right) -> int& {
        return lcp[static_cast<std::size_t>(left) * stride + right];
    };
    for (int left = n - 1; left >= 0; --left) {
        for (int right = n - 1; right >= 0; --right) {
            common(left, right) = word[left] == word[right] ? 1 + common(left + 1, right + 1) : 0;
        }
    }
    // The middle fragment X = CDADC starts at start and its second C at repeat.
    // Enumerate only placements where the two copies of C and of D agree.
    for (int start = 2; start + 5 <= n; ++start) {
        for (int repeat = start + 4; repeat < n; ++repeat) {
            const int distance = repeat - start;
            const int max_c = std::min({max_image, distance - 3, common(start, repeat)});
            for (int c = 1; c <= max_c; ++c) {
                const int max_d = std::min(max_image, (distance - c - 1) / 2);
                const int x_size = distance + c;
                for (int d = 1; d <= max_d; ++d) {
                    const int a = distance - c - 2 * d;
                    if (a > max_image || a + 1 > start || a + 1 + x_size > n
                        || common(start + c, repeat - d) < d) {
                        continue;
                    }
                    const int inner = start + c + d;
                    for (int b = 1; b <= max_image && a + b <= start && a + b + x_size <= n; ++b) {
                        const int first = start - b - a;
                        if (common(first, inner) < a) {
                            continue;
                        }
                        for (int second = 0; second + x_size + b + a <= n; ++second) {
                            const int right = second + x_size;
                            if (common(start, second) >= x_size
                                && common(start - b, right) >= b && common(inner, right + b) >= a) {
                                return {first, second,
                                        {word.substr(inner, a), word.substr(start - b, b),
                                         word.substr(start, c), word.substr(start + c, d)}};
                            }
                        }
                    }
                }
            }
        }
    }
    return {};
}

int main(const int argc, char** argv) {
    if (argc < 2 || argc > 3) {
        std::cerr << "Usage: exact WORD [MAX_IMAGE]\n";
        return 1;
    }
    const int max_image = argc == 3 ? std::stoi(argv[2]) : std::numeric_limits<int>::max();
    const auto witness = find_formula(argv[1], max_image);
    std::cout << witness.first << ' ' << witness.second;
    if (witness.first >= 0) {
        for (const auto& img : witness.images) {
            std::cout << ' ' << img;
        }
    }
    std::cout << '\n';
}
