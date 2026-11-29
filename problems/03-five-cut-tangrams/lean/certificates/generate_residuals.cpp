// Generate the factors surviving letter parity and the greedy cursor filter.
// This program produces untrusted certificate data; Lean checks rejection.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

int main(int argc, char** argv) {
    try {
        if (argc != 2) throw std::runtime_error("usage: generate_residuals SOURCE17.txt");
        std::ifstream input(argv[1]);
        if (!input) throw std::runtime_error("cannot open codebook");
        std::vector<std::string> words;
        for (std::string word; input >> word;) {
            if (word.size() != 256 || word.find_first_not_of("01234") != std::string::npos)
                throw std::runtime_error("expected 256-symbol words over 01234");
            words.push_back(word);
        }
        if (words.size() != 17) throw std::runtime_error("expected exactly 17 codewords");
        constexpr int block = 256, cutoff = 180;
        std::map<int, long> residualCounts;
        long evenCount = 0, residualCount = 0;
        for (int a = 0; a < 17; ++a) for (int b = 0; b < 17; ++b) {
            if (a == b) continue;
            const auto word = words[a] + words[b];
            std::vector<std::vector<int>> lcp(513, std::vector<int>(513));
            for (int i = 511; i >= 0; --i)
                for (int j = i + 1; j < 512; ++j)
                    if (word[i] == word[j]) lcp[i][j] = 1 + lcp[i + 1][j + 1];
            std::array<int, 513> parity{};
            for (int i = 0; i < 512; ++i)
                parity[i + 1] = parity[i] ^ (1 << (word[i] - '0'));
            for (int start = 0; start < block; ++start) {
                for (int end = start + 2; end <= start + cutoff; end += 2) {
                    // Internal factors are identical across outgoing joins.
                    if (end <= block && b != (a + 1) % 17) continue;
                    if (parity[start] != parity[end]) continue;
                    ++evenCount;
                    int pieces = 0;
                    for (int cursor = start; cursor < end;) {
                        int bound = 1;
                        for (int mate = start; mate < end; ++mate) {
                            if (cursor == mate) continue;
                            const int low = std::min(cursor, mate), high = std::max(cursor, mate);
                            bound = std::max(bound, std::min({lcp[low][high], end - high, high - low}));
                        }
                        ++pieces;
                        cursor += bound;
                        if (pieces > 10) break;
                    }
                    if (pieces > 10) continue;
                    ++residualCount;
                    ++residualCounts[end - start];
                    std::cout << a << ' ' << b << ' ' << start << ' ' << end - start
                              << ' ' << word.substr(start, end - start) << '\n';
                }
            }
        }
        std::cerr << "Parity survivors: " << evenCount << "\nResidual occurrences: "
                  << residualCount << '\n';
        for (const auto& [length, count] : residualCounts)
            std::cerr << "length " << length << ": " << count << '\n';
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
