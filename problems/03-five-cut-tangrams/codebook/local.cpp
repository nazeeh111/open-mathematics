// Exhaustively test every factor through the requested length in a uniform code.
#include <algorithm>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>

using std::max;
using std::min;
using std::string;
using std::vector;

using Table = vector<vector<int>>;
struct Interval {
    int begin;
    int end;
};

bool has_cover(const vector<Interval>& uncovered, int size, int budget,
               int max_repeat, const Table& common_prefix) {
    if (size == 0) return true;
    if (budget == 0 || uncovered.size() > static_cast<size_t>(2 * budget)
        || size > 2 * budget * max_repeat) return false;

    const Interval first = uncovered.front();
    const int min_length = max(1, size / 2 - (budget - 1) * max_repeat);
    for (const Interval gap : uncovered) {
        for (int q = max(first.begin + min_length, gap.begin); q + min_length <= gap.end; ++q) {
            const int cap = min({first.end - first.begin, q - first.begin,
                                 gap.end - q, common_prefix[first.begin][q]});
            for (int length = min_length; length <= cap; ++length) {
                vector<Interval> rest;
                for (Interval piece : uncovered) {
                    if (piece.begin == first.begin) piece.begin += length;
                    if (piece.begin <= q && q < piece.end) {
                        if (piece.begin < q) rest.push_back({piece.begin, q});
                        piece.begin = q + length;
                    }
                    if (piece.begin < piece.end) rest.push_back(piece);
                }
                if (has_cover(rest, size - 2 * length, budget - 1, max_repeat, common_prefix))
                    return true;
            }
        }
    }
    return false;
}

bool avoids_pairs(const string& word, int cutoff) {
    const int size = static_cast<int>(word.size());
    Table common_prefix(size + 1, vector<int>(size + 1));
    Table longest = common_prefix;
    for (int i = size - 1; i >= 0; --i) {
        for (int j = i + 1; j < size; ++j) {
            if (word[i] != word[j]) continue;
            common_prefix[i][j] = 1 + common_prefix[i + 1][j + 1];
            for (int k = 1; k <= min(common_prefix[i][j], j - i); ++k)
                longest[i][j + k] = max(longest[i][j + k], k);
        }
    }
    vector<int> parity(size + 1);
    for (int i = 0; i < size; ++i) parity[i + 1] = parity[i] ^ (1 << (word[i] - '0'));

    for (int length = 2; length <= min(size, cutoff); ++length) {
        for (int i = 0; i + length <= size; ++i) {
            const int j = i + length;
            // Every contained match either spans this interval or is in a child.
            int& repeat = longest[i][j];
            repeat = max({repeat, longest[i + 1][j], longest[i][j - 1]});
            if (parity[i] == parity[j] && length <= 10 * repeat
                && has_cover({{i, j}}, length, 5, repeat, common_prefix)) {
                std::cerr << "Paired factor at " << i << " of length " << length
                          << ": " << word.substr(i, length) << '\n';
                return false;
            }
        }
    }
    return true;
}

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "Usage: local CODEBOOK MAX_LENGTH\n";
        return 2;
    }
    std::ifstream input(argv[1]);
    vector<string> words;
    for (string word; input >> word;) words.push_back(word);
    const bool valid_size = words.size() == 11 || words.size() == 17 || words.size() == 20;
    if (!valid_size || std::set<string>(words.begin(), words.end()).size() != words.size()
        || std::any_of(words.begin(), words.end(), [](const string& w) {
            return w.size() != 256 || w.find_first_not_of("01234") != string::npos;
        })) {
        std::cerr << "Expected 11, 17 or 20 distinct 256-letter codewords on 01234\n";
        return 2;
    }
    const int cutoff = std::stoi(argv[2]);
    if (cutoff < 1 || cutoff > 512) return 2;
    int checked = 0;
    for (const string& first : words) {
        for (const string& second : words) {
            if (first == second) continue;
            if (!avoids_pairs(first + second, cutoff)) return 1;
            ++checked;
        }
    }
    std::cout << checked << " ordered distinct block pairs passed through length "
              << cutoff << '\n';
}
