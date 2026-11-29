#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using namespace std;

constexpr int width = 19;
constexpr int cutoff = 180;

struct Window {
    string text;
    int offset;
    int first;
    int second;
};

void verify_windows(const vector<string>& words) {
    int block_size = words.front().size();
    vector<Window> windows;
    for (int a = 0; a < static_cast<int>(words.size()); ++a) {
        for (int b = 0; b < static_cast<int>(words.size()); ++b) {
            if (a == b) continue;
            string joined = words[a] + words[b];
            for (int offset = 0; offset < block_size; ++offset) {
                windows.push_back({joined.substr(offset, width), offset, a, b});
            }
        }
    }
    sort(windows.begin(), windows.end(), [](const Window& a, const Window& b) {
        return a.text < b.text;
    });

    // Each phase must consistently decode either its first or its second block.
    vector<int> usable(block_size, 3);
    for (int offset = 0; offset + width <= block_size; ++offset) usable[offset] = 1;
    for (size_t i = 0; i < windows.size();) {
        const auto& first = windows[i++];
        while (i < windows.size() && windows[i].text == first.text) {
            const auto& other = windows[i++];
            if (other.offset != first.offset) {
                throw runtime_error("A window occurs at two different phases");
            }
            if (other.first != first.first) usable[first.offset] &= 2;
            if (other.second != first.second) usable[first.offset] &= 1;
        }
    }
    for (int offset = 0; offset < block_size; ++offset) {
        int expected_block = offset < 250 ? 1 : 2;
        if (!(usable[offset] & expected_block)) {
            throw runtime_error("Wrong decoded block at phase " + to_string(offset));
        }
    }
    cout << windows.size() << " width-" << width
         << " windows passed synchronization and decoding\n";
}

struct Piece {
    int position;
    int length;
};

class Scanner {
public:
    explicit Scanner(const string& word)
        : word(word), lcp(word.size() + 1, vector<int>(word.size() + 1)),
          repeated(lcp), parity(word.size() + 1) {
        for (int p = static_cast<int>(word.size()) - 1; p >= 0; --p) {
            for (int q = p + 1; q < static_cast<int>(word.size()); ++q) {
                if (word[p] == word[q]) lcp[p][q] = 1 + lcp[p + 1][q + 1];
            }
        }
        for (int start = static_cast<int>(word.size()) - 1; start >= 0; --start) {
            int ending_limit = min(static_cast<int>(word.size()), start + cutoff);
            for (int end = start + 2; end <= ending_limit; ++end) {
                int at_end = 0;
                for (int middle = start + 1; middle < end; ++middle) {
                    int length = end - middle;
                    if (length > middle - start) continue;
                    if (lcp[start][middle] >= length) at_end = max(at_end, length);
                }
                repeated[start][end] = max({at_end, repeated[start + 1][end],
                                            repeated[start][end - 1]});
            }
        }
        for (size_t p = 0; p < word.size(); ++p) {
            parity[p + 1] = parity[p] ^ (1 << (word[p] - '0'));
        }
    }

    bool search(int pos, int end, int unopened, int cap) {
        int remaining = end - pos - pending_length;
        if (remaining < 0 || remaining > 2 * unopened * cap) return false;
        if (pos == end) return pending_length == 0;

        for (int i = 0; i < static_cast<int>(pending.size()); ++i) {
            Piece piece = pending[i];
            if (piece.length > end - pos || lcp[piece.position][pos] < piece.length) continue;
            pending.erase(pending.begin() + i);
            pending_length -= piece.length;
            if (search(pos + piece.length, end, unopened, cap)) return true;
            pending_length += piece.length;
            pending.insert(pending.begin() + i, piece);
        }
        if (unopened == 0) return false;

        int shortest = max(1, remaining / 2 - (unopened - 1) * cap);
        int longest = min(remaining / 2, cap);
        int match_length = 0;
        for (int q = pos + shortest; q + shortest <= end; ++q) {
            match_length = max(match_length, min({lcp[pos][q], q - pos, end - q}));
            if (match_length >= longest) break;
        }
        for (int length = shortest; length <= min(longest, match_length); ++length) {
            pending.push_back({pos, length});
            pending_length += length;
            if (search(pos + length, end, unopened - 1, cap)) return true;
            pending_length -= length;
            pending.pop_back();
        }
        return false;
    }

    void verify() {
        for (int start = 0; start < static_cast<int>(word.size()); ++start) {
            for (int end = start + 2; end <= static_cast<int>(word.size())
                                      && end - start <= cutoff; end += 2) {
                if (parity[start] != parity[end]) continue;
                ++factors;
                if (search(start, end, 5, repeated[start][end])) {
                    throw runtime_error("Paired factor at " + to_string(start)
                                        + " with length " + to_string(end - start)
                                        + " gives " + word.substr(start, end - start));
                }
            }
        }
    }

    size_t factors = 0;

private:
    const string& word;
    vector<vector<int>> lcp;
    vector<vector<int>> repeated;
    vector<int> parity;
    vector<Piece> pending;
    int pending_length = 0;
};

int main(int argc, char** argv) {
    if (argc != 2 && argc != 3) return 2;
    try {
        if (argc == 3 && string(argv[1]) == "--word") {
            string word = argv[2];
            if (word.empty() || word.size() > cutoff
                             || word.find_first_not_of("01234") != string::npos) {
                throw runtime_error("Expected a word over 01234 of length 1 through 180");
            }
            Scanner scanner(word);
            scanner.verify();
            cout << "Standalone word passed at " << scanner.factors
                 << " parity-even factors\n";
            return 0;
        }
        if (argc == 3 && string(argv[2]) != "--windows-only") return 2;
        ifstream input(argv[1]);
        vector<string> words;
        string word;
        while (input >> word) {
            if (word.size() != 256 || word.find_first_not_of("01234") != string::npos) {
                throw runtime_error("Malformed codeword");
            }
            words.push_back(word);
        }
        if ((words.size() != 11 && words.size() != 17)
            || set<string>(words.begin(), words.end()).size() != words.size()) {
            throw runtime_error("Expected eleven or seventeen distinct codewords");
        }
        if (argc == 3) {
            verify_windows(words);
            return 0;
        }
        // Test the local condition first, so a mutated codeword exercises the pairing search.
        size_t pairs = 0;
        size_t factors = 0;
        for (size_t a = 0; a < words.size(); ++a) {
            for (size_t b = 0; b < words.size(); ++b) {
                if (a == b) continue;
                string joined = words[a] + words[b];
                Scanner scanner(joined);
                scanner.verify();
                factors += scanner.factors;
                ++pairs;
            }
        }
        cout << pairs << " ordered block pairs passed at " << factors
             << " parity-even factors through length " << cutoff << '\n';
        verify_windows(words);
    } catch (const exception& error) {
        cerr << error.what() << '\n';
        return 1;
    }
}
