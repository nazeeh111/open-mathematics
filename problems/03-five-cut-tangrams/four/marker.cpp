#include <algorithm>
#include <array>
#include <iostream>
#include <string>
#include <vector>

using namespace std;

bool check_pairing(const string& s, int pos, int end, vector<string>& pending, int remaining) {
    if (end - pos < static_cast<int>(pending.size())) return false;
    if (pos == end) return pending.empty();
    for (int i = 0; i < static_cast<int>(pending.size()); ++i) {
        string piece = pending[i];
        if (pos + piece.size() > end || s.compare(pos, piece.size(), piece) != 0) continue;
        pending.erase(pending.begin() + i);
        bool found = check_pairing(s, pos + piece.size(), end, pending, remaining);
        pending.insert(pending.begin() + i, piece);
        if (found) return true;
    }
    if (remaining == 0) return false;
    for (int length = 1; length <= (end - pos) / 2; ++length) {
        string piece = s.substr(pos, length);
        size_t repeat = s.find(piece, pos + length);
        if (repeat == string::npos || repeat + length > end) continue;
        pending.push_back(piece);
        bool found = check_pairing(s, pos + length, end, pending, remaining - 1);
        pending.pop_back();
        if (found) return true;
    }
    return false;
}

bool tail_clean(const string& s, int added) {
    for (int end = s.size() - added + 1; end <= static_cast<int>(s.size()); ++end) {
        int parity = 0;
        for (int pos = end - 1; pos >= 0; --pos) {
            parity ^= 1 << (s[pos] - '0');
            if (parity == 0) {
                vector<string> pending;
                if (check_pairing(s, pos, end, pending, 5)) return false;
            }
        }
    }
    return true;
}

bool input_check(const vector<int>& w) {
    int n = w.size();
    for (int p = 1; p < n; ++p) {
        int l = p / 5 + 1;
        if (p + l > n) continue;
        bool same = true;
        for (int i = 1; i <= l; ++i) same &= w[n - i] == w[n - i - p];
        if (same) return false;
    }
    return true;
}

bool safe(const vector<string>& blocks, vector<int>& word, string& s, int depth) {
    if (depth == 0) return true;
    for (int i = 0; i < static_cast<int>(blocks.size()); ++i) {
        word.push_back(i);
        if (input_check(word)) {
            const auto& block = blocks[i];
            s += block;
            bool valid = tail_clean(s, block.size()) && safe(blocks, word, s, depth - 1);
            s.resize(s.size() - block.size());
            if (!valid) {
                word.pop_back();
                return false;
            }
        }
        word.pop_back();
    }
    return true;
}

int best = 0;

bool canonical(const string& block) {
    char next = '0';
    for (size_t i = 1; i < block.size(); ++i) {
        if (block[i] > next) return false;
        if (block[i] == next) ++next;
    }
    return true;
}

bool search(const vector<string>& candidates, vector<string>& blocks, int next, int target, int depth) {
    if (static_cast<int>(blocks.size()) > best) {
        best = blocks.size();
        cerr << "Compatible " << best << ':';
        for (const auto& block : blocks) cerr << ' ' << block;
        cerr << '\n';
    }
    if (static_cast<int>(blocks.size()) == target) return true;
    for (int index = next; index < static_cast<int>(candidates.size()); ++index) {
        if (blocks.empty() && !canonical(candidates[index])) continue;
        blocks.push_back(candidates[index]);
        vector<int> word;
        string output;
        if (safe(blocks, word, output, depth)
            && search(candidates, blocks, index + 1, target, depth)) return true;
        blocks.pop_back();
    }
    return false;
}

void make_candidates(vector<string>& candidates, string& word, size_t length) {
    if (word.size() == length) {
        if (tail_clean(word, length)) candidates.push_back(word);
        return;
    }
    for (char c : string("0123")) {
        word += c;
        make_candidates(candidates, word, length);
        word.pop_back();
    }
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    int length = stoi(argv[1]), depth = stoi(argv[2]);
    vector<string> candidates, blocks;
    string word = "4";
    make_candidates(candidates, word, length);
    cerr << "Candidates " << candidates.size() << '\n';
    cout << (search(candidates, blocks, 0, 6, depth) ? "found" : "absent") << '\n';
}
