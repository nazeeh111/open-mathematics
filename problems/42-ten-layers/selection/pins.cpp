// Replay each obstructing assignment, one binary word at a time.
// In a row of a history an unspecified wire is never used to compute h.
// Check the entire backward trace explicitly, including its idles.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {
using Word = std::array<int,16>;
using History = std::array<Word,4>;

void check(bool pass) {
    if (!pass) throw std::runtime_error("obstruction check failed");
}

Word decode(const std::string& s, int off, int n, bool partial) {
    Word row{};
    for (int i = 0; i < n; ++i) {
        char c = s.at(off+i);
        int j = c - 'A';
        if (partial && c == '-') j = -1;
        else check(0 <= j && j < n);
        row[i] = j;
    }
    for (int i = 0; i < n; ++i)
        check(row[i] < 0 || row[row[i]] == i);
    return row;
}

Word step(Word value, const Word& row, int n) {
    for (int i = 0; i < n; ++i)
        if (i < row[i] && value[i] > value[row[i]])
            std::swap(value[i], value[row[i]]);
    return value;
}

void obstruction(const Word& a, const Word& b, int word,
                 int h, const std::string& code) {
    check(0 <= word && word < (1<<16) && __builtin_popcount(unsigned(word)) == 10);
    check(code.size() == 60 && h >= 0 && h < 15);
    Word x{};
    for (int i = 0; i < 16; ++i) x[i] = word >> i & 1;
    Word high = step(step(x,a,16),b,16);
    x[0] = 0;
    Word low = step(step(x,a,16),b,16);
    check(high[0] == 1 && low[0] == 0);
    Word rem{};
    for (int i = 0; i < 15; ++i) {
        int j = 1 + (i+3)%15;
        check(high[j] == low[j]);
        rem[i] = low[j];
    }
    History hist{};
    int trace = 1<<h;
    for (int t = 3; t >= 0; --t) {
        const auto& row = hist[t] = decode(code,15*t,15,true);
        int before = trace;
        for (int i = 0; i < 15; ++i) if (trace >> i & 1) {
            check(row[i] >= 0);
            before |= 1 << row[i];
        }
        for (int i = 0; i < 15; ++i)
            check(bool(before >> i & 1) == (row[i] >= 0));
        trace = before;
    }
    // Try no entry, then each possible entry separately.
    for (int p = -1; p < 60; ++p) {
        if (p >= 0 && hist[p/15][p%15] != p%15) continue;
        Word y = rem;
        for (int t = 0; t < 4; ++t) {
            if (p >= 0 && p/15 == t) y[p%15] = 1;
            y = step(y,hist[t],15);
        }
        check(y[h] == 0);
    }
}
}

int main() {
    std::string key, code;
    int total = 0, n, word, h;
    while (std::cin >> key) {
        check(key.size() == 32 && bool(std::cin >> n) && n > 0);
        Word a = decode(key,0,16,false), b = decode(key,16,16,false);
        check(a[0] == 1 && a[2] == 3 && b[0] == 2 && b[1] == 3);
        b[0] = 0;
        b[2] = 2;
        for (int k = 0; k < n; ++k) {
            check(bool(std::cin >> word >> h >> code));
            obstruction(a,b,word,h-1,code);
            ++total;
        }
    }
    check(std::cin.eof());
    std::cout << total << std::endl;
}
