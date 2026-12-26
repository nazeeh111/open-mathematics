#include "frames.h"
#include <iostream>
using namespace std;
using namespace enumerate;
int freq[10][10], ct = 0, fail = 0;
bool check(array<int, 15> x) {
    ct++;
    unsigned masks[31] = {};
    for (int i = 0; i < 14; i++)
        for (int h : incident[x[i]])
            masks[h] |= 1u << i;
    for (unsigned E = 255; E < (1u << 14);) {
        unsigned step = E & -E, next = E + step;
        unsigned J = E ^ 16383;
        auto ok = [&](unsigned g) {
            for (auto s : masks)
                if (__builtin_popcount(s & g) > 4 || __builtin_popcount(s & ~g) > 4)
                    return false;
            return true;
        };
        if (ok(E)) {
            int d = 0, bad = 0;
            for (unsigned a = J; a; a &= a - 1) {
                unsigned p = a & -a;
                int best = 3;
                for (unsigned b = E; b; b &= b - 1)
                    if (ok(E ^ p ^ (b & -b))) {
                        best = 1;
                        break;
                    }
                if (best == 3) {
                    for (unsigned b = E; b && best == 3; b &= b - 1)
                        for (unsigned c = b & (b - 1); c && best == 3; c &= c - 1)
                            for (unsigned e = J ^ p; e; e &= e - 1)
                                if (ok(E ^ p ^ (b & -b) ^ (c & -c) ^ (e & -e))) {
                                    best = 2;
                                    break;
                                }
                }
                if (best == 3)
                    bad++;
                else
                    d = max(d, best);
            }
            if (bad <= 2) {
                freq[d][bad]++;
                return true;
            }
        }
        E = next + (((next ^ E) / step) >> 2);
    }
    if (++fail <= 10) {
        for (int i = 0; i < 14; i++)
            cerr << char(65 + x[i]);
        cerr << endl;
    }
    return false;
}
int main() {
    run(7, 14, 14, 6, 12);
    for (auto x : shapes[14])
        check(x);
    require(ct == 105387 && !fail);
    cout << ct << " " << fail << endl;
    for (int i = 0; i <= 2; i++)
        for (int j = 0; j <= 2; j++)
            if (freq[i][j])
                cout << i << " " << j << " " << freq[i][j] << endl;
}
