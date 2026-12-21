// Check the exact two-layer image in each fibre over the middle bits.
// One array index is a central position or an exterior position, not a wire
// number. The two matchings have edges (i,p[i]) and (i,q[i]), with -1 idle.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
void require(bool v) {
    if (!v) throw runtime_error("inconsistent two-layer image");
}
int first(int mask) { return __builtin_ctz(unsigned(mask)); }
int count(int mask) { return __builtin_popcount(unsigned(mask)); }
int bit(int i) { return 1 << i; }

struct Shape {
    int m, k;                     // middle width and number of exterior wires
    int sign[9]{}, p[9]{}, q[9]{};
    int prev[9]{};                // prev[i] is h with q[h] = p[i], if present

    void validate() {
        require(1 <= k && k <= m && m <= 9);
        int owner[9];
        fill(owner, owner+m, -1);
        int used = 0;
        for (int i = 0; i < k; ++i) {
            require(sign[i] == 0 || sign[i] == 1);
            require(0 <= p[i] && p[i] < m && owner[p[i]] == -1);
            owner[p[i]] = i;
            require(-1 <= q[i] && q[i] < m);
            if (q[i] >= 0) {
                require(!(used & bit(q[i])));
                used |= bit(q[i]);
            }
        }
        fill(prev, prev+k, -1);
        for (int h = 0; h < k; ++h)
            if (q[h] >= 0 && owner[q[h]] >= 0) prev[owner[q[h]]] = h;
    }

    // Simulate both ordered matchings. At the first matching the three
    // post-comparison pairs 00, 01, 11 suffice. Unmatched bits are arbitrary.
    // Two banks of bits store the centre first, then the actual exterior.
    int simulate(unsigned char* seen) const {
        int nominal = 0;
        for (int i = 0; i < k; ++i) nominal |= sign[i] << (m+i);
        int total = 0;
        for (int c = 0; c < bit(m); ++c) {
            int admissible = 0;
            for (int i = 0; i < k; ++i)
                if (((c >> p[i]) & 1) != sign[i]) admissible |= bit(i);
            for (int v = admissible;; v = (v-1) & admissible) {
                int x = c | (nominal ^ (v << m));
                for (int i = 0; i < k; ++i) if (q[i] >= 0) {
                    int a = m+i, b = q[i];
                    if (sign[i]) swap(a,b);
                    if ((x & bit(a)) && !(x & bit(b))) x ^= bit(a) | bit(b);
                }
                int y = x ^ nominal;     // exterior changes instead of values
                if (!seen[y]) ++total;
                seen[y] = 1;
                if (!v) break;
            }
        }
        return total;
    }

    bool strict() const {
        // An opposite-sign junction which is not part of a two-cycle.
        for (int i = 0; i < k; ++i) {
            int h = prev[i];
            if (h >= 0 && sign[h] != sign[i] && q[i] != p[h]) return true;
        }
        return false;
    }

    struct Counts {
        int words = 0, fixed = 0, single = 0;
    };
    Counts check() {
        validate();
        static unsigned char seen[1 << 18]{};
        int all = simulate(seen);
        Counts a;
        for (int c = 0; c < bit(m); ++c) {
            int groups[9]{}, unchanged = 0;
            for (int i = 0; i < k; ++i) {
                if (q[i] >= 0 && ((c >> q[i]) & 1) == sign[i]) continue;
                if (((c >> p[i]) & 1) != sign[i]) ++unchanged;
                int j = i;
                // Follow the unique predecessor. A cycle has no source.
                for (int t = 0; t < k; ++t) {
                    if (((c >> p[j]) & 1) != sign[j]) {
                        groups[j] |= bit(i);
                        break;
                    }
                    if (prev[j] < 0 || sign[prev[j]] == sign[j]) break;
                    j = prev[j];
                }
            }
            a.fixed += bit(unchanged);
            // Take none or one from each group. Clear each word exactly once.
            int choices[512]{}, width = 1;
            for (int h = 0; h < k; ++h) {
                int old = width;
                a.single += count(groups[h]);
                for (int g = groups[h]; g; g &= g-1)
                    for (int i = 0; i < old; ++i) {
                        require(width < 512);
                        choices[width++] = choices[i] | (g & -g);
                    }
            }
            for (int i = 0; i < width; ++i) {
                int y = c | (choices[i] << m);
                require(seen[y] == 1);
                seen[y] = 0;
            }
            a.words += width;
        }
        require(a.words == all && a.fixed <= a.words);
        require(strict() == (a.words != a.fixed));
        return a;
    }
};

void small() {
    int cases = 0, words = 0;
    // Normalize p by a permutation of the centre and sort exterior inputs
    // by sign. Try every partial injection q, including all repetitions.
    for (int m = 2; m <= 5; ++m)
        for (int k = m-1; k <= m; ++k)
            for (int left = 0; left <= k; ++left) {
                Shape z{m,k};
                for (int i = 0; i < k; ++i) {
                    z.sign[i] = int(i >= left);
                    z.p[i] = i;
                }
                auto run = [&](auto&& self, int i, int free) -> void {
                    if (i == k) {
                        words += z.check().words;
                        ++cases;
                        return;
                    }
                    z.q[i] = -1;
                    self(self, i+1, free);
                    for (int t = free; t; t &= t-1) {
                        z.q[i] = first(t);
                        self(self, i+1, free ^ bit(z.q[i]));
                    }
                };
                run(run, 0, bit(m)-1);
            }
    require(cases == 13320 && words == 1972113);
    cout << "Fibre controls " << cases << " images and " << words << " words\n";
}

Shape decode(const vector<string>& pieces, int colours) {
    Shape z{9,9};
    int start = 0;
    for (const auto& s : pieces) {
        require(s.size() >= 2 && (s[0] == 'S' || s[0] == 'C'));
        int rev = colours & 1;
        colours >>= 1;
        int len = int(s.size())-1;
        require(start+len <= 9);
        for (int i = 0; i < len; ++i) {
            int b = s[i+1]-'0';
            require(0 <= b && b <= 1);
            // Walk the first pairs of a path (S) or cycle (C). The exterior
            // is either the first or the second port in every traversed pair.
            int t = start+i;
            z.sign[t] = b ^ rev;
            z.p[t] = t;
            int j = rev ? i+1 : i-1;
            if (s[0] == 'C') j = (j+len)%len;
            z.q[t] = (0 <= j && j < len) ? start+j : -1;
        }
        start += len;
    }
    require(start == 9);
    return z;
}

void listed(const string& name) {
    ifstream in(name);
    string line;
    set<string> keys;
    int strict = 0, colours = 0, longer = 0, smallest = 10000, largest = -1;
    int actual = 0, fixed = 0, total = 0, subtotal = 0;
    while (getline(in,line)) {
        require(keys.insert(line).second);
        istringstream fields(line);
        vector<string> pieces;
        string s;
        while (fields >> s) pieces.push_back(s);
        require(!pieces.empty() && pieces.size() <= 9);
        int base = -1;
        for (int t = 0; t < bit(int(pieces.size())); ++t) {
            auto z = decode(pieces,t);
            auto a = z.check();
            if (!t) {
                base = a.words;
                actual += a.words;
                fixed += a.fixed;
                strict += z.strict();
            }
            require(base == a.words);
            ++colours;
            longer += z.strict();
            total += a.words;
            subtotal += a.fixed;
            smallest = min(smallest, a.single);
            largest = max(largest, a.single);
        }
    }
    require(in.eof() && keys.size() == 411 && strict == 381);
    require(colours == 2410 && longer == 2004);
    require(total == 14898576 && subtotal == 11529606);
    require(smallest == 1152 && largest == 2288);
    cout << "Listed openings " << keys.size() << " strict " << strict
         << " full and fixed " << actual << ' ' << fixed << '\n';
    cout << "All colourings " << colours << " strict " << longer
         << " full and fixed " << total << ' ' << subtotal
         << " single changes " << smallest << " to " << largest << '\n';
}
} // namespace

int main(int argc,char** argv) {
    require(argc == 2);
    small();
    listed(argv[1]);
}
