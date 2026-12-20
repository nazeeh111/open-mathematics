// Input is the ASCII output of plantri -bc4a, orders through 23.
// Each new witness is checked by tracing its entire cycle in the actual dual.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <vector>
using namespace std;
using Mask = uint32_t;
constexpr int N = 23;
int sizeOf(Mask s) { return __builtin_popcount(s); }
int low(Mask s) { return __builtin_ctz(s); }
Mask bit(int i) { return Mask(1) << i; }

struct Counts {
    long long graphs = 0, spoke = 0, rim = 0, mixed = 0, witnesses = 0;
} counts;

struct Sphere {
    int n;
    Mask all;
    vector<int> link[N];
    Mask edge[N] = {}, color[2] = {}, component[N];
    int owner[N][N] = {};
    vector<Mask> witnesses;

    Sphere(int order, const string &code) : n(order), all(bit(n)-1) {
        istringstream input(code);
        int next = 0;
        for (int i = 0; i < n; ++i) {
            string word;
            getline(input, word, ',');
            for (char ch : word) {
                int j = ch-'a';
                assert(0 <= j && j < n && i != j);
                edge[i] |= bit(j);
                link[i].push_back(j);
            }
            int d = int(link[i].size());
            assert(d >= 4 && !(d%2) && sizeOf(edge[i]) == d);
            for (int j = 0; j < d; ++j) {
                int a = link[i][j], b = link[i][(j+1)%d];
                if (min(a,b) > i) {
                    assert(!owner[i][a] && !owner[a][b] && !owner[b][i]);
                    owner[i][a] = owner[a][b] = owner[b][i] = ++next;
                }
            }
        }
        assert(next == 2*n-4);
        for (int i = 0; i < n; ++i)
            for (int j : link[i])
                assert((edge[j] & bit(i)) && owner[i][j] && owner[j][i]
                       && sizeOf(edge[i] & edge[j]) == 2);
    }

    // Adding a site is safe if it sees at most one site in each
    // component of its own shade. Store each component as a mask.
    bool safe(Mask a) const {
        while (a) {
            int i = low(a);
            a &= a-1;
            if (a & component[i]) return false;
        }
        return true;
    }

    Mask add(int i, int c) {
        Mask merged = bit(i);
        for (Mask a = edge[i] & color[c]; a; a &= a-1)
            merged |= component[low(a)];
        color[c] |= bit(i);
        for (Mask a = merged; a; a &= a-1) component[low(a)] = merged;
        return merged;
    }

    void undo(int i, int c, Mask merged) {
        color[c] ^= bit(i);
        Mask rest = merged ^ bit(i);
        while (rest) {
            Mask seen = bit(low(rest)), queue = seen;
            while (queue) {
                int j = low(queue);
                queue &= queue-1;
                Mask fresh = edge[j] & rest & ~seen;
                queue |= fresh;
                seen |= fresh;
            }
            for (Mask a = seen; a; a &= a-1) component[low(a)] = seen;
            rest ^= seen;
        }
    }

    bool search() {
        Mask left = all & ~(color[0] | color[1]);
        if (!left) return true;
        int best = -1, i = -1;
        for (Mask a = left; a; a &= a-1) {
            int j = low(a);
            int score = sizeOf(edge[j] & ~left)*N + int(link[j].size());
            if (score > best) best = score, i = j;
        }
        for (int c = 0; c < 2; ++c) if (safe(edge[i] & color[c])) {
            Mask joined = add(i,c);
            if (search()) return true;
            undo(i,c,joined);
        }
        return false;
    }

    void verify(Mask red) const {
        int m = 2*n-4;
        int degree[2*N] = {}, neighbors[2*N][2];
        for (int i = 0; i < n; ++i) for (int j : link[i])
            if (bool(red & bit(i)) != bool(red & bit(j))) {
                int a = owner[i][j], b = owner[j][i];
                assert(degree[a] < 2);
                neighbors[a][degree[a]++] = b;
            }
        for (int j = 1; j <= m; ++j) assert(degree[j] == 2);
        int prev = 0, at = 1, length = 0;
        do {
            int next = neighbors[at][neighbors[at][0] == prev];
            prev = at;
            at = next;
            ++length;
        } while (at != 1 && length <= m);
        assert(length == m && at == 1);
    }

    void require(Mask red, Mask blue) {
        assert(!(red & blue));
        for (Mask s : witnesses) {
            // May reverse the shades of a verified cycle.
            if ((s & red) == red && !(s & blue)) return;
            if ((s & blue) == blue && !(s & red)) return;
        }
        color[0] = color[1] = 0;
        for (int c = 0; c < 2; ++c) {
            for (Mask a = c ? blue : red; a; a &= a-1) {
                int i = low(a);
                assert(safe(edge[i] & color[c]));
                add(i,c);
            }
        }
        bool solved = search();
        assert(solved && (red & color[0]) == red && !(blue & color[0]));
        verify(color[0]);
        witnesses.push_back(color[0]);
        ++counts.witnesses;
    }

    void run() {
        ++counts.graphs;
        for (int x = 0; x < n; ++x) {
            const auto &p = link[x];
            int d = int(p.size());
            for (int i = 0; i < d; ++i) {
                Mask a = bit(p[i]), A = a | bit(p[(i+1)%d]);
                for (int j = 0; j < d; ++j) {
                    Mask b = bit(p[j]), B = b | bit(p[(j+1)%d]);
                    if (i < j && !(d == 4 && j-i == 2)) {
                        ++counts.spoke;
                        require(bit(x), A | B);
                    }
                    if (i < j && !((j-i)%2)) {
                        ++counts.rim;
                        require(bit(x) | a | b, 0);
                    }
                    if (!(b & A)) {
                        ++counts.mixed;
                        require(bit(x) | b, A);
                    }
                }
            }
        }
    }
};

int main() {
#ifdef NDEBUG
#error This checker requires assertions
#endif
    ios::sync_with_stdio(false);
    int n;
    string code;
    while (cin >> n >> code) {
        assert(n >= 6 && n <= N);
        Sphere(n,code).run();
    }
    assert(cin.eof() && counts.graphs > 0);
    cout << counts.graphs << " inputs, " << counts.witnesses << " cycle checks\n"
         << counts.rim << " rim, " << counts.mixed << " mixed, "
         << counts.spoke << " spoke\n"
         << counts.rim+counts.mixed+counts.spoke << " prescriptions\n";
}
