#include <array>
#include <algorithm>
#include <bitset>
#include <stdexcept>
#include <iostream>
#include <numeric>
#include <vector>

// Normalized multisets in PG(2,5). Included by plane.cpp.
// Store the normalized point indices, expanded by multiplicity.
namespace enumerate {
using namespace std;
void require(bool x) {
    if (!x)
        throw logic_error("plane enumeration");
}

using V = array<int, 3>;
using R = array<int, 13>;
int inv[] = {0, 1, 3, 2, 4};
int dot(V x, V y) { return inner_product(x.begin(), x.end(), y.begin(), 0) % 5; }
V norm(V x) {
    int h = inv[*find_if(x.begin(), x.end(), [](int a) { return a != 0; })];
    for (int &a : x)
        a = a * h % 5;
    return x;
}
vector<V> P;
int indexof(V x) { return find(P.begin(), P.end(), norm(x)) - P.begin(); }
// Echelon basis for the constraints on the thirteen points left
// after fixing the cochain on a quadrangle.
struct elim {
    R rows[13] = {};
    int rank = 0;
    bool add(R x) {
        for (int i = 0; i < 13; i++)
            if (x[i]) {
                if (rows[i][i]) {
                    int c = 5 - x[i];
                    for (int j = i; j < 13; j++)
                        x[j] = (x[j] + c * rows[i][j]) % 5;
                } else {
                    int c = inv[x[i]];
                    for (int j = i; j < 13; j++)
                        rows[i][j] = x[j] * c % 5;
                    rank++;
                    return true;
                }
            }
        return false;
    }
};
vector<int> incident[31];
vector<R> constraints[31];
int w[31], m[31], ind[31], picked[15];
bool counts[31][31];
long long nodes[16], live[16], leaves[16];
int D = 8, N = 15, B = 12;
bool avail(int p, int a) {
    if (a + w[p] > N - B)
        return false;
    for (int h : incident[p])
        if (m[h] + a > N - D)
            return false;
    return true;
}
void add(int p, int a) {
    w[p] += a;
    for (int h : incident[p])
        m[h] += a;
}

using Mask = unsigned int;
using Map = array<int, 31>;
// Four fixed indices 0,1,6,9 can be omitted from every support.
bitset<(1u << 27)> seen;
unsigned slot(Mask m) {
    require((m & 579) == 579);
    return ((m >> 2) & 15u) | (((m >> 7) & 3u) << 4) | ((m >> 10) << 6);
}
vector<Map> aut;

long long reps[16][16];
vector<array<int, 15>> shapes[16];
int prod[31][31][31], tab[125], normal[31][31];
// Apply the unique projectivity taking each ordered quadrangle
// of this support to the standard frame. Retain the stabilizer.
void canon(int size, Mask root) {
    aut.clear();
    for (int aa = 0; aa < size; ++aa)
        for (int bb = 0; bb < size; ++bb)
            if (aa != bb)
                for (int cc = 0; cc < size; ++cc)
                    if (cc != aa && cc != bb) {
                        int a = picked[aa], b = picked[bb], c = picked[cc];
                        if (!prod[a][b][c])
                            continue;
                        // rows of a transform are forms vanishing at two labels
                        int l = normal[b][c], r = normal[a][c], u = normal[a][b];
                        for (int dd = 0; dd < size; ++dd) {
                            int d = picked[dd];
                            int X = inv[dot(P[l], P[d])], Y = inv[dot(P[r], P[d])],
                                Z = inv[dot(P[u], P[d])];
                            if (!X || !Y || !Z)
                                continue;
                            Mask m = 0;
                            Map t = {};
                            for (int h = 0; h < size; h++) {
                                int p = picked[h],
                                    v = tab[X * dot(P[p], P[l]) % 5 +
                                            5 * (Y * dot(P[p], P[r]) % 5) +
                                            25 * (Z * dot(P[p], P[u]) % 5)];
                                m |= 1u << v;
                                t[p] = v;
                            }
                            seen.set(slot(m));
                            if (m == root)
                                aut.push_back(t);
                        }
                    }
    require(aut.size());
}
// a,b are the sets of points of multiplicity at least 2,3.
void weights(int size, int k, int start, Mask a = 0, Mask b = 0) {
    if (k == N) {
        for (auto &f : aut) {
            Mask x = 0, y = 0;
            for (int i = 0; i < size; i++) {
                int p = picked[i];
                if (w[p] > 1)
                    x |= 1u << f[p];
                if (w[p] > 2)
                    y |= 1u << f[p];
            }
            if (x < a || (x == a && y < b))
                return;
        }
        ++reps[N][size];
        array<int, 15> word{};
        int t = 0;
        for (int i = 0; i < size; i++)
            for (int j = 0; j < w[picked[i]]; j++)
                word[t++] = picked[i];
        require(t == N);
        shapes[N].push_back(word);
        return;
    }
    for (int j = start; j < size; j++)
        if (avail(picked[j], 1)) {
            int i = picked[j];
            add(i, 1);
            weights(size, k + 1, j, a | (1u << i), b | (w[i] > 2 ? 1u << i : 0));
            add(i, -1);
        }
}

void weighted(int size, int lo, int hi) {
    Mask mask = 0;
    for (int i = 0; i < size; i++)
        mask |= 1u << picked[i];
    if (seen.test(slot(mask)))
        return;
    canon(size, mask);
    leaves[size]++;
    for (N = lo; N <= hi; N++)
        if (size <= N && *max_element(m, m + 31) <= N - D)
            weights(size, size, 0);
    N = hi;
}
void shortLists(int start, int size) {
    if (size >= 7)
        weighted(size, 13, 14);
    if (size == 14)
        return;
    for (int p = start; p < 31; p++)
        if (!w[p] && avail(p, 1)) {
            add(p, 1);
            picked[size] = p;
            shortLists(p + 1, size + 1);
            add(p, -1);
        }
}
void search(int start, int size, const elim &matrix, R fix) {
    nodes[size]++;
    elim test = matrix;
    if (!test.add(fix))
        return;
    live[size]++;
    weighted(size, 15, 15);
    if (size == N)
        return;
    for (int p = start; p < 31; p++)
        if (!w[p] && avail(p, 1)) {
            elim next = matrix;
            for (R a : constraints[p])
                next.add(a);
            add(p, 1);
            picked[size] = p;
            search(p + 1, size + 1, next, fix);
            add(p, -1);
        }
}
void run() {
    V fr[] = {{1, 0, 0}, {0, 1, 0}, {0, 0, 1}, {4, 4, 4}};
    for (int i = 1; i < 125; i++) {
        V v = {i % 5, i / 5 % 5, i / 25};
        if (norm(v) == v)
            P.push_back(v);
    }
    int d = 0;
    for (int h = 0; h < 31; h++) {
        int c = 0;
        for (auto a : fr)
            c += !dot(P[h], a);
        ind[h] = c ? -1 : d++;
        for (int p = 0; p < 31; ++p)
            if (!dot(P[h], P[p]))
                incident[p].push_back(h);
    }
    require(d == 13);
    for (int p = 0; p < 31; p++) {
        int a = (find_if(P[p].begin(), P[p].end(), [](int c) { return c; }) -
                 P[p].begin() + 1) %
                3,
            b = (a + 1) % 3;
        for (int j : {a, b}) {
            R u = {};
            for (int i : incident[p])
                if (ind[i] >= 0)
                    u[ind[i]] = P[i][j];
            constraints[p].push_back(u);
        }
    }

    for (int x = 1; x < 125; x++)
        tab[x] = indexof({x % 5, x / 5 % 5, x / 25});
    for (int i = 0; i < 31; ++i)
        for (int j = 0; j < 31; ++j)
            if (i != j) {
                for (int h : incident[i])
                    if (!dot(P[h], P[j])) {
                        for (int k = 0; k < 31; k++)
                            prod[i][j][k] = dot(P[h], P[k]);
                        normal[i][j] = h;
                    }
            }
    for (int i = 0; i < 4; i++) {
        picked[i] = indexof(fr[i]);
        add(picked[i], 1);
    }
    N = 14;
    shortLists(0, 4);
    seen.reset();
    N = 15;
    // Fix an incident pair (p,h) with a nonzero cochain value at h.
    // The frame permutation acts on the second entry by inverse transpose.
    for (int p = 0; p < 31; p++)
        if (!w[p])
            for (int h : incident[p])
                if (ind[h] >= 0 && !counts[p][h]) {
                    array<int, 4> ord = {0, 1, 2, 3};
                    do {
                        V z = {}, s = {};
                        for (int j = 0; j < 3; j++) {
                            for (int r = 0; r < 3; r++)
                                z[r] = (z[r] + P[p][j] * fr[ord[j]][r]) % 5;
                        }
                        // mark pair using covariant p and inverse-transpose on h
                        array<int, 4> perm = ord;
                        for (int j = 0; j < 4; j++)
                            perm[ord[j]] = j;
                        for (int j = 0; j < 3; j++)
                            s[j] = dot(P[h], fr[perm[j]]);
                        int x = indexof(z), y = indexof(s);
                        require(!dot(P[x], P[y]));
                        counts[x][y] = true;
                    } while (next_permutation(ord.begin(), ord.end()));
                    R fix = {};
                    fix[ind[h]] = 1;
                    elim test;
                    for (R v : constraints[p])
                        test.add(v);
                    picked[4] = p;
                    add(p, 1);
                    search(0, 5, test, fix);
                    add(p, -1);
                }
    require(shapes[13].size() == 611 && shapes[14].size() == 79224 &&
            shapes[15].size() == 26760);
    for (int j = 13; j <= 15; j++) {
        cout << "length " << j << ", shapes " << shapes[j].size() << " by support";
        for (int i = 6; i <= j; i++)
            cout << " " << reps[j][i];
        cout << endl;
    }
}
} // namespace enumerate
