#include <array>
#include <algorithm>
#include <vector>
#include <iostream>
#include "shapes.h"
#include <stdexcept>
#include <cstdint>
#include <numeric>
// Test spaces of allowable shifts for thirteen through fifteen positions.
// No solver or external data. A search limit can only trigger a new
// complete pass or fail the verification. All arithmetic is in F_5.
namespace {
using namespace std;
void require(bool x) {
    if (!x)
        throw logic_error("plane test");
}
constexpr int inv[] = {0, 1, 3, 2, 4};
using P = array<int, 3>;
using V = array<int, 15>;
using Mat = array<V, 15>;
using Cubic = array<Mat, 15>;
P p[31];
int D[31][31];
V ids;
int n, c, nb, nc;
Cubic T[3];
Mat Q[3];
V lin;
int dot(const V &x, const V &y) {
    return inner_product(x.begin(), x.end(), y.begin(), 0) % 5;
}
void geometry() {
    int l = 0;
    for (int j = 1; j < 125; j++) {
        P r = {j % 5, j / 5 % 5, j / 25};
        if (*find_if(r.begin(), r.end(), [](int x) { return x; }) == 1)
            p[l++] = r;
    }
    for (int i = 0; i < 31; i++)
        for (int j = 0; j < 31; j++)
            D[i][j] = inner_product(p[i].begin(), p[i].end(), p[j].begin(), 0) % 5;
}
struct Basis {
    Mat a{};
    V pos{};
    int m = 0;
    bool insert(V x) {
        for (int j = 0; j < m; j++) {
            int k = pos[j];
            if (x[k]) {
                int h = 5 - x[k];
                for (int i = 0; i < n; ++i)
                    x[i] = (x[i] + h * a[j][i]) % 5;
            }
        }
        for (int i = 0; i < n; i++)
            if (x[i]) {
                int h = inv[x[i]];
                for (int k = 0; k < n; k++)
                    x[k] = x[k] * h % 5;
                pos[m] = i;
                a[m++] = x;
                return true;
            }
        return false;
    }
    vector<V> ker() const {
        vector<V> out;
        for (int i = 0; i < n; i++)
            if (find(pos.begin(), pos.begin() + m, i) == pos.begin() + m) {
                V x{};
                x[i] = 1;
                for (int j = m - 1; j >= 0; j--)
                    x[pos[j]] = (5 - dot(x, a[j])) % 5;
                out.push_back(x);
            }
        return out;
    }
};
// Construct the symmetric bilinear and trilinear arrays by power sums.
// For each projective point skip entries unless the omitted coordinates
// include every vanishing factor.
void coefficients() {
    nb = n == 13 ? 3 : (n == 14 ? 1 : 0);
    nc = n == 13 ? 0 : (n == 14 ? 3 : 1);
    lin = {};
    for (auto &x : Q)
        x = {};
    for (auto &x : T)
        x = {};
    for (int h = 0; h < 31; h++) {
        int y[15], d = 1, z = 0;
        for (int i = 0; i < n; i++) {
            int a = D[h][ids[i]];
            y[i] = a ? inv[a] : 1;
            if (a)
                d = d * a % 5;
            else
                z |= 1 << i;
        }
        // Count every zero that can be omitted, including those in the
        // last degree tested.
        if (__builtin_popcount(z) > (nc ? 3 : 2))
            continue;
        if (n == 13)
            for (int i = 0; i < n; i++)
                if (!(z & ~(1 << i)))
                    lin[i] = (lin[i] + d * y[i]) % 5;
        if (nb)
            for (int i = 0; i < n; i++)
                for (int j = 0; j < i; j++)
                    if (!(z & ~(1 << i | 1 << j)))
                        for (int a = 0; a < nb; a++) {
                            int b = d * y[i] * y[j] * (nb == 1 ? 1 : p[h][a]);
                            Q[a][j][i] = Q[a][i][j] = (Q[a][i][j] + b) % 5;
                        }
        if (nc)
            for (int i = 0; i < n; i++)
                for (int j = 0; j < i; j++)
                    for (int k = 0; k < j; k++)
                        if (!(z & ~(1 << i | 1 << j | 1 << k)))
                            for (int a = 0; a < nc; a++) {
                                Cubic &t = T[a];
                                int val = (t[i][j][k] + d * y[i] * y[j] * y[k] *
                                                            (nc == 1 ? 1 : p[h][a])) %
                                          5;
                                t[i][j][k] = t[i][k][j] = t[j][i][k] = t[j][k][i] =
                                    t[k][i][j] = t[k][j][i] = val;
                            }
    }
}
struct Form {
    Mat Q;
    V act(const V &x) const {
        V a = {};
        for (int k = 0; k < n; ++k)
            a[k] = dot(Q[k], x);
        return a;
    }
};
Form pol(int t, const V &x) {
    Form R{};
    for (int i = 0; i < n; i++)
        if (x[i])
            for (int j = 0; j < n; j++)
                for (int k = 0; k < j; k++)
                    R.Q[j][k] += T[t][i][j][k] * x[i];
    for (int j = 0; j < n; j++)
        for (int k = 0; k < j; k++)
            R.Q[k][j] = R.Q[j][k] %= 5;
    return R;
}

using Form3 = array<Form, 3>;
P K[15][15][15][15], G;

// The vector-valued quartic is represented by its symmetric tensor.
// In the partial contraction at x,x we sum over unordered first pairs,
// giving 2/4! = 3 in F_5. Only the indicated orders of the indices are used.
bool ready4 = false;
void setup4() {
    if (ready4)
        return;
    ready4 = true;
    G = {};
    for (int h = 0; h < 31; h++) {
        int r = 1;
        for (int i : ids)
            r = r * D[h][i] % 5;
        for (int a = 0; a < 3; a++)
            G[a] = (G[a] + 20 - r * p[h][a]) % 5;
    }
    for (int i = 0; i < 15; i++)
        for (int j = 0; j < i; j++)
            for (int k = 0; k < j; k++)
                for (int l = 0; l < k; l++) {
                    P z = {};
                    for (int h = 0; h < 31; h++) {
                        int t = 1;
                        for (int m = 0; m < 15 && t; m++)
                            if (m != i && m != j && m != k && m != l)
                                t = t * D[h][ids[m]] % 5;
                        for (int a = 0; a < 3; a++)
                            z[a] += t * p[h][a];
                    }
                    for (int &a : z)
                        a = (a * 3) % 5;
                    K[i][j][k][l] = K[i][k][j][l] = K[i][l][j][k] = K[j][k][i][l] =
                        K[j][l][i][k] = K[k][l][i][j] = z;
                }
}
struct Quartic {
    Form3 H;
    P q;
    void calc(const V &x) {
        setup4();
        H = {};
        for (int i = 0; i < 15; i++)
            if (x[i])
                for (int j = 0; j < i; j++)
                    if (x[j]) {
                        int r = x[i] * x[j] % 5;
                        for (int k = 0; k < 15; k++)
                            for (int l = 0; l < k; l++) {
                                auto t = K[i][j][k][l];
                                for (int a = 0; a < 3; a++)
                                    H[a].Q[k][l] += r * t[a];
                            }
                    }
        for (int a = 0; a < 3; a++) {
            auto &M = H[a].Q;
            for (int k = 0; k < 15; k++)
                for (int l = 0; l < k; l++)
                    M[l][k] = M[k][l] %= 5;
            q[a] = dot(x, H[a].act(x));
        }
    }
    void add(vector<Form> &forms) const {
        if (q == G)
            return;
        int i = 0;
        while (i < 3 && !q[i])
            i++;
        for (int j = 0; j < 3; j++)
            if (j != i) {
                if (!q[j])
                    forms.push_back(H[j]);
                else {
                    Form f = H[j];
                    int t = 5 - q[j] * inv[q[i]] % 5;
                    for (int a = 0; a < 15; a++)
                        for (int b = 0; b < 15; b++)
                            f.Q[a][b] = (f.Q[a][b] + t * H[i].Q[a][b]) % 5;
                    forms.push_back(f);
                }
            }
    }
};
bool line4(const V &v, const Quartic &u, const V &w, const Quartic &f) {
    P b = {}, c = {}, d = {};
    for (int a = 0; a < 3; a++) {
        b[a] = 4 * dot(u.H[a].act(v), w) % 5;
        c[a] = dot(u.H[a].act(w), w);
        d[a] = 4 * dot(f.H[a].act(v), w) % 5;
    }
    P values[6] = {u.q, f.q};
    for (int i = 1; i < 5; i++)
        for (int j = 0; j < 3; j++)
            values[i + 1][j] = (u.q[j] + f.q[j] + i * (b[j] + i * (c[j] + i * d[j]))) % 5;
    return count(values, values + 6, G) >= 4 ||
           count(values, values + 6, values[0]) >= 5 ||
           count(values, values + 6, values[1]) >= 5;
}
// Radical of a restriction, with the split-form test at equality.
// The pivot indices give a complement to the radical.
struct Kernel {
    Mat a = {};
    V piv = {};
    int rank = 0;
    bool split = true;
    int d;
    void calc(const Form &f, const vector<V> &b, int maxrank) {
        d = b.size();
        int determinant = 1;
        rank = 0;
        for (int j = 0; j < d; ++j) {
            V h = f.act(b[j]);
            for (int i = 0; i <= j; i++)
                a[j][i] = a[i][j] = dot(h, b[i]);
        }
        Mat B = a;
        for (int j = 0; j < d; ++j) {
            int i = rank;
            while (i < d && !a[i][j])
                ++i;
            if (i == d)
                continue;
            swap(a[rank], a[i]);
            int den = inv[a[rank][j]];
            for (i = rank + 1; i < d; i++)
                if (a[i][j]) {
                    int r = 5 - a[i][j] * den % 5;
                    for (int k = j; k < d; k++)
                        a[i][k] = (a[i][k] + r * a[rank][k]) % 5;
                }
            piv[rank++] = j;
            if (rank > maxrank)
                return;
        }
        split = true;
        if (rank != maxrank)
            return;
        for (int i = 0; i < rank; i++) {
            int j = i;
            while (j < rank && !B[piv[j]][piv[i]])
                ++j;
            require(j < rank);
            swap(B[piv[i]], B[piv[j]]);
            int h = B[piv[i]][piv[i]];
            determinant = determinant * h % 5;
            for (j = i + 1; j < rank; j++)
                if (B[piv[j]][piv[i]]) {
                    int r = 5 - B[piv[j]][piv[i]] * inv[h] % 5;
                    for (int k = i + 1; k < rank; k++) {
                        int &z = B[piv[j]][piv[k]];
                        z = (z + r * B[piv[i]][piv[k]]) % 5;
                    }
                }
        }
        split = determinant == 1 || determinant == 4;
    }
    vector<V> rad(const vector<V> &b) {
        vector<V> r;
        for (int i = 0; i < d; ++i)
            if (find(piv.begin(), piv.begin() + rank, i) == piv.begin() + rank) {
                V y = {}, v = {};
                y[i] = 1;
                for (int j = rank - 1; j >= 0; j--)
                    y[piv[j]] = (5 - dot(a[j], y)) * inv[a[j][piv[j]]] % 5;
                for (int j = 0; j < d; j++)
                    if (y[j])
                        for (int k = 0; k < n; ++k)
                            v[k] += y[j] * b[j][k];
                for (int &z : v)
                    z %= 5;
                r.push_back(v);
            }
        return r;
    }
};
// Span the restricted quadratic slices by squares and squares of sums.
// Each active fourth power contributes at most one dimension.
bool cat(const Basis &X) {
    int bound = c == 4 ? 10 : 2;
    int r = min(8, X.m - 3);
    if ((r * (r + 1)) / 2 <= bound)
        return true;
    int dim = r * (r + 1) / 2;
    using Row = array<int, 36>;
    array<Row, 36> el = {};
    int rank = 0;
    Quartic single[8];
    for (int i = 0; i < r; i++)
        single[i].calc(X.a[i + 3]);
    for (int i = 0; i < r; i++)
        for (int j = 0; j <= i; j++) {
            Quartic both;
            if (i != j) {
                V w{};
                for (int k = 0; k < 15; k++)
                    w[k] = (X.a[i + 3][k] + X.a[j + 3][k]) % 5;
                both.calc(w);
            }
            const auto &U = i == j ? single[i] : both;
            for (int a = 0; a < 3; a++) {
                Row row = {};
                int f = 0;
                for (int x = 0; x < r; x++) {
                    V v = U.H[a].act(X.a[x + 3]);
                    for (int y = 0; y <= x; y++)
                        row[f++] = dot(v, X.a[y + 3]);
                }
                for (int k = 0; k < dim; k++)
                    if (row[k]) {
                        if (el[k][k]) {
                            int t = 5 - row[k];
                            for (int z = k; z < dim; z++)
                                row[z] = (row[z] + t * el[k][z]) % 5;
                        } else {
                            int t = inv[row[k]];
                            for (int z = k; z < dim; z++)
                                el[k][z] = row[z] * t % 5;
                            if (++rank > bound)
                                return false;
                            break;
                        }
                    }
            }
        }
    return true;
}
int fastRank(Mat a, int limit = 15) {
    int r = 0;
    for (int i = 0; i < 15; i++) {
        int k = r;
        while (k < 15 && !a[k][i])
            ++k;
        if (k == 15)
            continue;
        swap(a[r], a[k]);
        int d = inv[a[r][i]];
        for (int j = r + 1; j < 15; j++)
            if (a[j][i]) {
                int b = 5 - d * a[j][i] % 5;
                for (int t = i + 1; t < 15; t++)
                    a[j][t] = (a[j][t] + b * a[r][t]) % 5;
            }
        if (++r > limit)
            break;
    }
    return r;
}
// Quick necessary tests on a single additional direction.
bool cheap(const V &w) {
    if (c == 5 && count(w.begin(), w.end(), 0) == 14)
        return false;
    Form h = pol(0, w);
    V g = h.act(w);
    if (dot(g, w))
        return false;
    if (count(g.begin(), g.end(), 0) > 10 && count(g.begin(), g.end(), 0) < 15)
        return false;
    int r = fastRank(h.Q, 2 * c);
    if (r > 2 * c)
        return false;
    if (c == 4)
        return true;
    Quartic a;
    a.calc(w);
    if (a.q != G) {
        vector<Form> q;
        a.add(q);
        for (auto &f : q)
            if (fastRank(f.Q, 10) > 10)
                return false;
        for (auto &f : q) {
            auto L = f.Q;
            for (int k = 0; k < 4; k++) {
                for (int i = 0; i < 15; i++)
                    for (int j = 0; j < 15; j++)
                        L[i][j] = (L[i][j] + h.Q[i][j]) % 5;
                if (fastRank(L, 10) > 10)
                    return false;
            }
        }
    } else {
        // Each quartic slice has rank at most two on the target space.
        for (int j = 0; j < 3; j++)
            if (fastRank(a.H[j].Q, 12) > 12)
                return false;
        if (G == P{}) {
            int mask = 0;
            for (int j = 0; j < 31; j++) {
                Mat B = {};
                for (int i = 0; i < 15; i++)
                    for (int k = 0; k < i; k++) {
                        int z = 0;
                        for (int l = 0; l < 3; l++)
                            z += a.H[l].Q[i][k] * p[j][l];
                        B[i][k] = B[k][i] = z % 5;
                    }
                if (fastRank(B, 10) > 10)
                    mask |= 1 << j;
                else {
                    for (int i = 0; i < 15; i++)
                        for (int k = 0; k < 15; k++)
                            B[i][k] = (B[i][k] + h.Q[i][k]) % 5;
                    if (fastRank(B, 10) > 10)
                        mask |= 1 << j;
                }
            }
            bool ok = false;
            for (int k = 0; k < 31; k++) {
                bool fail = false;
                for (int j = 0; j < 31; j++)
                    if ((mask >> j & 1) && !D[k][j])
                        fail = true;
                if (!fail) {
                    ok = true;
                    break;
                }
            }
            if (!ok)
                return false;
        }
    }
    return true;
}
// The order of positions and the choice of test subspaces change
// the number of visits, never the validity of a completed rejection.
int seed = 0;
void reorder() {
    // select six positions by cubic support, then a translation basis in the complement
    int x[15], a[15], b[15];
    iota(a, a + 15, 0);
    int best = -100000;
    int r[15];
    for (int i = 0; i < 15; i++)
        r[i] = fastRank(T[0][i]);
    std::uint32_t state = seed + 55;
    for (int rep = 0; rep < 140; rep++) {
        for (int i = 14; i >= 1; i--) {
            state = state * 1664525u + 1013904223u;
            swap(a[i], a[(state >> 12) % (i + 1)]);
        }
        int score = 0;
        for (int i = 0; i <= c; i++) {
            score += 3 * min(10, r[a[i]]);
            for (int j = 0; j < i; j++) {
                if (ids[a[i]] == ids[a[j]])
                    score -= 3;
                for (int k = 0; k < j; k++)
                    score += !!T[0][a[i]][a[j]][a[k]];
            }
        }
        if (score > best) {
            best = score;
            copy(a, a + 15, b);
        }
    }
    int base[3] = {b[14], -1, -1};
    for (int i = 13; i > c; i--)
        if (ids[b[i]] != ids[b[14]]) {
            base[1] = b[i];
            break;
        }
    require(base[1] >= 0);
    for (int h = 0; h < 31; h++)
        if (!D[h][ids[base[0]]] && !D[h][ids[base[1]]]) {
            for (int i = 13; i > c; i--)
                if (D[h][ids[b[i]]]) {
                    base[2] = b[i];
                    break;
                }
        }
    require(base[2] >= 0);
    int k = 0;
    for (int v : base)
        x[k++] = v;
    for (int v : b)
        if (find(base, base + 3, v) == base + 3)
            x[k++] = v;
    require(k == 15);
    V prev = ids;
    for (int i = 0; i < 15; i++)
        ids[i] = prev[x[i]];
    coefficients();
}
std::uint64_t number = 23;
bool mixed;
unsigned draw(unsigned n) {
    number ^= number << 13;
    number ^= number >> 7;
    number ^= number << 17;
    return (number >> 21) % n;
}
void mix(vector<V> &b) {
    int r = b.size();
    if (r < 2)
        return;
    for (int i = 0; i < r; i++)
        swap(b[i], b[draw(i + 1)]);
    for (int i = r - 1; i >= 0; i--)
        for (int j = 0; j < r; j++)
            if (i != j) {
                int t = draw(5);
                for (int a = 0; a < n; a++)
                    b[i][a] = (b[i][a] + t * b[j][a]) % 5;
            }
}
int budget, nodes;
long long calls, over;
bool distance(const Basis &A, int j, V x) {
    if (j == A.m) {
        int k = int(count(x.begin(), x.end(), 0));
        return k == 15 || k <= 10;
    }
    if (!distance(A, j + 1, x))
        return false;
    for (int t = 0; t < 4; t++) {
        for (int i = 0; i < n; i++)
            x[i] = (x[i] + A.a[j][i]) % 5;
        if (!distance(A, j + 1, x))
            return false;
    }
    return true;
}
int testcol(const Basis &A) {
    unsigned int hit = 0;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < A.m; j++)
            if (A.a[j][i])
                hit |= 1u << i;
    return __builtin_popcount(hit);
}
bool strict(const Basis &X, const Basis &Y) {
    if (Y.m > 0) {
        int u = testcol(Y);
        if (u < (Y.m < 4 ? 2 * Y.m + 3 : Y.m + 9))
            return false;
        if (Y.m <= 3 && !distance(Y, 0, V{}))
            return false;
    }
    Basis F = Y;
    if (X.m >= n - c - 1) {
        Basis Z{};
        for (auto v : X.ker())
            Z.insert(v);
        if (Z.m == c)
            F = Z;
        if (testcol(Z) < n - (c == 4 ? 2 : 0))
            return false;
    }
    if (F.m == c) {
        if (testcol(F) < n - (c == 4 ? 2 : 0))
            return false;
        if (!distance(F, 0, V{}))
            return false;
    }
    return true;
}

// X is contained in any space under consideration; Y is contained
// in its annihilator. Extend X or prove impossibility. Return true
// on a possible solution or if this traversal runs out of nodes.
bool solve(Basis X, Basis Y) {
    ++calls;
    if (++nodes > budget) {
        over++;
        return true;
    }
    if (X.m > n - c)
        return false;
    vector<Form> forms;
    for (int i = 0; i < nb; i++)
        forms.push_back({Q[i]});
    // contractions by translations already give earlier forms
    for (int i = 3; i < X.m; i++)
        for (int t = 0; t < nc; t++)
            forms.push_back(pol(t, X.a[i]));

    if (n == 15 && c == 5 && X.m > 3) {
        Quartic H[3];
        for (int i = 3; i < min(6, X.m); i++) {
            H[i - 3].calc(X.a[i]);
            for (int j = 3; j < i; j++)
                if (!line4(X.a[j], H[j - 3], X.a[i], H[i - 3]))
                    return false;
            H[i - 3].add(forms);
        }
    }
    for (const Form &r : forms)
        for (int j = 0; j < X.m; ++j)
            if (Y.insert(r.act(X.a[j])) && Y.m > c)
                return false;
    for (int i = 0; i < X.m; i++)
        for (int j = 0; j < Y.m; j++)
            if (dot(X.a[i], Y.a[j]))
                return false;
    {
        for (int i = 0; i < Y.m; ++i)
            if (n == 15 && count(Y.a[i].begin(), Y.a[i].end(), 0) > 10)
                return false;
    }
    // In the two shorter lengths Y consists of the fixed linear
    // test and gradients of forms vanishing on the full shift space.
    // Every nonzero combination is therefore an original relation.
    if (n < 15 && !distance(Y, 0, V{}))
        return false;
    if (n == 15 && X.m > 4 && !strict(X, Y))
        return false;
    if (n == 15 && X.m >= 8 && !cat(X))
        return false;
    if (X.m == n - c)
        return true;
    int extra = c - Y.m;
    auto ambient = Y.ker();
    vector<V> sub;
    int best = extra + 1;
    auto consider = [&](const vector<V> &W, int codim) {
        if (codim >= best)
            return;
        Basis A = X;
        vector<V> q;
        for (auto &v : W)
            if (A.insert(v))
                q.push_back(v);
        if (int(q.size()) <= codim)
            return;
        best = codim;
        sub = q;
    };
    consider(ambient, extra);
    require(best <= extra);
    for (const Form &f : forms) {
        Kernel K;
        K.calc(f, ambient, 2 * extra);
        if (K.rank > 2 * extra || !K.split)
            return false;
        int codim = extra - (K.rank + 1) / 2;
        if (codim < best)
            consider(K.rad(ambient), codim);
        if (!best)
            break;
    }

    if (!best) {
        for (auto v : sub)
            X.insert(v);
        return solve(X, Y);
    }
    // A subspace of codimension <= best within sub meets its first best+1 vectors
    if (mixed)
        mix(sub);
    int lim = 1;
    for (int j = 0; j <= best; j++) {
        for (int t = 0; t < lim; t++) {
            int x = t;
            V w = sub[j];
            for (int i = 0; i < j; i++, x /= 5)
                for (int k = 0; k < n; k++)
                    w[k] = (w[k] + x % 5 * sub[i][k]) % 5;
            if (n == 15 && X.m == 3 && !cheap(w))
                continue;
            Basis X2 = X;
            bool changed = X2.insert(w);
            require(changed);
            if (solve(X2, Y))
                return true;
        }
        lim *= 5;
    }
    return false;
}

bool attempt(const V &original) {
    ids = original;
    coefficients();
    if (n == 15) {
        number = 37 + seed;
        reorder();
        ready4 = false;
    }
    Basis X{}, Y{};
    for (int i = 0; i < 3; i++) {
        V v{};
        for (int j = 0; j < n; j++)
            v[j] = p[ids[j]][i];
        require(X.insert(v));
    }
    if (n == 13)
        Y.insert(lin);
    nodes = 0;
    return solve(X, Y);
}

struct Pass {
    int limit, start;
    bool shuffle;
};
void verify(int length, int codim, const vector<Pass> &passes) {
    n = length;
    c = codim;
    vector<V> work = enumerate::shapes[n];
    for (auto p : passes) {
        budget = p.limit;
        seed = p.start;
        mixed = p.shuffle;
        over = calls = 0;
        vector<V> keep;
        for (const V &v : work)
            if (attempt(v))
                keep.push_back(v);
        cout << "length " << n << ", codim " << c << ", seed " << seed << ", input "
             << work.size() << ", nodes " << calls << ", deferred " << over << endl;
        require(keep.size() == static_cast<size_t>(over));
        work.swap(keep);
        if (work.empty())
            return;
    }
    throw logic_error("unresolved case");
}
} // namespace
int main() {
    geometry();
    enumerate::run();
    verify(13, 4, {{5000, 0, false}});
    verify(14, 4, {{5000, 0, false}});
    verify(15, 4,
           {{60, 0, false},{350, 0, false},
            {1500, 884, false},
            {900, 31, true},
            {3300, 31, false},
            {8000, 302, true},
            {25000, 302, true},
            {50000, 89069, true},
            {90000, 110141, true}});
    verify(15, 5,
           {{200, 0, false},
            {900, 0, false},
            {2700, 0, false},
            {4500, 734, false},
            {12000, 734, false},
            {2800, 134, true},
            {36000, 89069, true},
            {120000, 3305, true}});
}
