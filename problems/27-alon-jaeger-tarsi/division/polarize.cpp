#include <set>
#include <string>
#include <array>
#include <algorithm>
#include <vector>
#include <iostream>
#include "frames.h"
#include <stdexcept>
#include <cstdint>
#include <numeric>
// Simultaneous polar tests on shift spaces, adapted from joining/planes.cpp.
// Cases of codimension at most four use only forced relations.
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
int n, nb, nc;
int c, nq;
bool exact;
Cubic T[6];
Mat Q[6];
V lin[3];
int constant;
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
    nb = n == 12 ? 6 : (n == 13 ? 3 : 1);
    nc = n == 12 ? 0 : n == 14 ? 3 : 6;
    constant = 0;
    for (auto &x : lin)
        x = {};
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
        int x = p[h][0], u = p[h][1], v = p[h][2];
        int a2[6] = {x * x, u * u, v * v, x * u, x * v, u * v};
        if (n == 12 && !z)
            constant = (constant + d) % 5;
        if (n <= 13)
            for (int i = 0; i < n; i++)
                if (!(z & ~(1 << i)))
                    for (int a = 0; a < (n == 12 ? 3 : 1); a++)
                        lin[a][i] = (lin[a][i] + d * y[i] * (n == 12 ? p[h][a] : 1)) % 5;
        if (nb)
            for (int i = 0; i < n; i++)
                for (int j = 0; j < i; j++)
                    if (!(z & ~(1 << i | 1 << j)))
                        for (int a = 0; a < nb; a++) {
                            int b = d * y[i] * y[j] *
                                    (n == 12 ? a2[a] : (nb == 1 ? 1 : p[h][a]));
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
                                                            (n == 13 ? a2[a] : p[h][a])) %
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

using Quartic = array<Cubic, 15>;
Quartic Four[10];
void fourth() {
    for (auto &v : Four)
        v = {};
    for (int h = 0; h < 31; h++) {
        V val{}, rev{};
        int d = 1, Z = 0;
        for (int i = 0; i < n; i++) {
            val[i] = D[h][ids[i]];
            if (val[i])
                d = d * val[i] % 5;
            else
                Z |= 1 << i;
            rev[i] = val[i] ? inv[val[i]] : 1;
        }
        if (__builtin_popcount(Z) > 4)
            continue;
        int factors[10], cnt = 0;
        for (int i = 0; i < 3; i++)
            for (int j = 0; j <= i; j++) {
                if (n == 13) {
                    for (int k = 0; k <= j; k++)
                        factors[cnt++] = p[h][i] * p[h][j] * p[h][k] % 5;
                } else
                    factors[cnt++] = p[h][i] * p[h][j] % 5;
            }
        require(cnt == nq);
        for (int i = 0; i < n; i++)
            for (int j = 0; j < i; j++)
                for (int k = 0; k < j; k++)
                    for (int l = 0; l < k; l++) {
                        if (Z & ~((1 << i) | (1 << j) | (1 << k) | (1 << l)))
                            continue;
                        int val = d * rev[i] * rev[j] * rev[k] * rev[l] % 5;
                        for (int a = 0; a < nq; ++a)
                            Four[a][i][j][k][l] =
                                (Four[a][i][j][k][l] + val * factors[a]) % 5;
                    }
    }
    for (int i = 0; i < n; i++)
        for (int j = 0; j < i; j++)
            for (int k = 0; k < j; k++)
                for (int l = 0; l < k; l++) {
                    array<int, 4> v{l, k, j, i};
                    do {
                        for (int a = 0; a < nq; ++a)
                            Four[a][v[0]][v[1]][v[2]][v[3]] = Four[a][i][j][k][l];
                    } while (next_permutation(v.begin(), v.end()));
                }
}
Form fourpol(int a, const V &v, const V &w) {
    Form f{};
    for (int i = 0; i < n; i++)
        if (v[i])
            for (int j = 0; j < n; j++)
                if (w[j] && i != j) {
                    int q = v[i] * w[j];
                    for (int k = 0; k < n; k++)
                        for (int l = 0; l < k; l++)
                            f.Q[k][l] += q * Four[a][i][j][k][l];
                }
    for (int j = 0; j < n; j++)
        for (int k = 0; k < j; k++)
            f.Q[k][j] = f.Q[j][k] %= 5;
    return f;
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
long long calls;
// A subset of u positions supporting d independent rows needs
// u>=3 for d=1, u>=5 for d=2, u>=n-14+2d for d=3..5.
bool restricts(const Basis &Y) {
    for (int t = 1; t <= Y.m; t++) {
        int cap = n + 1 - max(n - 14 + 2 * t, t == 1 ? 3 : 5);
        auto sub = [&](auto &&self, Basis b, int start) -> bool {
            if (b.m == Y.m - t) {
                int nr = 0;
                for (int i = 0; i < n; i++) {
                    V v{};
                    for (int j = 0; j < Y.m; j++)
                        v[j] = Y.a[j][i];
                    Basis z = b;
                    if (!z.insert(v) && ++nr == cap)
                        return false;
                }
                return true;
            }
            for (int i = start; i < n; ++i) {
                V v{};
                for (int j = 0; j < Y.m; ++j)
                    v[j] = Y.a[j][i];
                Basis z = b;
                if (z.insert(v) && !self(self, z, i + 1))
                    return false;
            }
            return true;
        };
        if (!sub(sub, {}, 0))
            return false;
    }
    return true;
}

long long cap = 15000, initcalls;

unsigned long long state = 1;
unsigned pick5() {
    state = state * 6364136223846793005ull + 1442695040888963407ull;
    return (state >> 32) % 5;
}
void mix(vector<V> &b) {
    for (int j = 0; j < int(b.size()); j++)
        for (int k = int(b.size()) - 1; k >= 0; k--)
            if (k != j) {
                int w = pick5();
                for (int i = 0; i < n; i++)
                    b[j][i] = (b[j][i] + w * b[k][i]) % 5;
            }
}
// X must be contained in the proposed subspace, Y in its annihilator.
bool solve(Basis X, Basis Y) {
    ++calls;
    if (calls - initcalls >= cap)
        return false;
    if (X.m > n - c)
        return false;
    vector<Form> forms;
    for (int i = 0; i < nb; i++)
        forms.push_back({Q[i]});
    for (int i = 3; i < X.m; i++)
        for (int t = 0; t < nc; t++)
            forms.push_back(pol(t, X.a[i]));

    V linear{};
    int values[10] = {};
    bool found = false;
    // At fourteen the quartics may be multiples of a single fourth power.
    // When one has nonzero value, normalize the common functional there.
    // Otherwise the tested basis vectors are in the common kernel.
    if (n == 14)
        for (int i = 3; i < X.m && !found; i++)
            for (int a = 0; a < nq; a++) {
                auto v = X.a[i];
                auto row = fourpol(a, v, v).act(v);
                if (int coeff = dot(row, v)) {
                    for (int j = 0; j < n; j++)
                        linear[j] = inv[coeff] * row[j] % 5;
                    for (int s = 0; s < nq; s++)
                        values[s] = dot(fourpol(s, v, v).act(v), v);
                    found = true;
                    break;
                }
            }
    for (int i = 3; i < X.m; i++)
        for (int j = 3; j <= i; j++)
            for (int a = 0; a < nq; a++) {
                Form h = fourpol(a, X.a[i], X.a[j]);
                if (found) {
                    int den =
                        (5 - values[a]) * dot(linear, X.a[i]) * dot(linear, X.a[j]) % 5;
                    for (int k = 0; k < n; k++)
                        for (int l = 0; l < n; l++)
                            h.Q[k][l] = (h.Q[k][l] + den * linear[k] * linear[l]) % 5;
                }
                forms.push_back(h);
            }
    for (const Form &r : forms)
        for (int j = 0; j < X.m; ++j)
            if (Y.insert(r.act(X.a[j])) && Y.m > c)
                return false;
    for (int i = 0; i < X.m; i++)
        for (int j = 0; j < Y.m; j++)
            if (dot(X.a[i], Y.a[j]))
                return false;
    if (Y.m > c)
        return false;
    if (n > 12 && !restricts(Y))
        return false;
    if (Y.m == c && X.m < n - c) {
        for (V v : Y.ker())
            X.insert(v);
        return solve(X, Y);
    }
    if (X.m == n - c) {
        if (!exact)
            return true;
        for (V v : X.ker())
            Y.insert(v);
        require(Y.m == c);
        return restricts(Y);
    }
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
    // Elementary basis changes affect only the order of the search.
    mix(sub);
    int lim = 1;
    for (int j = 0; j <= best; j++) {
        for (int t = 0; t < lim; t++) {
            int x = t;
            V w = sub[j];
            for (int i = 0; i < j; i++, x /= 5)
                for (int k = 0; k < n; k++)
                    w[k] = (w[k] + x % 5 * sub[i][k]) % 5;
            Basis X2 = X;
            bool changed = X2.insert(w);
            require(changed);
            if (calls - initcalls >= cap)
                return false;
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
    if (nq)
        fourth();
    Basis X{}, Y{};
    for (int i = 0; i < 3; i++) {
        V v{};
        for (int j = 0; j < n; j++)
            v[j] = p[ids[j]][i];
        require(X.insert(v));
    }
    if (constant)
        return false;
    if (n <= 13)
        for (auto &u : lin)
            Y.insert(u);
    return solve(X, Y);
}

// A node limit gives no exclusion. A later pass starts over from scratch.
vector<V> pass(const vector<V> &lists, int codim, bool equality, bool quartic,
               long long limit, unsigned seed) {
    c = codim;
    exact = equality;
    state = seed;
    cap = limit;
    calls = 0;
    nq = quartic ? (n == 13 ? 10 : 6) : 0;
    vector<V> rem;
    int unfinished = 0;
    for (auto &v : lists) {
        initcalls = calls;
        bool hit = attempt(v);
        if (calls - initcalls >= cap)
            ++unfinished;
        if (hit || calls - initcalls >= cap)
            rem.push_back(v);
    }
    cout << n << " " << c << " " << nq << " " << lists.size() << " " << calls << " "
         << unfinished << " " << rem.size() << endl;
    return rem;
}
void finish(const vector<V> &a) {
    if (a.empty())
        return;
    for (auto &v : a) {
        for (int j = 0; j < n; j++)
            cerr << char(65 + v[j]);
        cerr << endl;
    }
    throw logic_error("unresolved plane");
}
} // namespace
int main(int argc, char **argv) {
    geometry();
    require(argc == 2);
    if (string(argv[1]) == "13") {
        n = 13;
        enumerate::run(5, 13, 13, 6, 10);
        for (int i = 0; i < 31; i++)
            require(enumerate::P[i] == p[i]);
        auto &v = enumerate::shapes[13];
        require(v.size() == 77401);
        auto b = pass(v, 4, false, false, 2000, 307);
        if (!b.empty())
            b = pass(b, 4, false, false, 100000, 4258);
        finish(b);
        auto a = pass(v, 5, true, false, 500, 777);
        a = pass(a, 5, true, false, 5000, 1025);
        if (!a.empty())
            a = pass(a, 5, true, true, 100000, 215617);
        finish(a);
        return 0;
    }
    require(string(argv[1]) == "14");
    enumerate::run(7, 13, 14, 8, 12);
    for (int i = 0; i < 31; ++i)
        require(enumerate::P[i] == p[i]);
    require(enumerate::shapes[13].size() == 611 && enumerate::shapes[14].size() == 79224);
    set<V> small;
    for (V &v : enumerate::shapes[14]) {
        sort(v.begin(), v.begin() + 14);
        for (int i = 1; i < 14; i++)
            if (v[i] == v[i - 1]) {
                V w{};
                int r = 0;
                for (int j = 0; j < 14; j++)
                    if (j != i && j != i - 1)
                        w[r++] = v[j];
                require(r == 12);
                small.insert(w);
            }
    }
    n = 12;
    require(small.size() == 182159);
    finish(pass(vector<V>(small.begin(), small.end()), 3, false, false, 1000, 13254));
    // Separate invocation of the frame enumeration is used at thirteen.
    n = 14;
    auto b = pass(enumerate::shapes[14], 4, false, false, 3000, 155122);
    if (!b.empty())
        b = pass(b, 4, false, false, 10000, 81249);
    finish(b);
    auto a = pass(enumerate::shapes[14], 5, true, false, 200, 700);
    a = pass(a, 5, true, true, 3000, 847);
    if (!a.empty())
        a = pass(a, 5, true, true, 1000000, 512944);
    finish(a);
}
