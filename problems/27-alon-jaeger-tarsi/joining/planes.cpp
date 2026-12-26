#include <array>
#include <algorithm>
#include <vector>
#include <iostream>
#include "frames.h"
#include <stdexcept>
#include <cstdint>
#include <numeric>
// Codimension-four shift tests for twelve to fourteen active positions.
// All contractions used for the relation test come from the full shift space.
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
constexpr int c = 4;
Cubic T[3];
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
    nc = n == 14 ? 3 : 0;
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
                                int val =
                                    (t[i][j][k] + d * y[i] * y[j] * y[k] * p[h][a]) % 5;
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
// X must be contained in the proposed subspace, Y in its annihilator.
bool solve(Basis X, Basis Y) {
    ++calls;
    if (X.m > n - c)
        return false;
    vector<Form> forms;
    for (int i = 0; i < nb; i++)
        forms.push_back({Q[i]});
    for (int i = 0; i < X.m; i++)
        for (int t = 0; t < nc; t++)
            forms.push_back(pol(t, X.a[i]));

    for (const Form &r : forms)
        for (int j = 0; j < X.m; ++j)
            if (Y.insert(r.act(X.a[j])) && Y.m > c)
                return false;
    for (int i = 0; i < X.m; i++)
        for (int j = 0; j < Y.m; j++)
            if (dot(X.a[i], Y.a[j]))
                return false;
    // Every nonzero linear combination is an original relation.
    if (!distance(Y, 0, V{}))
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

void run(int size) {
    n = size;
    calls = 0;
    int survivors = 0;
    for (const V &v : enumerate::shapes[n])
        survivors += attempt(v);
    cout << n << " " << enumerate::shapes[n].size() << " " << calls << " " << survivors
         << endl;
    require(!survivors);
}
} // namespace
int main() {
    geometry();
    enumerate::run(5, 12, 14, 8, 11);
    for (int i = 0; i < 31; i++)
        require(enumerate::P[i] == p[i]);
    for (int i = 12; i <= 14; i++)
        run(i);
}
