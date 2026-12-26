// Simultaneous shift equations on twelve or thirteen units.
#include "frames.h"
#include <bitset>
#include <iostream>
#include <set>
#include <iterator>
using namespace std;
using enumerate::inv;
using enumerate::P;
using enumerate::require;
constexpr int Max = 13;
using V = array<int, Max>;
using Mat = array<V, Max>;
using Space = vector<V>;
int d, E[31][31];
int scalar(const V &x, const V &y) {
    int a = 0;
    for (int j = 0; j < d; j++)
        a += x[j] * y[j];
    return a % 5;
}
V act(const Mat &a, const V &x) {
    V y{};
    for (int i = 0; i < d; i++)
        y[i] = scalar(a[i], x);
    return y;
}
void add(V &x, int t, const V &y) {
    for (int i = 0; i < d; i++)
        x[i] = (x[i] + t * y[i]) % 5;
}
V unit(int i) {
    V x{};
    x[i] = 1;
    return x;
}
bool impose(Space &space, const V &row) {
    for (size_t i = 0; i < space.size(); i++)
        if (int u = scalar(space[i], row)) {
            V p = space[i];
            space.erase(space.begin() + i);
            for (auto &v : space)
                if (int w = scalar(v, row))
                    add(v, 5 - w * inv[u] % 5, p);
            return true;
        }
    return false;
}
// Congruence diagonalization. Reject if the isotropic dimension
// requested exceeds the radical dimension plus the Witt index.
bool possible(const Mat &a, Space b, int target) {
    int det = 1, r = 0, bound = int(b.size()) - target;
    while (!b.empty()) {
        int p = -1;
        for (int i = 0; i < (int)b.size(); i++) {
            V u = act(a, b[i]);
            if (scalar(b[i], u)) {
                p = i;
                break;
            }
            for (int j = 0; j < i; j++)
                if (scalar(b[j], u)) {
                    add(b[i], 1, b[j]);
                    p = i;
                    break;
                }
            if (p >= 0)
                break;
        }
        if (p < 0)
            break;
        V v = b[p];
        b.erase(b.begin() + p);
        V row = act(a, v);
        int z = scalar(row, v);
        require(z != 0);
        det = det * z % 5;
        ++r;
        for (V &x : b)
            if (int h = scalar(row, x))
                add(x, 5 - h * inv[z] % 5, v);
    }
    return r < 2 * bound || (r == 2 * bound && det * det % 5 == 1);
}

int tested, constantPass, rankPass, pointPass, individualFail, jointFail, largest;
long long vectors;
bitset<9765625> present;
int pent(int n) {
    int a = 1;
    while (n-- > 0)
        a *= 5;
    return a;
}
// Compute the free positions of a basis. Normalize on these
// positions also when checking a point on a joining line.
vector<int> pivots(Space a) {
    vector<int> idx;
    for (int i = 0; i < d; i++) {
        int r = idx.size(), j = r;
        while (j < int(a.size()) && !a[j][i])
            j++;
        if (j == int(a.size()))
            continue;
        swap(a[r], a[j]);
        int b = inv[a[r][i]];
        for (int &x : a[r])
            x = x * b % 5;
        for (int k = 0; k < int(a.size()); k++)
            if (k != r && a[k][i])
                add(a[k], 5 - a[k][i], a[r]);
        idx.push_back(i);
    }
    require(idx.size() == a.size() && idx.size() <= 10);
    return idx;
}
void exclude(const Space &A, const V &sh, const Space &pts, int target) {
    int total = (pent(target) - 1) / 4, small = (total - 1) / 5;
    auto positions = pivots(A);
    auto code = [&](const V &z) {
        int a = 0, b = 0;
        for (int h : positions) {
            if (!b)
                b = inv[z[h]];
            a = 5 * a + (b * z[h]) % 5;
        }
        require(a != 0);
        return a;
    };
    vector<int> must(pts.size());
    iota(must.begin(), must.end(), 0);
    int live = 0;
    for (int h = 0; h < 31; h++) {
        vector<int> line;
        for (int i = 0; i < d; i++)
            if (!E[h][sh[i]])
                line.push_back(i);
        if (line.size() < 5)
            continue;
        int i = line[0], j = line[1];
        if (sh[j] == sh[i])
            j = line[2];
        require(sh[i] != sh[j]);
        V C{}, D{};
        for (int k : line) {
            bool got = false;
            for (int x = 0; x < 5; x++)
                for (int z = 0; z < 5; z++) {
                    bool ok = true;
                    for (int e = 0; e < 3; e++)
                        if ((x * P[sh[i]][e] + z * P[sh[j]][e] + 5 - P[sh[k]][e]) % 5)
                            ok = false;
                    if (ok) {
                        C[k] = x;
                        D[k] = z;
                        got = true;
                    }
                }
            require(got);
        }
        vector<int> imp;
        for (int ii = 0; ii < int(pts.size()); ii++) {
            auto &v = pts[ii];
            for (int k : line)
                if ((C[k] * v[i] + D[k] * v[j] + 5 - v[k]) % 5) {
                    imp.push_back(ii);
                    break;
                }
        }
        if (int(imp.size()) < total - small) {
            individualFail++;
            return;
        }
        if (live < 4) {
            vector<int> rem;
            set_intersection(must.begin(), must.end(), imp.begin(), imp.end(),
                             back_inserter(rem));
            must = rem;
            live++;
        }
    }
    for (auto &v : pts) {
        int i = code(v);
        require(!present.test(i));
        present.set(i);
    }
    int g = 0;
    for (int i : must) {
        int deg = 0;
        for (int j = 0; j < int(pts.size()); j++)
            if (j != i) {
                bool ok = true;
                V y = pts[i];
                for (int w = 1; w < 5; w++) {
                    add(y, 1, pts[j]);
                    if (!present.test(code(y))) {
                        ok = false;
                        break;
                    }
                }
                deg += ok;
                if (deg >= total - 1)
                    break;
            }
        if (deg >= total - 1)
            g++;
    }
    for (auto &v : pts)
        present.reset(code(v));
    require(g < total - small * live);
    jointFail++;
}

// Compute homogeneous powers of the projective summation variable.
V weights(int t, int degree) {
    V v{};
    int cnt = 0;
    auto list = [&](auto &&self, int m, int start, int val) -> void {
        if (!m) {
            v[cnt++] = val;
            return;
        }
        for (int a = start; a < 3; a++)
            self(self, m - 1, a, val * P[t][a] % 5);
    };
    list(list, degree, 0, 1);
    return v;
}
void test(const V &sh) {
    tested++;
    int shift = 13 - d, target = d - 8;
    int L = (shift ? 3 : 1), Q = (shift ? 6 : 3), C = (shift ? 10 : 6);
    int con = 0;
    array<V, 3> linear{};
    array<Mat, 6> quad{};
    array<V, 31> cubic{};
    for (int t = 0; t < 31; t++) {
        V h{};
        int p = 1, z = 0;
        for (int i = 0; i < d; i++) {
            h[i] = E[t][sh[i]];
            p = p * h[i] % 5;
            z += !h[i];
        }
        cubic[t] = weights(t, 2 + shift);
        con += p;
        if (z > 2)
            continue;
        auto l = weights(t, shift), q = weights(t, 1 + shift);
        for (int i = 0; i < d; i++) {
            int a = 1;
            for (int j = 0; j < d; j++)
                if (i != j)
                    a = a * h[j] % 5;
            for (int f = 0; f < L; f++)
                linear[f][i] = (linear[f][i] + a * l[f]) % 5;
            for (int j = 0; j < i; j++) {
                int b = 1;
                for (int k = 0; k < d; k++)
                    if (k != i && k != j)
                        b = b * h[k] % 5;
                for (int f = 0; f < Q; f++)
                    quad[f][i][j] = quad[f][j][i] = (quad[f][i][j] + b * q[f]) % 5;
            }
        }
    }
    if (d == 12 && con % 5)
        return;
    constantPass++;
    Space A;
    for (int i = 0; i < d; i++)
        A.push_back(unit(i));
    for (int f = 0; f < L; f++) {
        for (int h = 0; h < 3; h++) {
            int z = 0;
            for (int i = 0; i < d; i++)
                z += linear[f][i] * P[sh[i]][h];
            require(z % 5 == 0);
        }
        impose(A, linear[f]);
    }
    // Choose a complement to the three-dimensional space of translations.
    int b = 1;
    while (sh[0] == sh[b])
        b++;
    int h = 0;
    while (E[h][sh[0]] || E[h][sh[b]])
        h++;
    int c = b + 1;
    while (c < d && !E[h][sh[c]])
        c++;
    require(c < d);
    for (int j : {0, b, c})
        require(impose(A, unit(j)));
    int m = A.size();
    require(m >= target && m <= 10);
    for (int f = 0; f < Q; f++)
        if (!possible(quad[f], A, target))
            return;
    rankPass++;
    auto good = [&](const V &v) {
        vectors++;
        for (int f = 0; f < Q; f++)
            if (scalar(v, act(quad[f], v)))
                return false;
        V ss{};
        for (int t = 0; t < 31; t++) {
            int f[4] = {1, 0, 0, 0};
            for (int i = 0; i < d; i++) {
                int y = E[t][sh[i]];
                for (int j = 3; j >= 1; j--)
                    f[j] = (f[j] * y + f[j - 1] * v[i]) % 5;
                f[0] = f[0] * y % 5;
            }
            if (f[3])
                for (int i = 0; i < C; i++)
                    ss[i] += f[3] * cubic[t][i];
        }
        for (int x : ss)
            if (x % 5)
                return false;
        return true;
    };
    Space sols;
    for (int i = 0; i < m; i++) {
        for (int y = 0; y < pent(i); y++) {
            V v = A[i];
            int b = y;
            for (int j = 0; j < i; j++, b /= 5)
                if (b % 5)
                    add(v, b % 5, A[j]);
            if (good(v))
                sols.push_back(v);
        }
    }
    int size = sols.size();
    largest = max(largest, size);
    if (size >= (pent(target) - 1) / 4) {
        pointPass++;
        exclude(A, sh, sols, target);
    }
}
int main() {
    enumerate::run(7, 13, 14, 8, 12);
    for (int i = 0; i < 31; i++)
        for (int j = 0; j < 31; j++)
            E[i][j] = enumerate::dot(P[i], P[j]);
    require(enumerate::shapes[13].size() == 611 && enumerate::shapes[14].size() == 79224);
    for (d = 12; d <= 13; d++) {
        tested = constantPass = rankPass = pointPass = individualFail = jointFail =
            largest = 0;
        vectors = 0;
        for (auto w : enumerate::shapes[26 - d]) {
            sort(w.begin(), w.begin() + 26 - d);
            if (d == 13) {
                V a{};
                copy(w.begin(), w.begin() + 13, a.begin());
                test(a);
                continue;
            }
            for (int i = 1; i < 14; i++)
                if (w[i] == w[i - 1]) {
                    V a{};
                    int k = 0;
                    for (int j = 0; j < 14; j++)
                        if (j != i && j != i - 1)
                            a[k++] = w[j];
                    require(k == 12);
                    test(a);
                }
        }
        cout << d << " " << tested << " " << constantPass << " " << rankPass << " "
             << vectors << " " << largest << " " << pointPass << " " << individualFail
             << " " << jointFail << endl;
        require(pointPass == individualFail + jointFail);
    }
}
