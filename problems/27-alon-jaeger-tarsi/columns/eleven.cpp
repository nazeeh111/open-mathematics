// Affine normalization and simultaneous coefficient tests.
#include <array>
#include <algorithm>
#include <iostream>
#include <vector>
#include <stdexcept>

using namespace std;
void require(bool x) {
    if (!x)
        throw logic_error("eleven-unit calculation");
}

constexpr int N = 11;
using Map = array<int, 31>;
using Shape = array<int, N>;
using Hist = array<int, 31>;
int n, z;
int val[31][3], ray[25][25];
vector<int> through[31];
Hist weight, lines;
vector<Map> group;
vector<int> send[25][25][25];
int infinity(int x, int y) {
    if (x == 0) {
        require(y != 0);
        return 30;
    }
    int inv[] = {0, 1, 3, 2, 4};
    return 25 + y * inv[x] % 5;
}
int aff(int x, int y) {
    if (x == 0 && y == 1)
        return 2;
    if (x == 2 && y == 0)
        return 5;
    return x + y * 5;
}
// Send an ordered noncollinear affine triple to 0, 1, 2.
// Indices 25 to 30 are the six points at infinity.
void init() {
    for (int i = 0; i < 25; i++) {
        int k = aff(i % 5, i / 5);
        val[k][0] = 1;
        val[k][1] = i % 5;
        val[k][2] = i / 5;
    }
    for (int i = 25; i < 31; i++) {
        val[i][1] = (i < 30);
        val[i][2] = (i == 30 ? 1 : i - 25);
    }
    for (int a = 0; a < 25; a++)
        for (int b = 0; b < 25; b++)
            if (a != b)
                for (int c = 0; c < 25; c++)
                    if (c != a && c != b) {
                        int s = val[a][1], t = val[a][2];
                        int X = (val[b][1] + 5 - s) % 5, Y = (val[b][2] + 5 - t) % 5,
                            U = (val[c][1] + 5 - s) % 5, V = (val[c][2] + 5 - t) % 5;
                        int D = (X * V + 25 - Y * U) % 5;
                        if (!D)
                            continue;
                        int inv[] = {0, 1, 3, 2, 4};
                        int f = inv[D];
                        Map G;
                        for (int i = 0; i < 31; i++) {
                            int x = val[i][1] + 5 - s * val[i][0],
                                y = val[i][2] + 5 - t * val[i][0];
                            int j = (f * (x * V + 50 - y * U)) % 5,
                                k = (f * (y * X + 50 - x * Y)) % 5;
                            G[i] = (i < 25 ? aff(j, k) : infinity(j, k));
                        }
                        require(G[a] == 0 && G[b] == 1 && G[c] == 2);
                        send[a][b][c].push_back(group.size());
                        group.push_back(G);
                    }
    require(group.size() == 12000);
    for (int i = 0; i < 31; i++)
        for (int h = 0; h < 31; h++)
            if ((val[i][0] * val[h][0] + val[i][1] * val[h][1] + val[i][2] * val[h][2]) %
                    5 ==
                0)
                through[i].push_back(h);
    for (int a = 0; a < 25; a++)
        for (int b = 0; b < 25; b++)
            if (a != b)
                ray[a][b] = infinity((val[a][1] + 5 - val[b][1]) % 5,
                                     (val[a][2] + 5 - val[b][2]) % 5);
}
int cmp(const Map &G, bool full = false) {
    int last = full ? 31 : 25;
    Hist h = {};
    for (int i = 0; i < last; i++)
        if (weight[i])
            h[G[i]] = weight[i];
    for (int i = 0; i < last; i++)
        if (h[i] != weight[i])
            return h[i] - weight[i];
    return 0;
}
long long sel, keep;
void study(const Shape &a);
using Table = array<array<int, 5>, 5>;
using Row = array<int, 11>;
// The indices are exponents of X and Y. The degree fixes
// the exponent of Z, tested only on extracting the coefficient.
Table prod(const Shape &a, int i0 = -1, int i1 = -1, int i2 = -1) {
    Table f{};
    f[0][0] = 1;
    int d = 0;
    for (int i = 0; i < n; i++)
        if (i != i0 && i != i1 && i != i2) {
            int *P = val[a[i]];
            d++;
            for (int j = min(4, d); j >= 0; j--)
                for (int k = min(4, d - j); k >= 0; k--)
                    f[j][k] = ((j ? P[0] * f[j - 1][k] : 0) +
                               (k ? P[1] * f[j][k - 1] : 0) + P[2] * f[j][k]) %
                              5;
        }
    return f;
}
int reduce(vector<Row> &rows) {
    int r = 0;
    for (int i = 0; i < n; i++) {
        int k = r;
        while (k < (int)rows.size() && !rows[k][i])
            k++;
        if (k == (int)rows.size())
            continue;
        swap(rows[r], rows[k]);
        int inv[] = {0, 1, 3, 2, 4};
        int b = inv[rows[r][i]];
        for (int &x : rows[r])
            x = x * b % 5;
        for (int j = 0; j < (int)rows.size(); j++)
            if (j != r && rows[j][i]) {
                b = 5 - rows[j][i];
                for (int l = i; l < n; l++)
                    rows[j][l] = (rows[j][l] + b * rows[r][l]) % 5;
            }
        r++;
    }
    rows.resize(r);
    return r;
}
// Both doubled coordinates must fit on the line at infinity.
// Its total weight is already controlled by z <= n-8.
void test() {
    int feasible = 0;
    for (int i = 25; i < 31; i++) {
        if (weight[i] > n - 10)
            continue;
        bool ok = true;
        for (int h : through[i])
            if (h != 0 && lines[h] > n - 6)
                ok = false;
        feasible += ok;
    }
    if (feasible < 2)
        return;
    ++sel;
    Shape a{};
    int l = 0;
    for (int i = 0; i < 31; i++)
        for (int j = 0; j < weight[i]; j++)
            a[l++] = i;
    require(l == n);
    auto f = prod(a);
    for (int i = n - 8; i <= 4; i++)
        if (f[4][i])
            return;
    keep++;
    study(a);
}
void update(int i, int t) {
    weight[i] += t;
    for (int h : through[i])
        lines[h] += t;
}
vector<int> stab;
void addInf(int k, int start) {
    if (k == 0) {
        for (int g : stab)
            if (cmp(group[g], true) > 0)
                return;
        test();
        return;
    }
    for (int i = start; i < 31; i++) {
        if (weight[i] >= n - 8)
            continue;
        bool ok = true;
        for (int h : through[i])
            if (lines[h] >= n - 4)
                ok = false;
        if (!ok)
            continue;
        update(i, 1);
        addInf(k - 1, i);
        update(i, -1);
    }
}
// Reject only if another frame increases the multiplicity
// vector. Further pruning of equal affine frames uses the stabilizer.
void finalAff() {

    int a[11], r = 0;
    for (int i = 0; i < 25; i++)
        if (weight[i])
            a[r++] = i;
    stab.clear();
    for (int i = 0; i < r; i++)
        if (weight[a[i]] == weight[0])
            for (int j = 0; j < r; j++)
                if (i != j && weight[a[j]] == weight[1])
                    for (int k = 0; k < r; k++)
                        if (i != k && j != k && weight[a[k]] >= weight[2])
                            for (int g : send[a[i]][a[j]][a[k]]) {
                                int h = cmp(group[g]);
                                if (h > 0)
                                    return;
                                if (h == 0)
                                    stab.push_back(g);
                            }
    addInf(z, 25);
}
// Choose a frame with lexicographically largest multiplicities.
void visit(int rem, int start) {
    if (!rem) {
        finalAff();
        return;
    }
    for (int i = start; i < 25; i++) {
        int maximum = ray[0][i] == ray[0][1] ? weight[1] : weight[2];
        if (weight[i] >= maximum)
            continue;
        bool ok = true;
        for (int h : through[i])
            if (lines[h] >= n - 4)
                ok = false;
        if (!ok)
            continue;
        update(i, 1);
        visit(rem - 1, i);
        update(i, -1);
    }
}
using Rows = vector<Row>;
Shape sh;
vector<int> Free, piv;
Rows A;
constexpr int power(int k) { return k ? 5 * power(k - 1) : 1; }
int mx;
long long vectors, passes;

int l2[11][11][5], l3[11][11][11][5];
bool testv(const Row &v) {
    int q[5] = {}, pos[11], r = 0;
    for (int i = 0; i < n; i++)
        if (v[i]) {
            for (int t = 0; t < r; t++) {
                int j = pos[t], b = v[i] * v[j];
                for (int e = 0; e < 5; e++)
                    q[e] += b * l2[i][j][e];
            }
            pos[r++] = i;
        }
    for (int e = n - 10; e < 5; e++)
        if (q[e] % 5)
            return false;
    if (n == 10)
        return true;
    int c[5] = {};
    for (int h = 2; h < r; h++)
        for (int j = 1; j < h; j++)
            for (int k = 0; k < j; k++) {
                int x = pos[h], y = pos[j], z = pos[k], d = v[x] * v[y] * v[z];
                for (int e = 0; e < 5; e++)
                    c[e] += d * l3[x][y][z][e];
            }
    for (int e = 0; e < 5; e++)
        if (c[e] % 5)
            return false;
    return true;
}
struct Pt {
    Row v;
    int pivot;
};
vector<Pt> pts;
int ix[390625];
bool edge(const Row &v) {
    int x = 0;
    for (int h : Free)
        x = x * 5 + v[h];
    return ix[x] >= 0;
}
Row add(const Row &a, const Row &b, int k) {
    Row v{};
    for (int i = 0; i < n; i++)
        v[i] = (a[i] + k * b[i]) % 5;
    return v;
}
long long num, polyZero;
vector<Pt> basis;
void finish();
// Enumerate all four-spaces in reduced row echelon form on
// Free. Every new normalized combination must be a valid point.

void enumerate(int start, Rows &line) {
    int need = 4;
    int rem = need - basis.size();
    if (!rem) {
        ++num;
        finish();
        return;
    }
    for (int j = start; j < int(pts.size()); j++) {
        auto &p = pts[j];
        if (!basis.empty() && p.pivot <= basis.back().pivot)
            continue;
        if (p.pivot + rem > int(Free.size()))
            continue;
        bool ok = true;
        for (auto &b : basis)
            if (b.v[Free[p.pivot]])
                ok = false;
        if (!ok)
            continue;
        Rows created;
        if (rem > 1)
            created = line;
        for (auto &v : line) {
            for (int t = 1; t < 5; t++) {
                auto x = add(v, p.v, t);
                if (!edge(x)) {
                    ok = false;
                    break;
                }
                if (rem > 1)
                    created.push_back(x);
            }
            if (!ok)
                break;
        }
        if (!ok)
            continue;
        created.push_back(p.v);
        basis.push_back(p);
        enumerate(j + 1, created);
        basis.pop_back();
    }
}
// Solve the linear tests after fixing an affine frame as
// complementary coordinates to the three generating rows.
void study(const Shape &a) {
    sh = a;
    A.assign(14 - n, Row{});
    piv.clear();
    Free.clear();
    pts.clear();
    for (int i = 0; i < n; i++) {
        auto v = prod(sh, i);
        for (int j = n - 9; j <= 4; j++)
            A[j - (n - 9)][i] = v[4][j];
        for (int j = 0; j < i; j++) {
            auto q = prod(sh, i, j);
            for (int e = n - 10; e < 5; e++)
                l2[i][j][e] = q[4][e];
            if (n > 10)
                for (int k = 0; k < j; k++) {
                    q = prod(sh, i, j, k);
                    for (int e = 0; e < 5; e++)
                        l3[i][j][k][e] = q[4][e];
                }
        }
    }
    for (int i = 0; i < 3; i++) {
        Row v{};
        v[find(sh.begin(), sh.begin() + n, i) - sh.begin()] = 1;
        A.push_back(v);
    }
    int q = reduce(A);
    for (auto &v : A)
        piv.push_back(find_if(v.begin(), v.end(), [](int h) { return h != 0; }) -
                      v.begin());
    for (int i = 0; i < n; i++)
        if (find(piv.begin(), piv.end(), i) == piv.end())
            Free.push_back(i);
    int m = Free.size();
    require(m <= 8);
    int d = power(m);
    fill(ix, ix + d, -1);
    for (int i = 0; i < m; i++)
        for (int id = power(m - 1 - i); id < 2 * power(m - 1 - i); id++) {
            int b = id;
            Row v{};
            for (int a = m - 1; a >= i; a--) {
                v[Free[a]] = b % 5;
                b /= 5;
            }
            for (int a = 0; a < q; a++) {
                int h = 0;
                for (int j : Free)
                    h += A[a][j] * v[j];
                v[piv[a]] = (5 - h % 5) % 5;
            }
            vectors++;
            if (testv(v)) {
                ix[id] = pts.size();
                pts.push_back({v, i});
                passes++;
            }
        }
    if (pts.size() >= 156) {
        long long t = num;
        Rows r;
        enumerate(0, r);
        mx = max(mx, int(num - t));
    }
}

// Sparse multiplication in seven variables with fifth powers zero.
// Code digits are exponents in order X,Y,Z, then the four shifts.
int poly(const vector<Row> &W) {
    constexpr int N = 78125;
    static short p[N], q[N];
    vector<int> I{0}, J;
    p[0] = 1;
    for (int j = 0; j < n; j++) {
        J.clear();
        for (int i : I)
            if (p[i] % 5) {
                int k = 1;
                for (auto &v : W) {
                    if (v[j] && i / k % 5 != 4) {
                        if (q[i + k] == 0)
                            J.push_back(i + k);
                        q[i + k] += (p[i] % 5) * v[j];
                    }
                    k *= 5;
                }
            }
        for (int i : I)
            p[i] = 0;
        for (int i : J)
            p[i] = q[i] % 5, q[i] = 0;
        swap(J, I);
    }
    int s = 0;
    for (int i : I) {
        if (p[i]) {
            if (n == 11 && i % 5 >= 3)
                ++s;
            if (n == 10 && i % 5 == 4) {
                int degree = 0;
                for (int a = i / 125; a; a /= 5)
                    degree += a % 5;
                if (degree == 3)
                    ++s;
            }
        }
        p[i] = 0;
    }
    return s;
}

void finish() {
    Rows w(3);
    for (int j = 0; j < 3; j++)
        for (int i = 0; i < n; i++)
            w[j][i] = val[sh[i]][j];
    for (auto &b : basis)
        w.push_back(b.v);
    if (poly(w))
        return;
    ++polyZero;
    require(n == 11);
    // Complementary to the coloops are six positions with
    // a four-dimensional space of relations.
    int coloops = 0;
    require(reduce(w) == 7);
    for (int i = 0; i < n; i++) {
        Rows a = w;
        for (auto &v : a)
            v[i] = 0;
        coloops += reduce(a) < 7;
    }
    require(coloops == 5);
}
int main() {
    init();
    for (n = 10; n <= 11; n++) {
        sel = keep = vectors = passes = num = mx = polyZero = 0;
        for (z = 0; z <= n - 8; z++) {
            for (int i = n - 8; i >= 1; i--)
                for (int j = i; j >= 1; j--)
                    for (int k = j; k >= 1; k--) {
                        int rem = n - z - i - j - k;
                        if (rem < 0)
                            continue;
                        update(0, i);
                        update(1, j);
                        update(2, k);
                        visit(rem, 3);
                        update(0, -i);
                        update(1, -j);
                        update(2, -k);
                    }
        }
        cout << n << " " << sel << " " << keep << " " << vectors << " " << passes << " "
             << num << " " << mx << " " << polyZero << endl;
        require(mx < 781);
    }
}
