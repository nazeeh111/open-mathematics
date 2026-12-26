// Six units and six doubles, in seven checks.
// Products are reduced immediately by fourth powers and pairs of cubes.
#include <string>
#include <iostream>
#include <algorithm>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <array>
#include <map>
using namespace std;
using V = array<int, 6>;
using Vec = vector<int>;
int inv[] = {0, 1, 3, 2, 4};
constexpr int n = 6;
int dot(V v, V w) { return inner_product(v.begin(), v.end(), w.begin(), 0) % 5; }
int wt(V v) {
    return count_if(v.begin(), v.end(), [](int x) { return x != 0; });
}
int encode(V v) {
    int s = 0;
    for (int a : v)
        s = s * 5 + a;
    return s;
}
V decode(int s) {
    V a{};
    for (int &v : a)
        v = s % 5, s /= 5;
    return a;
}
V L{1, 1, 1, 1, 1, 1};
V norm(V a) {
    int t = 5 - a.back();
    for (int i = 0; i < n; i++)
        a[i] = (a[i] + t * L[i]) % 5;
    auto p = find_if(a.begin(), a.end(), [](int i) { return i != 0; });
    if (p == a.end())
        throw logic_error("zero");
    t = inv[*p];
    for (int &x : a)
        x = x * t % 5;
    return a;
}
vector<V> X;
vector<Vec> P;
void points(int z) {
    L[0] = 1 - z;
    X.clear();
    P.clear();
    map<int, int> id;
    for (int i = 1; i < 3125; i++) {
        V a = decode(i);
        if (*find_if(a.begin(), a.end(), [](int x) { return x != 0; }) != 1)
            continue;
        if (z && !a[0])
            continue;
        bool ok = true;
        for (int t = 0; t < 5; t++) {
            int s = 0;
            for (int j = 0; j < 6; j++)
                s += a[j] == L[j] * t % 5;
            if (s >= 3)
                ok = false;
        }
        if (ok) {
            id[encode(a)] = X.size();
            X.push_back(a);
        }
    }
    V pi{0, 1, 2, 3, 4, 5};
    do {
        for (int v = 1; v <= 1 + 3 * z; v++) {
            Vec q;
            for (auto a : X) {
                V b{};
                for (int i = 0; i < n; i++)
                    b[i] = a[pi[i]];
                b[0] = b[0] * v % 5;
                q.push_back(id.at(encode(norm(b))));
            }
            P.push_back(q);
        }
    } while (next_permutation(pi.begin() + z, pi.end()));
}
int tab[11][15625];
vector<V> mons[11];
vector<V> lower[11];
vector<array<int, 35>> lookup;
void prepare() {
    for (auto &a : tab)
        fill(a, a + 15625, -1);
    for (int s = 0; s < 15625; s++) {
        V v = decode(s);
        int d = accumulate(v.begin(), v.end(), 0);
        if (d > 10 || *max_element(v.begin(), v.end()) > 3 ||
            count(v.begin(), v.end(), 3) > 1)
            continue;
        tab[d][encode(v)] = mons[d].size();
        mons[d].push_back(v);
    }
    for (int d = 1; d <= 10; d++)
        for (auto v : mons[d]) {
            V w{};
            for (int i = 0; i < n; i++) {
                if (!v[i]) {
                    w[i] = -1;
                    continue;
                }
                v[i]--;
                w[i] = tab[d - 1][encode(v)];
                v[i]++;
            }
            lower[d].push_back(w);
        }
    for (auto v : mons[10]) {
        array<int, 35> a{};
        int k = 0;
        for (auto w : mons[3])
            if (w.back() == 0) {
                V g{};
                for (int i = 0; i < n; i++)
                    g[i] = v[i] - w[i];
                a[k++] = *min_element(g.begin(), g.end()) < 0 ? -1 : tab[7][encode(g)];
            }
        if (k != 35)
            throw logic_error("input");
        lookup.push_back(a);
    }
}
Vec mul(const Vec &g, V a, int d) {
    Vec f(lower[d].size());
    int j = 0;
    for (auto w : lower[d]) {
        int v = 0;
        for (int i = 0; i < n; i++)
            if (w[i] >= 0)
                v += g[w[i]] * a[i];
        f[j++] = v % 5;
    }
    return f;
}
int test(const Vec &g) {
    int rk = 0;
    int mat[35][35];
    int seen[35] = {};
    for (auto &b : lookup) {
        int v[35];
        for (int i = 0; i < 35; i++)
            v[i] = b[i] < 0 ? 0 : g[b[i]];
        for (int i = 34; i >= 0; i--) {
            int c = v[i] % 5;
            if (!c)
                continue;
            if (seen[i]) {
                for (int j = 0; j < i; j++)
                    v[j] += (5 - c) * mat[i][j];
            } else {
                seen[i] = 1;
                for (int j = 0; j < i; j++)
                    mat[i][j] = v[j] * inv[c] % 5;
                if (++rk == 35)
                    return rk;
                break;
            }
        }
    }
    return rk;
}
bool valid(V a, V b, V c) {
    for (int i = 0; i < 6; i++)
        for (int j = i + 1; j < 6; j++) {
            if (L[i] == L[j] && a[i] == a[j] && b[i] == b[j] && c[i] == c[j])
                return false;
        }
    for (int i = 0; i < 6; i++)
        for (int j = i + 1; j < 6; j++) {
            int p = 5;
            while (p == i || p == j)
                p--;
            int x = -1, y = -1, w = -1;
            for (int h = 0; h < 6; h++)
                if (h != i && h != j) {
                    int r = (a[h] + (5 - a[p]) * L[h]) % 5,
                        s = (b[h] + (5 - b[p]) * L[h]) % 5,
                        t = (c[h] + (5 - c[p]) * L[h]) % 5;
                    if (!(r || s || t))
                        continue;
                    if (x < 0) {
                        x = r;
                        y = s;
                        w = t;
                    } else if (r * y % 5 != s * x % 5 || r * w % 5 != t * x % 5 ||
                               s * w % 5 != t * y % 5) {
                        x = -2;
                        break;
                    }
                }
            if (x != -2)
                return false;
        }
    return true;
}
long long ct, bad, paths, full, survive;

void run(int z) {
    points(z);
    ct = bad = paths = full = survive = 0;
    cout << "rows " << X.size() << " group " << P.size() << endl;
    int n = X.size();
    Vec g = {1};
    for (int d = 1; d <= 4; d++)
        g = mul(g, L, d);
    for (int i = 0; i < n; i++) {
        Vec h;
        bool keep = true;
        for (int p = 0; p < int(P.size()); p++) {
            if (P[p][i] < i) {
                keep = false;
                break;
            }
            if (P[p][i] == i)
                h.push_back(p);
        }
        if (!keep)
            continue;
        vector<Vec> A(n, Vec(n));
        auto gi = mul(g, X[i], 5);
        for (int j = i; j < n; j++)
            for (int k = j; k < n; k++)
                if (!A[j][k]) {
                    int r = -1;
                    if (valid(X[i], X[j], X[k])) {
                        r = test(mul(mul(gi, X[j], 6), X[k], 7));
                        ct++;
                        if (!r)
                            throw logic_error("zero rank");
                        if (r < 35)
                            bad++;
                    }
                    for (int p : h) {
                        int a = P[p][j], b = P[p][k];
                        A[a][b] = A[b][a] = r;
                    }
                }
        Vec out{i};
        auto dfs = [&](auto &&self, int lo) -> void {
            paths++;
            if (out.size() == 6) {
                full++;
                Vec e = g;
                int d = 4;
                for (int j : out)
                    e = mul(e, X[j], ++d);
                if (*max_element(e.begin(), e.end()))
                    return;
                survive++;
                // Every such six-tuple must give rank at most two on the
                // six restricted unit entries. This contradicts the pencil bound.
                vector<V> m;
                for (int a : out)
                    m.push_back(X[a]);
                int r = 0;
                for (int b = 0; b < 6; b++) {
                    int h = r;
                    while (h < 6 && !m[h][b])
                        h++;
                    if (h == 6)
                        continue;
                    swap(m[h], m[r]);
                    for (int k = r + 1; k < 6; k++) {
                        int w = m[k][b] * inv[m[r][b]] % 5;
                        for (int j = 0; j < 6; j++)
                            m[k][j] = (m[k][j] + (5 - w) * m[r][j]) % 5;
                    }
                    if (++r > 2)
                        throw logic_error("unresolved product");
                }
                return;
            }
            for (int j = lo; j < n; j++) {
                bool ok = true;
                for (int k = 1; k < int(out.size()); k++)
                    if (A[j][out[k]] < 1 || A[j][out[k]] == 35) {
                        ok = false;
                        break;
                    }
                if (!ok)
                    continue;
                for (int k = 1; k < int(out.size()); k++)
                    for (int b = 1; b < k; b++)
                        if (!valid(X[j], X[out[b]], X[out[k]]))
                            ok = false;
                if (!ok)
                    continue;
                out.push_back(j);
                self(self, j);
                out.pop_back();
            }
        };
        dfs(dfs, i);
        cout << i << " stab " << h.size() << " checked " << ct << " bad " << bad
             << " nodes " << paths << " full " << full << " normzero " << survive << endl;
    }
}
int main() {
    prepare();
    run(0);
    if (full != 32736 || survive != 6)
        throw logic_error("first");
    run(1);
    if (full != 30250 || survive)
        throw logic_error("second");
}
