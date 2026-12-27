#include <array>
#include <iostream>
#include <algorithm>
#include <numeric>
#include <vector>
#include <stdexcept>
using namespace std;
using A = array<int, 3>;
using V = array<int, 5>;
using G = array<V, 5>;
constexpr int inv[] = {0, 1, 3, 2, 4};
void check(bool ok) {
    if (!ok)
        throw logic_error("columns");
}
int reduce(G &g) {
    int r = 0;
    for (int i = 0; i < 5; i++) {
        int a = r;
        while (a < 5 && !g[a][i])
            a++;
        if (a == 5)
            continue;
        swap(g[r], g[a]);
        int m = inv[g[r][i]];
        for (int &v : g[r])
            v = v * m % 5;
        for (int j = 0; j < 5; j++)
            if (j != r && g[j][i]) {
                int t = 5 - g[j][i];
                for (int k = 0; k < 5; k++)
                    g[j][k] = (g[j][k] + t * g[r][k]) % 5;
            }
        r++;
    }
    return r;
}
int dot(V a, V b) { return inner_product(a.begin(), a.end(), b.begin(), 0) % 5; }
vector<A> P;
vector<V> X;
int E[31][31], ranks[6], ct;
void trial(array<int, 8> p) {
    ++ct;
    // The first three relation columns are the coordinate points.
    array<V, 8> c{};
    for (int i = 0; i < 5; i++) {
        c[i + 3][i] = 1;
        for (int j = 0; j < 3; j++)
            c[j][i] = (5 - P[p[i + 3]][j]) % 5;
    }
    G q{};

    for (auto a : X) {
        int m = 1, b[8];
        for (int j = 0; j < 8; j++) {
            b[j] = dot(c[j], a);
            m = m * b[j] * b[j] * (j >= 6 ? b[j] : 1) % 5;
            if (!m)
                break;
        }
        if (m) {
            for (int i = 0; i < 5; i++)
                for (int j = 0; j < 5; j++)
                    q[i][j] += m * a[i] * a[j];
        }
    }
    for (auto &v : q)
        for (int &x : v)
            x %= 5;
    G h = q;
    int r = reduce(h);
    ++ranks[r];
    if (r > 2)
        return;
    check(r == 2);
    bool ok = true;
    for (V z : X) {
        if (!all_of(h.begin(), h.end(), [&](V v) { return !dot(z, v); }))
            continue;
        int act[8] = {};
        for (auto a : X) {
            int m = 1, b[8];
            for (int j = 0; j < 8; j++) {
                b[j] = dot(c[j], a);
                m = m * b[j] * b[j] * (j >= 6 ? b[j] : 1) % 5;
                if (!m)
                    break;
            }
            if (!m)
                continue;
            int v = dot(z, a);
            for (int i = 0; i < 8; i++)
                act[i] += m * inv[b[i]] * v * v * v;
        }
        for (auto a : act)
            if (a % 5)
                ok = false;
        if (!ok)
            break;
    }
    check(!ok);
}
int main() {
    for (int i = 1; i < 3125; ++i) {
        V a{};
        int b = i;
        for (int &x : a) {
            x = b % 5;
            b /= 5;
        }
        if (*find_if(a.begin(), a.end(), [](int x) { return x != 0; }) != 1)
            continue;
        X.push_back(a);
        if (i < 125)
            P.push_back({a[0], a[1], a[2]});
    }
    check(X.size() == 781 && P.size() == 31);
    for (int i = 0; i < 31; i++)
        for (int j = 0; j < 31; j++)
            E[i][j] = (inner_product(P[i].begin(), P[i].end(), P[j].begin(), 0) % 5 == 0);
    array<int, 8> p{0, 1, 6, 9};
    check(P[6] == A{0, 0, 1} && P[9] == A{1, 1, 1});
    int m[31] = {};
    for (int i = 0; i < 31; i++)
        for (int a = 0; a < 4; a++)
            m[i] += E[i][p[a]] * 2;
    auto rec = [&](auto &&self, int j) -> void {
        if (j == 8) {
            trial(p);
            return;
        }
        int w = j < 6 ? 2 : 1;
        int first = (j == 5 ? p[4] + 1 : j == 7 ? p[6] : 0);
        for (int v = first; v < 31; v++)
            if (find(p.begin(), p.begin() + min(j, 6), v) == p.begin() + min(j, 6)) {
                bool ok = true;
                for (int i = 0; i < 31; i++)
                    if (m[i] + w * E[i][v] > 6) {
                        ok = false;
                        break;
                    }
                if (ok) {
                    for (int i = 0; i < 31; i++)
                        m[i] += w * E[i][v];
                    p[j] = v;
                    self(self, j + 1);
                    for (int i = 0; i < 31; i++)
                        m[i] -= w * E[i][v];
                }
            }
    };
    rec(rec, 4);
    cout << "counts " << ct;
    for (int v : ranks)
        cout << " " << v;
    cout << endl;
    check(ct == 59634 && ranks[2] == 180 && ranks[3] == 1677 && ranks[4] == 16998 &&
          ranks[5] == 40779);
}
