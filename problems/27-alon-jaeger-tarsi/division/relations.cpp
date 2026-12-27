// Projected coordinate forms and their fourth powers and pairs of cubes.
// All ranks in the quotient by fifth powers of linear forms.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
#include "frames.h"
using namespace std;
using V = vector<int>;
using Mat = vector<V>;
using Code = uint64_t;
int inv[] = {0, 1, 3, 2, 4};
void require(bool ok) {
    if (!ok)
        throw logic_error("check");
}
V reduce(Mat &a) {
    V cols;
    int n = a[0].size(), r = 0;
    for (int j = 0; j < n && r < int(a.size()); j++) {
        int k = r;
        while (k < int(a.size()) && !a[k][j])
            k++;
        if (k == int(a.size()))
            continue;
        swap(a[k], a[r]);
        int v = inv[a[r][j]];
        for (int &x : a[r])
            x = x * v % 5;
        for (int h = 0; h < int(a.size()); h++)
            if (h != r) {
                int c = 5 - a[h][j];
                for (int b = 0; b < n; b++)
                    a[h][b] = (a[h][b] + c * a[r][b]) % 5;
            }
        r++;
        cols.push_back(j);
    }
    return cols;
}
Mat forms(Mat a) {
    // The nullspace is parametrized by the nonpivot variables.
    int n = a[0].size();
    V p = reduce(a);
    require(p.size() == a.size());
    Mat m(n);
    for (int i = 0; i < n; i++)
        if (find(p.begin(), p.end(), i) == p.end()) {
            for (int j = 0; j < n; j++)
                m[j].push_back(i == j);
            for (int j = 0; j < int(p.size()); j++)
                m[p[j]].back() = (5 - a[j][i]) % 5;
        }
    return m;
}
Code bit(int i) { return Code(1) << (4 * i); }
void fillMon(V &vars, int j, int left, Code code, vector<Code> &out) {
    if (!left) {
        out.push_back(code);
        return;
    }
    for (int i = j; i < int(vars.size()); i++)
        if (((code >> (4 * vars[i])) & 15) < 4)
            fillMon(vars, i, left - 1, code + bit(vars[i]), out);
}
struct Basis {
    int dim = 0;
    vector<vector<unsigned char>> a;
    Basis(int n) : a(n) {}
    void add(V &v) {
        for (int i = int(v.size()) - 1; i >= 0; i--) {
            int m = v[i] % 5;
            if (!m)
                continue;
            auto &p = a[i];
            if (!p.empty()) {
                for (int j = 0; j < i; j++)
                    v[j] += (5 - m) * p[j];
                continue;
            }
            p.resize(i + 1);
            for (int j = 0; j <= i; j++)
                p[j] = v[j] * inv[m] % 5;
            dim++;
            return;
        }
    }
};
struct Test {
    Mat x;
    int n, k, d;
    map<Code, int> id;
    Basis a;
    int total = 0;
    Test(const Mat &y, int D) : x(y), n(y.size()), k(y[0].size()), d(D), a(0) {
        V all;
        for (int i = 0; i < k; i++)
            all.push_back(i);
        vector<Code> m;
        fillMon(all, 0, d, 0, m);
        for (int h = 0; h < int(m.size()); h++)
            id[m[h]] = h;
        a = Basis(m.size());
    }
    void power(int i, int j = -1) {
        Mat w = {x[i]};
        V factors(d == 3 ? 3 : 4, i);
        if (j >= 0) {
            w.push_back(x[j]);
            factors = {i, i, i, j, j, j};
        }
        V p = reduce(w);
        require(p.size() == w.size());
        V vars;
        for (int h = 0; h < k; h++)
            if (find(p.begin(), p.end(), h) == p.end())
                vars.push_back(h);
        vector<Code> terms;
        fillMon(vars, 0, d - int(factors.size()), 0, terms);
        map<Code, int> poly = {{0, 1}};
        for (int h : factors) {
            map<Code, int> y;
            for (auto [b, m] : poly)
                if (m)
                    for (int r = 0; r < k; r++)
                        if (x[h][r] && ((b >> (4 * r)) & 15) < 4) {
                            auto &v = y[b + bit(r)];
                            v = (v + m * x[h][r]) % 5;
                        }
            poly.swap(y);
        }
        V c(a.a.size());
        for (auto h : terms) {
            total++;
            fill(c.begin(), c.end(), 0);
            for (auto [b, m] : poly)
                if (m) {
                    auto it = id.find(b + h);
                    if (it != id.end())
                        c[it->second] = m;
                }
            a.add(c);
        }
    }
    bool run() {
        for (int i = 0; i < n; i++)
            power(i);
        if (d >= 6)
            for (int i = 0; i < n; i++)
                for (int j = 0; j < i; j++)
                    power(i, j);
        return a.dim == total - (d == 8 ? n * (n - 1) / 2 : 0);
    }
};
int failures = 0;
void verify(Mat a, int d) {
    auto m = forms(a);
    Test t(m, d);
    if (!t.run()) {
        failures++;
        if (failures < 20) {
            cerr << "failure " << d << " " << t.total << " " << t.a.dim << " : ";
            for (auto &row : a) {
                for (int z : row)
                    cerr << z;
                cerr << " ";
            }
            cerr << endl;
        }
    }
}
set<V> seen;
int counts[4][13];
void triple(V code, int mode) {
    sort(code.begin(), code.end());
    if (!seen.insert(code).second)
        return;
    Mat C(3);
    for (int v : code)
        for (int i = 0; i < 3; i++)
            C[i].push_back(enumerate::P.at(v)[i]);
    for (auto &l : enumerate::P) {
        int w = 0;
        for (int x : code)
            w += enumerate::dot(l, enumerate::P[x]) != 0;
        if (w < 4)
            return;
    }
    for (int i = 0; i < 31; i++)
        if (code.size() - count(code.begin(), code.end(), i) < 6)
            return;
    counts[mode][code.size()]++;
    for (int s = 3; s <= 6; s++)
        verify(C, s);
}
void pencil(int left, int lim, V v) {
    if (left == 0) {
        V cols;
        for (int i = 0; i < int(v.size()); i++)
            for (int h = 0; h < v[i]; h++)
                cols.push_back(i);
        // With 0 and infinity doubled, singles at slopes 1,2 or 1,4.
        bool two = v == V{2, 2, 1, 1};
        for (int last : {3, 5}) {
            if (last == 5 && !two)
                continue;
            if (two)
                cols.back() = last;
            for (int k = -1; k < 6; k++) {
                V C = cols;
                if (k >= 0) {
                    auto a = enumerate::P[C[k]];
                    a[2] = 1;
                    C[k] = enumerate::indexof(a);
                    C.insert(C.end(), 3, 6);
                } else
                    C.insert(C.end(), 4, 6);
                triple(C, 1);
            }
        }
        return;
    }
    for (int i = 1; i <= min(left, lim); i++) {
        v.push_back(i);
        pencil(left - i, i, v);
        v.pop_back();
    }
}
void singles(V v, int first, int extra) {
    int w[] = {4, 4, 4};
    for (int i : v)
        for (int r = 0; r < 3; r++)
            w[r] -= enumerate::P[i][r] != 0;
    V x = v;
    for (int i = 0; i < 3; i++) {
        if (w[i] < 0)
            return;
        x.insert(x.end(), w[i], i == 2 ? 6 : i);
    }
    triple(x, 2);
    for (int i = first; i < 31; i++) {
        int cost = 2 - count(enumerate::P[i].begin(), enumerate::P[i].end(), 0);
        if (cost > 0 && cost <= extra) {
            v.push_back(i);
            singles(v, i, extra - cost);
            v.pop_back();
        }
    }
}
int linect[2][11];
void pairs(int n, int z, V v, int lim) {
    int left = n - z - accumulate(v.begin(), v.end(), 0);
    if (left == 0) {
        V extra = {3, 4, 5};
        do {
            Mat C(2, V(z));
            for (int i = 0; i < int(v.size()); i++)
                for (int h = 0; h < v[i]; h++) {
                    auto a = enumerate::P[i < 3 ? i : extra[i - 3]];
                    C[0].push_back(a[0]);
                    C[1].push_back(a[1]);
                }
            verify(C, 7);
            linect[z][n]++;
        } while (v.size() >= 4 && next_permutation(extra.begin(), extra.end()));
        return;
    }
    if (v.size() == 6)
        return;
    for (int i = 1; i <= min(left, lim); i++) {
        v.push_back(i);
        pairs(n, z, v, i);
        v.pop_back();
    }
}
int main() {
    enumerate::run(4, 8, 8, 4, 6);
    for (int i = 0; i < 6; i++)
        require(!enumerate::P[i][2]);
    require(enumerate::P[2] == enumerate::V{1, 1, 0} &&
            enumerate::P[3] == enumerate::V{1, 2, 0} &&
            enumerate::P[5] == enumerate::V{1, 4, 0});
    for (auto v : enumerate::shapes[8])
        triple(V(v.begin(), v.begin() + 8), 0);
    pencil(6, 2, {});
    singles({}, 0, 3);
    for (int i = 0; i < 3; i++) {
        cout << i;
        for (int h = 8; h <= 12; h++)
            cout << " " << counts[i][h];
        cout << " " << failures << endl;
    }
    for (int z = 0; z <= 1; z++)
        for (int n = 9; n <= 10; n++) {
            pairs(n, z, {}, n - z - 5);
            cout << "pencil " << n << " " << z << " " << linect[z][n] << " " << failures
                 << endl;
        }
    for (int z = 0; z <= 1; z++) {
        Mat C(1, V(8, 1));
        C[0][0] -= z;
        verify(C, 8);
    }
    cout << "single 2 " << failures << endl;
    require(!failures);
}
