// Images of the forbidden monomials in the ordinary polynomial
// ring on the kernel. For the two smallest row counts we also
// compute the rank of multiplication using norm.h.
#include "norm.h"
#include <functional>
#include <string>
using Code = long long;
Code mon(int i) { return Code(1) << (3 * i); }

// Base-eight indices allow all exponents through six.
vector<Code> monomials(int k, int d) {
    vector<Code> ans;
    auto visit = [&](auto &&self, int i, int n, Code p) -> void {
        if (!n) {
            ans.push_back(p);
            return;
        }
        for (int j = i; j < k; j++)
            self(self, j, n - 1, p + mon(j));
    };
    visit(visit, 0, d, 0);
    return ans;
}

// Matrix B has the identity as its last block.
// The t original coordinates restrict to linear forms in k variables.
vector<V> coordinates(const vector<V> &B) {
    int r = B.size(), t = B[0].size(), k = t - r;
    vector<V> v(t, V(k));
    for (int i = 0; i < k; i++)
        v[i][i] = 1;
    for (int h = 0; h < r; h++)
        for (int i = 0; i < k; i++)
            v[k + h][i] = (5 - B[h][i]) % 5;
    return v;
}
int forbidden(const vector<V> &B, int s) {
    auto v = coordinates(B);
    int k = v[0].size(), t = v.size();
    auto m = monomials(k, s);
    map<Code, int> ids;
    for (int i = 0; i < int(m.size()); i++)
        ids[m[i]] = i;
    Rank basis(m.size());
    auto add = [&](Code a, V factors) {
        V row(m.size());
        auto expand = [&](auto &&self, Code h, int j, int d) -> void {
            if (j == int(factors.size())) {
                row[ids.at(h)] += d;
                return;
            }
            for (int i = 0; i < k; i++)
                if (v[factors[j]][i])
                    self(self, h + mon(i), j + 1, v[factors[j]][i] * d % 5);
        };
        expand(expand, a, 0, 1);
        basis.insert(row);
    };
    for (int i = 0; i < t; i++) {
        for (Code a : monomials(k, s - 4))
            add(a, {i, i, i, i});
        if (s == 6)
            for (int j = 0; j < i; j++)
                add(0, {i, i, i, j, j, j});
    }
    return basis.rank;
}
// Multiplicities on (1,t), t=0,...,4, then (0,1).
vector<V> pencil(const string &pattern) {
    vector<V> B(2);
    for (int i = 0; i < 6; i++)
        for (int j = 0; j < pattern[i] - '0'; j++) {
            B[0].push_back(int(i < 5));
            B[1].push_back(i == 5 ? 1 : i);
        }
    int n = B[0].size();
    int first = 0;
    while (B[0][first] == B[0].back() && B[1][first] == B[1].back())
        ++first;
    for (auto &row : B)
        swap(row[first], row[n - 2]);
    for (int i = 0; i < 2; i++) {
        int a = inv5[B[i][n - 2 + i]];
        ensure(a);
        for (int &v : B[i])
            v = v * a % 5;
        int b = B[1 - i][n - 2 + i];
        for (int j = 0; j < n; j++)
            B[1 - i][j] = (B[1 - i][j] + (5 - b) * B[i][j]) % 5;
    }
    return B;
}
int main() {
    Grid<8, 1, 6> G;
    G.prepare();
    for (int z : {0, 1}) {
        vector<V> B(1, V(8, 1));
        B[0][0] = 1 - z;
        int d = forbidden(B, 6), r = G.getRank(B, 679);
        ensure(d == 245 && r == 679);
        cout << z << " " << d << " " << r << endl;
    }
    Grid<10, 2, 5> H;
    H.prepare();
    for (string s : {"222220", "222211"}) {
        vector<V> B = pencil(s);
        int d = forbidden(B, 5), r = H.getRank(B, 714);
        ensure(d == 78 && r == 714);
        cout << s << " " << d << " " << r << endl;
    }
    for (string s : {"222200", "222110", "221111"}) {
        int d = forbidden(pencil(s), 6);
        ensure(d == 184);
        cout << s << " " << d << endl;
    }
}
