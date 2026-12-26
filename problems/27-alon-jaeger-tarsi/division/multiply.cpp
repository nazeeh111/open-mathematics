#include <iostream>
#include <vector>
#include <string>
#include <algorithm>
#include <numeric>
#include <stdexcept>
#include <random>
#include <cstdint>
using namespace std;
using V = vector<int>;
using Code = uint64_t;
struct Rank {
    int r = 0;
    vector<vector<uint16_t>> b;
    Rank(int n) : b(n) {}
    bool add(vector<uint16_t> &v) {
        int inv[] = {0, 1, 3, 2, 4};
        for (int j = int(b.size()) - 1; j >= 0; j--) {
            if (j % 2000 == 0)
                for (int i = 0; i <= j; i++)
                    v[i] %= 5;
            int a = v[j] % 5;
            if (!a)
                continue;
            auto &q = b[j];
            if (q.empty()) {
                q.resize(j + 1);
                for (int u = 0; u <= j; u++)
                    q[u] = v[u] * inv[a] % 5;
                r++;
                return true;
            }

            for (int i = 0; i < j; i++)
                v[i] += (5 - a) * q[i];
        }
        return false;
    }
};
Code bit(int j) { return 1ULL << (4 * j); }
void gen(int t, int s, bool boost, vector<Code> &v, Code x = 0) {
    if (s == 0) {
        v.push_back(x);
        return;
    }
    if (!t || s > 2 * t + boost)
        return;
    for (int i = 0; i <= min(s, 2 + int(boost)); i++)
        gen(t - 1, s - i, boost && i < 3, v, x + i * bit(t - 1));
}

void verify(bool p) {
    if (!p)
        throw logic_error("rank");
}
// Last R columns form the identity. Only a lower bound is needed.
void check(const vector<V> &B, int S, int target) {
    int R = B.size(), T = B[0].size(), K = T - R;
    verify(T <= 12);
    for (int i = 0; i < R; i++)
        for (int j = 0; j < R; j++)
            verify(B[i][K + j] == (i == j));
    vector<Code> rows, cols;
    gen(T, 4 * R + S, true, rows);
    gen(K, S, true, cols);
    mt19937 mt(174716);
    shuffle(rows.begin(), rows.end(), mt);
    vector<unsigned char> N(1 << (T * 2));
    auto pack = [&](Code x) {
        int v = 0;
        for (int i = 0; i < T; i++)
            v |= int((x >> (4 * i)) & 3) << (2 * i);
        return v;
    };
    N[0] = 1;
    for (int d = 1; d <= 4 * R; d++) {
        vector<Code> U;
        gen(T, d, true, U);
        for (auto p : U) {
            int q = pack(p), v = 0;
            for (int j = 0; j < T; j++)
                if ((p >> (4 * j)) & 3)
                    v += B[(d - 1) / 4][j] * N[q - (1 << (2 * j))];
            N[q] = v % 5;
        }
    }
    int n = cols.size();
    Rank rk(n);

    vector<int> c;
    for (auto p : cols)
        c.push_back(pack(p));
    vector<uint16_t> v(n);

    for (auto p : rows) {
        int u = pack(p);
        for (int i = 0; i < n; i++)
            v[i] = (((p - cols[i]) & 0x8888888888888888ULL) ? 0 : N[u - c[i]]);
        // Carry-safe elimination
        if (rk.add(v) && rk.r == target)
            break;
    }

    if (rk.r != target)
        cerr << T << " " << S << " " << rk.r << " expected " << target << endl;
    verify(rk.r == target);
}
vector<V> permutations() {
    int inv[] = {0, 1, 3, 2, 4};
    vector<V> G;
    for (int a = 0; a < 5; a++)
        for (int b = 0; b < 5; b++)
            for (int c = 0; c < 5; c++)
                for (int d = 0; d < 5; d++) {
                    if ((a * d - b * c) % 5 == 0)
                        continue;
                    V p;
                    for (int i = 0; i < 6; i++) {
                        int u = i == 5 ? b : (a + b * i) % 5,
                            v = i == 5 ? d : (c + d * i) % 5;
                        p.push_back(u ? v * inv[u] % 5 : 5);
                    }
                    if (find(G.begin(), G.end(), p) == G.end())
                        G.push_back(p);
                }
    verify(G.size() == 120);
    return G;
}
void pairs(int T, int top, int S, int target) {
    auto G = permutations();
    int count = 0;
    V v(6);
    auto rec = [&](auto &&self, int j, int left) -> void {
        if (j != 6) {
            for (int a = 0; a <= min(left, top); a++) {
                v[j] = a;
                self(self, j + 1, left - a);
            }
            return;
        }
        if (left)
            return;
        for (auto &p : G) {
            V a;
            for (int h : p)
                a.push_back(v[h]);
            if (a > v)
                return;
        }
        verify(v[0] && v[1]);
        // Send (1,0) and (1,1) to coordinate columns.
        vector<V> B(2);
        for (int i = 0; i < 6; i++)
            for (int k = (i < 2); k < v[i]; k++) {
                int a = i == 5 ? 0 : 1, b = i == 5 ? 1 : i;
                B[0].push_back((a + 5 - b) % 5);
                B[1].push_back(b);
            }
        B[0].insert(B[0].end(), {1, 0});
        B[1].insert(B[1].end(), {0, 1});
        cout << T << " ";
        for (int a : v)
            cout << a;
        cout << flush;
        check(B, S, target);
        cout << " " << target << endl;
        count++;
    };
    rec(rec, 0, T);
    verify(count == (T == 9 ? 2 : 22));
    cout << "orbits " << T << " " << count << endl;
}
int main() {
    for (int z = 0; z <= 1; z++) {
        vector<V> B(1, V(9, 1));
        B[0][0] -= z;
        check(B, 7, 2172);
        cout << "one " << z << " 2172" << endl;
    }
    pairs(9, 2, 5, 401);
    pairs(11, 4, 6, 2471);
    for (int a : {1, 2, 3}) {
        vector<V> B(2);
        for (int i = 0; i < 12; i++) {
            int v = i < 10 ? i / 5 : i < 11 ? 2 : 1 + a;
            B[0].push_back(v != 1);
            B[1].push_back(v == 1 ? 1 : v);
        }
        for (auto &w : B) {
            swap(w[0], w[10]);
            swap(w[5], w[11]);
        }
        check(B, 6, 4299);
        cout << "twelve " << a << " 4299" << endl;
    }
}
