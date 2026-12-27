#include <algorithm>
#include <array>
#include <vector>
#include <iostream>
#include <random>
#include <numeric>
#include <map>
#include <stdexcept>
using namespace std;
void ensure(bool ok) {
    if (!ok)
        throw logic_error("failed rank test");
}
using V = vector<int>;
using Byte = unsigned char;
int inv5[] = {0, 1, 3, 2, 4};
// Echelon basis with the rightmost pivot first. At most 924
// columns are used. Delaying the remaining modular reductions
// within an insertion adds at most 16 per column.
struct Rank {
    int n, rank = 0;
    vector<vector<Byte>> pivot;
    Rank(int s) : n(s), pivot(n) {}
    bool insert(V &v) {
        for (int j = n - 1; j >= 0; j--) {
            int m = v[j] % 5;
            if (!m)
                continue;
            if (pivot[j].empty()) {
                pivot[j].resize(j + 1);
                for (int a = 0; a <= j; a++)
                    pivot[j][a] = v[a] % 5 * inv5[m] % 5;
                ++rank;
                return true;
            }
            for (int a = 0; a < j; a++)
                v[a] += (5 - m) * pivot[j][a];
        }
        return false;
    }
};
// T list positions, R independent equations and degree S.
// A monomial is permitted if its exponents are at most two
// except for at most one three. Levels use base-four codes.
template <int T, int R, int S> struct Grid {
    static constexpr int K = T - R, D = 4 * R + S;
    vector<V> levels[D + 1];
    V transitions[4 * R + 1];
    vector<V> lookup;
    V order;
    void prepare() {
        V p(T);
        auto go = [&](auto &&f, int i, bool big, int left) -> void {
            if (left < 0 || left > 2 * (T - i) + (!big))
                return;
            if (!left) {
                levels[current].push_back(p);
                return;
            }
            if (i == T)
                return;
            for (int d = 0; d <= (big ? 2 : 3); d++) {
                p[i] = d;
                f(f, i + 1, big || d == 3, left - d);
            }
            p[i] = 0;
        };
        for (current = 0; current < D; current++)
            go(go, 0, false, current);
        current = D;
        go(go, 0, false, D);
        vector<int> idx(1 << (2 * T), -1);
        auto code = [&](const V &v) {
            int s = 0;
            for (int i = 0; i < T; ++i)
                s += v[i] << (2 * i);
            return s;
        };
        // A transition removes one factor from the output. It stays permitted.
        for (int d = 1; d <= 4 * R; ++d) {
            for (int i = 0; i < int(levels[d - 1].size()); i++)
                idx[code(levels[d - 1][i])] = i;
            for (auto p : levels[d]) {
                int x = code(p);
                for (int j = 0; j < T; j++)
                    transitions[d].push_back(p[j] ? idx[x - (1 << (2 * j))] : -1);
            }
        }
        for (int j = 0; j < int(levels[4 * R].size()); j++)
            idx[code(levels[4 * R][j])] = j;
        // Free coordinates come first. Restrict input monomials to
        // them, and store indices of output minus input or -1.
        V cols;
        for (auto p : levels[S])
            if (code(p) < (1 << (2 * K)))
                cols.push_back(code(p));
        for (auto row : levels[D]) {
            int a = code(row);
            V v;
            for (int b : cols) {
                bool ok = true;
                for (int j = 0; j < K; j++)
                    if (row[j] < ((b >> (2 * j)) & 3)) {
                        ok = false;
                        break;
                    }
                v.push_back(ok ? idx[a - b] : -1);
            }
            lookup.push_back(std::move(v));
        }
        order.resize(lookup.size());
        iota(order.begin(), order.end(), 0);
        // This changes only the order of processing the rows.
        mt19937 mt(12111);
        shuffle(order.begin(), order.end(), mt);
    }
    int current;
    int getRank(const vector<V> &A, int bound) {
        // Last R columns are the ordered coordinate basis.
        for (int a = 0; a < R; a++)
            for (int b = 0; b < R; b++)
                ensure(A[a][K + b] == int(a == b));
        // Successive multiplication in the monomial quotient.
        V p = {1};
        for (int d = 1; d <= 4 * R; d++) {
            auto &x = A[(d - 1) / 4];
            V q(levels[d].size());
            auto &l = transitions[d];
            int g = 0;
            for (int j = 0; j < int(q.size()); j++) {
                int sum = 0;
                for (int i = 0; i < T; i++) {
                    int z = l[g++];
                    if (z >= 0)
                        sum += p[z] * x[i];
                }
                q[j] = sum % 5;
            }
            p.swap(q);
        }
        Rank B(lookup[0].size());
        V v(B.n);
        for (int a : order) {
            auto &l = lookup[a];
            for (int b = 0; b < B.n; b++)
                v[b] = l[b] < 0 ? 0 : p[l[b]];
            if (B.insert(v) && B.rank == bound)
                return B.rank;
        }
        return B.rank;
    }
};
