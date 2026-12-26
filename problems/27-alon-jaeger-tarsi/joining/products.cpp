// Multiplication by the nonbasis labels, after removing a basis product.
// A base-four digit gives the exponent of one variable in the smaller box.
#include "frames.h"
#include <iostream>
#include <set>
using namespace std;
constexpr int inv5[] = {0, 1, 3, 2, 4};
void check(bool b) {
    if (!b)
        throw logic_error("multiplication check");
}
using Linear = array<int, 6>;
using List = vector<Linear>;
struct Space {
    int n;
    vector<vector<int>> basis;
    vector<int> pos;
    Space(int dim) : n(dim), basis(3 * n + 1), pos(1 << (2 * n)) {
        for (int z = 0; z < (int)pos.size(); z++) {
            int d = 0;
            for (int i = 0; i < n; i++)
                d += (z >> (2 * i)) & 3;
            pos[z] = basis[d].size();
            basis[d].push_back(z);
        }
    }
    // Compute the product on a monomial, reducing after each factor.
    vector<int> product(int z, int d, const List &factors) const {
        vector<int> v(basis[d].size());
        v[pos[z]] = 1;
        for (const auto &a : factors) {
            vector<int> w(basis[d + 1].size());
            for (int i = 0; i < (int)v.size(); i++)
                if (v[i]) {
                    int m = basis[d][i];
                    for (int j = 0; j < n; j++)
                        if (((m >> (2 * j)) & 3) < 3)
                            w[pos[m + (1 << (2 * j))]] += v[i] * a[j];
                }
            for (int &b : w)
                b %= 5;
            v.swap(w);
            d++;
        }
        return v;
    }
    static int rank(vector<vector<int>> A) {
        int r = 0;
        for (int j = 0; j < (int)A[0].size(); j++) {
            int i = r;
            while (i < (int)A.size() && !A[i][j])
                i++;
            if (i == (int)A.size())
                continue;
            swap(A[i], A[r]);
            int h = inv5[A[r][j]];
            for (int k = j; k < (int)A[r].size(); k++)
                A[r][k] = A[r][k] * h % 5;
            for (i = r + 1; i < (int)A.size(); i++)
                if (A[i][j]) {
                    int q = 5 - A[i][j];
                    for (int k = j; k < (int)A[i].size(); k++)
                        A[i][k] = (A[i][k] + q * A[r][k]) % 5;
                }
            r++;
            if (r == (int)A.size())
                break;
        }
        return r;
    }
    void test(const List &v, int top) const {
        for (int d = 0; d <= top; d++) {
            vector<vector<int>> A, B;
            for (int x : basis[d])
                A.push_back(product(x, d, v));
            if (d >= 4)
                for (auto f : v)
                    for (int x : basis[d - 4])
                        B.push_back(product(x, d - 4, List(4, f)));
            int b = d >= 4 ? rank(B) : 0;
            check(b == (d < 4 ? 0 : (int)v.size() * (d == 4 ? 1 : n - 1)));
            check(rank(A) + b == (int)basis[d].size());
        }
    }
};
const Space five(5), six(6);
// Seven positions. The first two columns of the relation matrix are a basis.
int sevenCount, multiplicities[6] = {1, 0, 0, 0, 0, 1};
void seven(List &A, int j, int start) {
    if (j == 5) {
        sevenCount++;
        five.test(A, 5);
        return;
    }
    for (int i = start; i < 6; i++)
        if (multiplicities[i] < 2) {
            A[0][j] = (i < 5);
            A[1][j] = i == 5 ? 1 : i;
            multiplicities[i]++;
            seven(A, j + 1, i);
            multiplicities[i]--;
        }
}
void eight() {
    enumerate::run(7, 8, 8, 5, 6);
    for (auto &v : enumerate::shapes[8]) {
        List A(3);
        int j = 0;
        bool used[3] = {};
        for (int i = 0; i < 8; i++) {
            auto a = enumerate::P[v[i]];
            int t = 0;
            while (t < 3 && !a[t])
                ++t;
            if (t < 3 && !used[t] && accumulate(a.begin(), a.end(), 0) == 1) {
                used[t] = true;
                continue;
            }
            check(j < 5);
            for (int b = 0; b < 3; b++)
                A[b][j] = a[b];
            j++;
        }
        check(j == 5);
        five.test(A, 4);
    }
    cout << 8 << " " << 5 << " " << enumerate::shapes[8].size() << " " << 62 << endl;
}

namespace space {
using Point = array<int, 4>;
vector<Point> p;
int dotp[156][156], tab[625];
int point(int a, int b, int c, int d) {
    return tab[a % 5 + 5 * (b % 5 + 5 * (c % 5 + 5 * (d % 5)))];
}
int P[10]{0, 1, 2, 3, 4};
int plane[9][9][9];
bitset<21000000> seen;
int C[157][5];
// Combinatorial number system for the four points outside a fixed frame.
int comb(array<int, 4> x) {
    sort(x.begin(), x.end());
    int r = 0;
    for (int i = 0; i < 4; i++) {
        check(x[i] >= 5);
        r += C[x[i] - 5][i + 1];
    }
    return r;
}
// Send every ordered frame to the basis points and their sum.
// Compute the four dual rows once for each unordered basis,
// normalize at the fifth point and permute the rows.
void mark() {
    for (int i = 0; i < 9; i++)
        for (int j = 0; j < 9; j++)
            for (int k = 0; k < 9; k++)
                if (i != j && i != k && j != k) {
                    int c = -1;
                    for (int h = 0; h < 156; h++)
                        if (!dotp[h][P[i]] && !dotp[h][P[j]] && !dotp[h][P[k]]) {
                            if (c >= 0) {
                                c = -1;
                                break;
                            }
                            c = h;
                        }
                    plane[i][j][k] = c;
                }
    for (int i = 0; i < 9; i++)
        for (int j = i + 1; j < 9; j++)
            for (int k = j + 1; k < 9; k++)
                for (int l = k + 1; l < 9; l++) {
                    int a = plane[j][k][l], b = plane[i][k][l], c = plane[i][j][l],
                        d = plane[i][j][k];
                    if (a < 0 || b < 0 || c < 0 || d < 0 || !dotp[a][P[i]])
                        continue;
                    for (int e = 0; e < 9; e++) {
                        int u = inv5[dotp[a][P[e]]], v = inv5[dotp[b][P[e]]],
                            w = inv5[dotp[c][P[e]]], z = inv5[dotp[d][P[e]]];
                        if (!u || !v || !w || !z)
                            continue;
                        array<Point, 4> Y;
                        int s = 0;
                        for (int f = 0; f < 9; f++)
                            if (f != i && f != j && f != k && f != l && f != e)
                                Y[s++] = {u * dotp[a][P[f]], v * dotp[b][P[f]],
                                          w * dotp[c][P[f]], z * dotp[d][P[f]]};
                        check(s == 4);
                        Point o{0, 1, 2, 3};
                        do {
                            array<int, 4> T;
                            for (int g = 0; g < 4; g++)
                                T[g] =
                                    point(Y[g][o[0]], Y[g][o[1]], Y[g][o[2]], Y[g][o[3]]);
                            seen.set(comb(T));
                        } while (next_permutation(o.begin(), o.end()));
                    }
                }
}

int ct = 0, kin[156];
void test() {
    ++ct;
    List A(4);
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 5; j++)
            A[i][j] = p[P[4 + j]][i];
    five.test(A, 4);
}
void rec(int pos, int next) {
    if (pos == 9) {
        int id = comb({P[5], P[6], P[7], P[8]});
        if (seen[id])
            return;
        mark();
        check(seen[id]);
        test();
        return;
    }
    for (int a = next; a < (pos < 5 ? pos + 1 : 156 + pos - 8); a++) {
        bool ok = true;
        for (int h = 0; h < 156; h++)
            if (kin[h] >= 4 && !dotp[h][a]) {
                ok = false;
                break;
            }
        if (!ok)
            continue;
        for (int h = 0; h < 156; h++)
            kin[h] += !dotp[h][a];
        P[pos] = a;
        rec(pos + 1, a + 1);
        for (int h = 0; h < 156; h++)
            kin[h] -= !dotp[h][a];
    }
}
void run() {
    for (int i = 0; i < 157; i++) {
        C[i][0] = 1;
        for (int j = 1; j <= min(i, 4); j++)
            C[i][j] = C[i - 1][j - 1] + C[i - 1][j];
    }
    p = {{1, 0, 0, 0}, {0, 1, 0, 0}, {0, 0, 1, 0}, {0, 0, 0, 1}, {1, 1, 1, 1}};
    for (int i = 1; i < 625; i++) {
        Point v{i % 5, i / 5 % 5, i / 25 % 5, i / 125};
        int u = inv5[*find_if(v.begin(), v.end(), [](int x) { return x; })];
        for (int &a : v)
            a = a * u % 5;
        auto r = find(p.begin(), p.end(), v);
        tab[i] = r - p.begin();
        if (r == p.end())
            p.push_back(v);
    }

    check(p.size() == 156);
    for (int i = 0; i < 156; i++)
        for (int j = 0; j < 156; j++)
            dotp[i][j] = inner_product(p[i].begin(), p[i].end(), p[j].begin(), 0) % 5;
    rec(0, 0);
    cout << 9 << " " << 5 << " " << ct << " " << 61 << endl;
}
} // namespace space

// Nine labels of rank six, with two doubled directions in the
// relation matrix. Normalize as in the earlier rank-six core test.
namespace core {
using Point = array<int, 5>;
set<Point> seen;
void test(const Point &ps) {
    Linear x = {1, 0, 0, 0, 0, 0}, y = {0, 1, 0, 0, 0, 0}, z = {0, 0, 1, 1, 1, 1};
    for (int i = 0; i < 4; i++) {
        x[i + 2] = ps[i + 1] % 5;
        y[i + 2] = ps[i + 1] / 5;
    }
    six.test({x, y, z}, 5);
}
void sample(Point p) {
    for (int a = 0; a < 5; a++)
        for (int b = 0; b < 5; b++)
            if (a + b) {
                int counts[5] = {};
                for (int v : p)
                    counts[(a * (v % 5) + b * (v / 5)) % 5]++;
                if (*max_element(counts, counts + 5) > (a * b == 0 ? 2 : 4))
                    return;
            }

    Point best = p;
    for (int t : p)
        for (int j = 1; j <= 4; j++)
            for (int k = 1; k <= 4; k++)
                for (int s = 0; s <= 1; s++) {
                    Point q = p;
                    for (auto &v : q) {
                        int a = ((v % 5) + 5 - t % 5) * j % 5,
                            b = ((v / 5) + 5 - t / 5) * k % 5;
                        v = s ? 5 * a + b : a + 5 * b;
                    }
                    sort(q.begin(), q.end());
                    best = min(q, best);
                }
    if (!seen.insert(best).second)
        return;

    test(best);
}
void recur(Point p, int i) {
    if (i == 5) {
        sample(p);
        return;
    }
    for (int a = p[i - 1]; a < 25; a++) {
        p[i] = a;
        recur(p, i + 1);
    }
}

} // namespace core
int main() {
    List A(2);
    seven(A, 0, 0);
    cout << 7 << " " << 5 << " " << sevenCount << " " << 63 << " " << 93 << endl;
    eight();
    space::run();
    core::recur(core::Point{}, 1);
    cout << 9 << " " << 6 << " " << core::seen.size() << " " << 117 << " " << 201 << endl;
}
