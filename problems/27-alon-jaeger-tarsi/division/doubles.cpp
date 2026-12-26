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

#include <bitset>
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
        ensure(x[i] >= 5);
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
                        ensure(s == 4);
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
int ct = 0, ranks[6], counts[4], kin[156];
void test() {
    ct++;
    // Keep Z as the tenth column. Its exponent is three in the linear tests.
    Rank R(5);
    for (int i = 0; i < 9; i++) {
        V row(5);
        for (int x = 0; x < 156; x++) {
            int v[9], val = 1, zeros = 0;
            for (int j = 0; j < 9; j++) {
                v[j] = dotp[P[j]][x];
                zeros += !v[j];
                if (v[j])
                    val = val * v[j] * (j == i ? 1 : v[j]) % 5;
            }
            if (!zeros) {
                for (int j = 4; j < 9; j++)
                    row[j - 4] += val * (j == i ? 1 : 2) * inv5[v[j]];
            } else if (zeros == 1 && !v[i] && i >= 4)
                row[i - 4] += val;
        }
        R.insert(row);
    }
    ranks[R.rank]++;
    if (R.rank == 5)
        return;
    int pow = 1;
    for (int i = 0; i < 5 - R.rank; i++)
        pow *= 5;
    for (int s = 1; s < pow; s++) {
        int h[10] = {}, w = s;
        bool canon = true, first = true;
        for (int j = 0; j < 5; j++)
            if (R.pivot[j].empty()) {
                if (first && w % 5) {
                    canon = w % 5 == 1;
                    first = false;
                }
                h[j + 4] = w % 5;
                w /= 5;
            } else {
                for (int k = 0; k < j; k++)
                    h[j + 4] += h[k + 4] * R.pivot[j][k];
                h[j + 4] = (5 - h[j + 4] % 5) % 5;
            }
        if (!canon)
            continue;
        counts[0]++;
        h[9] = 1;
        // Further tests from nonzero exponent changes among all ten positions.
        int sum[10][10] = {};
        for (int x = 0; x < 625; x++) {
            int y[10], val = 1;
            for (int j = 0; j < 9; j++) {
                int u = h[j], z = x;
                for (int k = 0; k < 4; k++) {
                    u += p[P[j]][k] * (z % 5);
                    z /= 5;
                }
                y[j] = u % 5;
                if (!y[j]) {
                    val = 0;
                    break;
                }
                val = val * y[j] * y[j] % 5;
            }
            if (!val)
                continue;
            y[9] = 1;
            for (int i = 0; i < 10; i++)
                for (int j = 0; j < 10; j++)
                    sum[i][j] += val * y[i] * inv5[y[j]];
        }
        if (sum[0][0] % 5)
            continue;
        counts[1]++;
        bool pass = true;
        for (int j = 0; j < 10; j++) {
            ensure(sum[9][j] % 5 == 0);
            for (int i = 0; i < 10; i++)
                if (sum[i][j] % 5)
                    pass = false;
        }
        if (!pass)
            continue;
        counts[2]++;
        // Check the planes and line constraints on the lifted columns.
        bool ok = true;
        for (int mask = 1; mask < 1024; mask++) {
            int size = __builtin_popcount(mask);
            if (size != 3 && size != 5 && size != 8)
                continue;
            Rank A(5);
            for (int i = 0; i < 10; i++)
                if (mask >> i & 1) {
                    V v(5);
                    if (i < 9)
                        copy(p[P[i]].begin(), p[P[i]].end(), v.begin());
                    v[4] = h[i];
                    A.insert(v);
                }
            if (A.rank < (size == 3 ? 3 : size == 5 ? 4 : 5)) {
                ok = false;
                break;
            }
        }
        if (!ok)
            continue;
        counts[3]++;
        // Prescribe columns i,j to receive extra exponents, lowering
        // two distinct exponents. Every position still occurs.
        bool good[10][10] = {};
        for (int a = 0; a < 10; ++a)
            for (int b = 0; b < a; ++b) {
                int Q[10][10] = {};
                for (int x = 0; x < 625; ++x) {
                    int y[10], val = 1;
                    for (int j = 0; j < 9; ++j) {
                        int u = h[j], z = x;
                        for (int k = 0; k < 4; ++k) {
                            u += p[P[j]][k] * (z % 5);
                            z /= 5;
                        }
                        y[j] = u % 5;
                        if (!y[j]) {
                            val = 0;
                            break;
                        }
                        val = val * y[j] * y[j] % 5;
                    }
                    if (!val)
                        continue;
                    y[9] = 1;
                    val = val * inv5[y[a]] * inv5[y[b]] % 5;
                    for (int i = 0; i < 10; ++i)
                        for (int j = 0; j < i; ++j)
                            Q[i][j] += val * y[i] * y[j];
                }
                for (int i = 0; i < 10; ++i)
                    for (int j = 0; j < i; ++j)
                        if (Q[i][j] % 5)
                            good[i][j] = true;
            }
        for (int i = 0; i < 10; ++i)
            for (int j = 0; j < i; ++j)
                ensure(good[i][j]);
    }
}
// sizes counts selected PAIRS on each line. Three pairs on an
// incident line prevent adding a fourth point.
int line[156][156], sizes[810];
void rec(int pos, int next) {
    if (pos == 9) {
        int id = comb({P[5], P[6], P[7], P[8]});
        if (seen[id])
            return;
        mark();
        ensure(seen[id]);
        test();
        return;
    }
    for (int a = next; a < (pos < 5 ? pos + 1 : 156 + pos - 8); a++) {
        bool ok = true;
        for (int i = 0; i < pos; i++)
            if (sizes[line[a][P[i]]] >= 3) {
                ok = false;
                break;
            }
        if (!ok)
            continue;
        for (int h = 0; h < 156; h++)
            if (kin[h] >= 6 && !dotp[h][a]) {
                ok = false;
                break;
            }
        if (!ok)
            continue;
        for (int i = 0; i < pos; i++)
            sizes[line[a][P[i]]]++;
        for (int h = 0; h < 156; h++)
            kin[h] += !dotp[h][a];
        P[pos] = a;
        rec(pos + 1, a + 1);
        for (int i = 0; i < pos; i++)
            sizes[line[a][P[i]]]--;
        for (int h = 0; h < 156; h++)
            kin[h] -= !dotp[h][a];
    }
}
int main() {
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
    int linecount = 0;
    for (int i = 0; i < 156; i++)
        for (int j = 0; j < 156; j++) {
            dotp[i][j] = inner_product(p[i].begin(), p[i].end(), p[j].begin(), 0) % 5;
            if (i < j && !line[i][j]) {
                int g[] = {i, j, 0, 0, 0, 0};
                for (int t = 1; t <= 4; t++) {
                    Point q = p[i];
                    for (int a = 0; a < 4; a++)
                        q[a] += t * p[j][a];
                    g[t + 1] = point(q[0], q[1], q[2], q[3]);
                }
                linecount++;
                for (int a : g)
                    for (int b : g)
                        if (a != b)
                            line[a][b] = linecount;
            }
        }
    ensure(linecount == 806);
    rec(0, 0);
    ensure(ct == 4382);
    P[0] = 0;
    P[1] = 1;
    P[2] = 2;
    P[3] = point(1, 0, 0, 1);
    P[4] = point(1, 0, 0, 2);
    P[5] = point(0, 1, 0, 1);
    P[6] = point(0, 1, 0, 2);
    P[7] = point(0, 0, 1, 1);
    P[8] = point(0, 0, 1, 2);
    test();
    ensure(counts[3] == 8);
    cout << "stats " << ct;
    for (auto i : ranks)
        cout << " " << i;
    for (auto i : counts)
        cout << " " << i;
    cout << endl;
}
