#include "norm.h"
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
Grid<10, 4, 3> G;
int ct, got[157], fail = 0, kin[156];
void test() {
    ++ct;
    vector<V> A(4, V(10));
    for (int j = 0; j < 4; j++)
        A[j][6 + j] = 1;
    for (int j = 0; j < 5; j++)
        for (int k = 0; k < 4; k++)
            A[k][j] = p[P[j + 4]][k];
    int tr = 0, rank = 0;
    for (int z = 0; z < 156; z++) {
        if (find(P, P + 9, z) != P + 9)
            continue;
        bool skip = false;
        for (int h = 0; h < 156; h++)
            if (kin[h] == 6 && !dotp[h][z]) {
                skip = true;
                break;
            }
        if (skip)
            continue;
        for (int i = 0; i < 4; i++)
            A[i][5] = p[z][i];
        ++tr;
        rank = max(rank, G.getRank(A, 56));
        if (rank == 56) {
            got[tr]++;
            break;
        }
    }
    if (rank != 56) {
        fail++;
        cerr << "rank " << rank << " tries " << tr << " ";
        for (int i = 0; i < 9; i++)
            cerr << P[i] << " ";
        cerr << endl;
        throw logic_error("failed");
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
    G.prepare();
    rec(0, 0);
    ensure(ct == 4382 && got[1] == 4379 && got[2] == 1 && got[3] == 2);
    cout << ct << " " << got[1] << " " << got[2] << " " << got[3] << " " << fail << endl;
}
