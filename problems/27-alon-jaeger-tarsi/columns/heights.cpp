#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <string>
#include <stdexcept>
using namespace std;
using A = array<int, 10>;
using V = array<int, 3>;
using R = array<int, 7>;
int x[10], w[10], dot[31][31], inv[5] = {0, 1, 3, 2, 4};
vector<V> pts{{1, 0, 0}, {0, 1, 0}, {0, 0, 1}, {1, 1, 1}};
int nr, vis, ctr[8], pr[8];
R piv[7];
// Coefficients on the seven free heights, up to a common scalar,
// by summing the first variation on the projective plane.
// A zero factor can contribute if it occurs exactly once.
void row(const A &e) {
    R r{};
    for (int y = 0; y < 31; y++) {
        int z = -1, prod = 1;
        for (int i = 0; i < 10 && prod; i++) {
            if (!e[i])
                continue;
            int d = dot[x[i]][y];
            if (d == 0) {
                if (e[i] > 1 || z >= 0 || i < 3)
                    prod = 0;
                else
                    z = i;
            } else
                for (int k = 0; k < e[i]; k++)
                    prod = prod * d % 5;
        }
        if (!prod)
            continue;
        if (z >= 0)
            r[z - 3] += prod;
        else
            for (int j = 3; j < 10; j++)
                r[j - 3] += e[j] * prod * inv[dot[x[j]][y]];
    }
    for (int j = 0; j < 7; j++) {
        int a = r[j] % 5;
        if (a == 0)
            continue;
        if (!piv[j][j]) {
            for (int h = j; h < 7; h++)
                piv[j][h] = r[h] % 5 * inv[a] % 5;
            nr++;
            return;
        }
        for (int h = j; h < 7; h++)
            r[h] += (5 - a) * piv[j][h];
    }
}
// Spend m units of unused list capacity in nondecreasing index order.
void exps(A &e, int m, int i = 0) {
    if (nr == 7)
        return;
    if (!m) {
        row(e);
        return;
    }
    for (int j = i; j < 10 && nr < 7; j++)
        if (e[j]) {
            --e[j];
            exps(e, m - 1, j);
            ++e[j];
        }
}
void complete() {
    ++vis;
    nr = 0;
    fill(piv, piv + 7, R{});
    A e;
    for (int i = 0; i < 10; i++)
        e[i] = 4 - w[i];
    exps(e, 1);
    pr[nr]++;
    for (int j = 9; j >= 0 && nr < 7; j--)
        if (w[j] == 3) {
            e[j] += 2;
            exps(e, 3);
            e[j] -= 2;
        }
    ctr[nr]++;
    if (nr != 7)
        throw logic_error("rank deficiency");
}
int lines[31][6], counts[31]{}, sums[31]{};
bool valid(int i, int j) {
    for (int y : lines[j]) {
        if (counts[y] == 2 && sums[y] + w[i] < 7)
            return false;
        if (counts[y] == 3 && sums[y] + w[i] < 11)
            return false;
    }
    return true;
}
// The first four points form a frame. Sort only the points of
// equal weight added after the frame.
void rec(int i) {
    if (i == 10) {
        complete();
        return;
    }
    int lo = i < 4 ? i : (i > 4 && w[i] == w[i - 1] ? x[i - 1] + 1 : 4);
    for (int j = lo; j < (i < 4 ? i + 1 : 31); j++)
        if (find(x, x + i, j) == x + i && valid(i, j)) {
            x[i] = j;
            for (int y : lines[j]) {
                counts[y]++;
                sums[y] += w[i];
            }
            rec(i + 1);
            for (int y : lines[j]) {
                counts[y]--;
                sums[y] -= w[i];
            }
        }
}
int main() {
    for (int a = 1; a < 125; a++) {
        V p = {a % 5, a / 5 % 5, a / 25};
        if (*find_if(p.begin(), p.end(), [](int t) { return t != 0; }) == 1 &&
            find(pts.begin(), pts.end(), p) == pts.end())
            pts.push_back(p);
    }
    for (int i = 0; i < 31; i++) {
        int n = 0;
        for (int j = 0; j < 31; j++) {
            for (int t = 0; t < 3; t++)
                dot[i][j] += pts[i][t] * pts[j][t];
            if (!(dot[i][j] %= 5))
                lines[i][n++] = j;
        }
    }
    for (string s : {"1133333333", "1223333333", "2222333333"}) {

        vis = 0;
        fill(pr, pr + 8, 0);
        fill(ctr, ctr + 8, 0);
        for (int i = 0; i < 10; i++)
            w[i] = s[i] - '0';
        rec(0);
        cout << s << " " << vis;
        for (int j = 4; j < 8; j++)
            cout << " " << pr[j];
        cout << " " << ctr[7] << endl;
    }
}
