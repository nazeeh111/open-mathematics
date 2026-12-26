// Three affine groups, using the quadratic normalization from critical/planes.cpp.
// Compile with c++ -std=c++17 -O3. No external input.
// Only exact operations in F5 and bounded integer counts are used.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <map>
#include <tuple>

#include <vector>

namespace {
using std::array;
using std::vector;
using Vec = array<int, 4>;
using Set = vector<int>;
constexpr int n = 156, lines = 806;
constexpr int inv[] = {0, 1, 3, 2, 4};
void require(bool b) {
    if (!b)
        throw std::logic_error("failed check");
}
int pack(Vec v) { return v[0] + 5 * v[1] + 25 * v[2] + 125 * v[3]; }
Vec digits(int i) { return {i % 5, i / 5 % 5, i / 25 % 5, i / 125}; }
vector<Vec> v;
int indexOf[625];
int point(Vec u) {
    for (int a : u)
        if (a) {
            for (int &b : u)
                b = b * inv[a] % 5;
            int i = indexOf[pack(u)];
            require(v[i] == u);
            return i;
        }
    throw std::logic_error("zero vector");
}
int basis[4], fourth;
int dot[n][n], normal[n][n][n], line[n][n];
Set planesAt[n], linesAt[n], onLine[lines];
int first[n], support[n], factor[n][n];
array<int, 2> axes[n][n];

// The normal is -1 precisely for dependent triples (first two distinct).
void geometry() {
    for (int a = 1; a < 625; ++a) {
        Vec u = digits(a);
        if (*std::find_if(u.begin(), u.end(), [](int x) { return x != 0; }) == 1) {
            indexOf[a] = int(v.size());
            v.push_back(u);
        }
    }
    require(v.size() == n);
    for (int i = 0; i < 4; ++i) {
        Vec u{};
        u[i] = 1;
        basis[i] = point(u);
    }
    fourth = point({1, 1, 1, 0});
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            for (int k = 0; k < 4; ++k)
                dot[i][j] += v[i][k] * v[j][k];
            dot[i][j] %= 5;
            if (!dot[i][j])
                planesAt[i].push_back(j);
        }
    int count = 0;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < i; ++j) {
            Set common, points;
            for (int h : planesAt[i])
                if (!dot[j][h])
                    common.push_back(h);
            require(common.size() == 6);
            for (int k = 0; k < n; ++k) {
                int h = -1;
                for (int a : common)
                    if (!dot[k][a]) {
                        if (h >= 0) {
                            h = -1;
                            break;
                        }
                        h = a;
                    }
                normal[i][j][k] = normal[j][i][k] = h;
                if (h < 0)
                    points.push_back(k);
            }
            require(points.size() == 6);
            if (points[0] == j && points[1] == i) {
                require(count < lines);
                onLine[count] = points;
                for (int a : points) {
                    linesAt[a].push_back(count);
                    for (int b : points)
                        line[a][b] = count;
                }
                ++count;
            }
            // Choose a basis for the two-space modulo i,j.
            int a = -1, b = -1;
            for (int u : basis)
                if (normal[i][j][u] >= 0) {
                    if (a < 0)
                        a = u;
                    else if (normal[i][j][u] != normal[i][j][a]) {
                        b = u;
                        break;
                    }
                }
            require(a >= 0 && b >= 0);
            axes[i][j] = axes[j][i] = {a, b};
        }
    require(count == lines);
    for (int i = 0; i < n; ++i) {
        require(planesAt[i].size() == 31 && linesAt[i].size() == 31);
        support[i] = 4 - int(std::count(v[i].begin(), v[i].end(), 0));
        while (!v[i][first[i]])
            ++first[i];
        if (support[i] != 3)
            continue;
        auto [a, b] = axes[i][basis[first[i]]];
        for (int h : planesAt[i])
            factor[i][h] = dot[a][h] * dot[b][h] % 5;
    }
}

// The first four points of S are the coordinate basis. The fifth is
// (1,1,1,0). Its surviving coefficient is normalized to 1 (column 0).
// A new equation is reduced from its last variable towards the constant.
constexpr int width = 220; // at most 12 + 3*binom(12,2) columns
using Row = array<std::uint8_t, width>;
Row table[width];
bool used[width];
bool insert(Row &r, int columns) {
    for (int i = columns - 1; i > 0; --i)
        if (r[i]) {
            Row &s = table[i];
            if (!used[i]) {
                int a = inv[r[i]];
                for (int j = 0; j < i; ++j)
                    s[j] = a * r[j] % 5;
                used[i] = true;
                return true;
            }
            int a = 5 - r[i];
            for (int j = 0; j < i; ++j)
                r[j] = (r[j] + a * s[j]) % 5;
        }
    return r[0] == 0;
}

// A record stores masks on the 31 projective directions in the dual of T.
// The first is forced on each other group, the second is what this one supplies.
using Mask = std::uint32_t;
using Record = std::pair<Mask, Mask>;
using Family = std::array<std::array<std::set<Record>, 2>, 7>;
Family cases[2][32];
int affine[125], packDiff[125][125], normals[125];
int weights[156], planeWeight[156], lineWeight[806];
long long visits[7], systems[7], assigned[7], bound[7];
Set chosen;

void change(int x, int s) {
    weights[x] += s;
    for (int h : planesAt[x])
        planeWeight[h] += s;
    for (int l : linesAt[x])
        lineWeight[l] += s;
}
bool addable(int x) {
    for (int h : planesAt[x])
        if (planeWeight[h] >= 6)
            return false;
    for (int l : linesAt[x])
        if (lineWeight[l] >= 3)
            return false;
    return true;
}

struct Area {
    Row r;
    int h, f;
};
struct Choice {
    int repeat, weight;
    Mask permitted;
    int maxPlane, maxLine;
};
void report(const Set &S, int col[16][16], int columns, const Set &group, int extra) {
    int m = int(S.size()), d = int(group.size());
    bool doubledT = extra < 31 && weights[extra] == 2;
    vector<Choice> choices;
    Mask permitted = 0;
    for (int h = 0; h < 31; h++) {
        unsigned seen = 0;
        for (int x : group) {
            Vec a = digits(x);
            int u = 0;
            for (int i = 0; i < 3; i++)
                u += a[i] * v[h][i];
            seen |= 1u << (u % 5);
        }
        if (__builtin_popcount(seen) <= 2)
            permitted |= 1u << h;
    }
    for (int a = -1; a < d; a++) {
        if (a >= 0 && (d == 6 || doubledT || !addable(affine[group[a]])))
            continue;
        int u = a < 0 ? -1 : affine[group[a]];
        if (u >= 0)
            change(u, 1);
        int plane = *std::max_element(planeWeight, planeWeight + n);
        int line = *std::max_element(lineWeight, lineWeight + lines);
        choices.push_back({u, d + (a >= 0), permitted, plane, line});
        if (u >= 0)
            change(u, -1);
    }
    // For each quadrangle in a plane other than T compute its residue,
    // as a linear form in the still-free coefficients of the cochain.
    vector<Area> areas;
    for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++)
            for (int k = j + 1; k < m; k++)
                for (int l = k + 1; l < m; l++) {
                    int h = normal[S[i]][S[j]][S[k]];
                    if (h < 0 || dot[S[l]][h] || h == basis[3])
                        continue;
                    int Q[] = {S[i], S[j], S[k], S[l]}, num[] = {i, j, k, l};
                    if (normal[Q[0]][Q[1]][Q[3]] < 0 || normal[Q[0]][Q[2]][Q[3]] < 0 ||
                        normal[Q[1]][Q[2]][Q[3]] < 0)
                        continue;
                    int invcoeff[4] = {1};
                    // The coefficient of the projection of the first unused vertex
                    // has sign (-1)^(a+b+1) for the ordered edge a,b.
                    // lambda triples, normalized to lambda_0=1
                    for (int a = 1; a <= 3; a++) {
                        int b = 1 + a % 3, c = 1 + (a + 1) % 3;
                        for (int x : planesAt[Q[b]])
                            if (!dot[Q[c]][x] && dot[Q[a]][x]) {
                                invcoeff[a] = (5 - dot[Q[a]][x]) * inv[dot[Q[0]][x]] % 5;
                                break;
                            }
                        require(invcoeff[a]);
                    }
                    for (int a = 0; a < 4; a++) {
                        int n0 = 0;
                        for (int q = 0; q < 4; q++)
                            n0 += inv[invcoeff[q]] * v[Q[q]][a];
                        require(n0 % 5 == 0);
                    }
                    int out = basis[first[h]];
                    Row r = {};
                    for (int a = 0; a < 4; a++)
                        for (int b = a + 1; b < 4; b++) {
                            int c = 0;
                            while (c == a || c == b)
                                ++c;
                            int x = normal[Q[a]][Q[b]][out];
                            require(x >= 0 && dot[Q[c]][x]);
                            int mul = ((a + b) % 2 ? 1 : 4) * invcoeff[c] *
                                      inv[dot[Q[c]][x]] % 5;
                            if (num[b] < 4)
                                continue;
                            int nd = col[num[a]][num[b]];
                            if (nd < 0)
                                continue;
                            // Evaluate the polar at two covectors x,h. The omitted scale
                            // 1/h(out) is the same on every edge of this quadrangle.
                            auto [z, y] = axes[Q[a]][Q[b]];
                            int q =
                                (dot[z][x] * dot[y][h] + dot[z][h] * dot[y][x]) * mul % 5;
                            if (num[a] < 4)
                                r[nd] = q;
                            else {
                                r[nd] = 2 * dot[z][x] * dot[z][h] * mul % 5;
                                r[nd + 1] = q;
                                r[nd + 2] = 2 * dot[y][x] * dot[y][h] * mul % 5;
                            }
                        }
                    for (int k = columns - 1; k > 0; k--)
                        if (used[k] && r[k]) {
                            int t = 5 - r[k];
                            r[k] = 0;
                            for (int j = 0; j < k; j++)
                                r[j] = (r[j] + table[k][j] * t) % 5;
                        }
                    if (std::any_of(r.begin(), r.begin() + columns,
                                    [](int a) { return a != 0; })) {
                        int f = point({v[h][0], v[h][1], v[h][2], 0});
                        require(f < 31);
                        areas.push_back({r, h, f});
                    }
                }
    Set indices;
    for (int a = 1; a < columns; a++)
        if (!used[a] && std::any_of(areas.begin(), areas.end(),
                                    [&](const auto &u) { return u.r[a]; }))
            indices.push_back(a);

    require(indices.size() <= 7);
    int all = 1;
    for (unsigned i = 0; i < indices.size(); i++)
        all *= 5;
    for (int a = 0; a < all; a++) {
        Set need;
        Mask mask = 0;
        for (auto &u : areas) {
            int c = u.r[0], y = a;
            for (int z : indices) {
                c += u.r[z] * (y % 5);
                y /= 5;
            }
            if (c % 5) {
                mask |= 1u << u.f;
                if (std::find(need.begin(), need.end(), u.h) == need.end())
                    need.push_back(u.h);
            }
        }
        // The original four points have nonzero residue. If their plane
        // has weight five, the previous test excludes any with weight four.
        for (auto ch : choices) {
            int x = ch.repeat;
            for (int N = 17; N <= 18; ++N) {
                if (extra < 31 && N == 17)
                    continue;
                if (ch.maxPlane > N - 12 || ch.maxLine > N - 15 || ch.weight > N - 12)
                    continue;
                bool ok = true;
                for (int h : need) {
                    int q = planeWeight[h] + (x >= 0 && !dot[h][x]);
                    if (q > N - 13 || (extra < 31 && q != 5))
                        ok = false;
                }
                if (!ok)
                    continue;
                cases[N - 17][extra][ch.weight][x >= 0].insert({mask, ch.permitted});
                ++assigned[d];
            }
        }
    }
}
bool extends(const Set &S, const Set &args, int extra, bool record) {
    int m = int(S.size()), columns = 0, col[16][16];
    require(m >= 5 && m <= 16 && S[4] == fourth);
    for (int j = 4; j < m; ++j) {
        for (int i = 0; i < 4; ++i)
            col[i][j] = -1;
        int b = S[j];
        if (support[b] == 3)
            col[first[b]][j] = columns++;
        for (int i = 4; i < j; ++i) {
            col[i][j] = columns;
            columns += 3;
        }
    }
    require(columns > 0 && columns <= width);
    std::fill(used, used + columns, false);
    Row r;
    // Triples with at most one nonbasis point hold by normalization.
    for (int k = 5; k < m; ++k)
        for (int j = 4; j < k; ++j)
            for (int i = 0; i < j; ++i) {
                int test = normal[S[i]][S[j]][S[k]];
                // For a collinear triple the equation holds on every plane on the line.
                for (int h : planesAt[S[i]])
                    if ((test >= 0 && test == h) || (test < 0 && !dot[S[j]][h])) {
                        std::fill_n(r.begin(), columns, 0);
                        auto edge = [&](int a, int b, int sign) {
                            int c = col[a][b];
                            if (c < 0)
                                return;
                            if (a < 4)
                                r[c] = sign * factor[S[b]][h] % 5;
                            else {
                                auto [x, y] = axes[S[a]][S[b]];
                                int p = dot[x][h], q = dot[y][h];
                                r[c] = sign * p * p % 5;
                                r[c + 1] = sign * p * q % 5;
                                r[c + 2] = sign * q * q % 5;
                            }
                        };
                        edge(i, j, 1);
                        edge(i, k, 4);
                        edge(j, k, 1);
                        if (!insert(r, columns))
                            return false;
                    }
            }
    if (record)
        report(S, col, columns, args, extra);
    return true;
}

void extend(Set &group, int start, int d) {
    int m = int(group.size());
    ++visits[m];
    if (!extends(chosen, group, 31, true))
        return;
    ++systems[m];
    // An additional point of T may coincide with a point of the frame.
    for (int e = 0; e < 31; e++)
        if (addable(e)) {
            change(e, 1);
            bool fresh = weights[e] == 1;
            if (fresh)
                chosen.push_back(e);
            if (extends(chosen, group, e, true))
                ++bound[m];
            if (fresh)
                chosen.pop_back();
            change(e, -1);
        }
    if (m == 6)
        return;
    for (int a = start; a < 125; ++a) {
        int y = affine[a];
        if (weights[y] || !addable(y))
            continue;
        bool good = true;
        for (int x : group)
            if (packDiff[a][x] < d)
                good = false;
        if (!good)
            continue;
        group.push_back(a);
        chosen.push_back(y);
        change(y, 1);
        extend(group, a + 1, d);
        change(y, -1);
        group.pop_back();
        chosen.pop_back();
    }
}

bool compatible(Record a, Record b) {
    return !(a.first & ~b.second) && !(b.first & ~a.second);
}
void triples(int N, int e) {
    const auto &f = cases[N - 17][e];
    require(f[6][0].empty() && f[6][1].empty());
    int total = N - (e == 31 ? 4 : 5);
    bool doubled = e < 31 && weights[e];
    long long number = 0, pairs = 0;
    for (auto &g : f)
        for (auto &l : g)
            number += l.size();
    for (int a = 2; a <= 6; a++)
        for (int b = 2; b <= a; b++) {
            int c = total - a - b;
            if (c < 2 || c > b || b + c < 8)
                continue;
            for (int u = 0; u <= 1; u++)
                for (int w = 0; w <= 1; w++)
                    for (int t = 0; t <= 1; t++) {
                        if (u + w + t + doubled > 1)
                            continue;
                        using Bucket = std::set<Record>;
                        std::array<const Bucket *, 3> bags = {&f[a][u], &f[b][w],
                                                              &f[c][t]};
                        std::stable_sort(bags.begin(), bags.end(),
                                  [](auto p, auto q) { return p->size() < q->size(); });
                        if (bags[0]->empty())
                            continue;
                        for (auto x : *bags[0]) {
                            vector<Record> keep;
                            for (auto y : *bags[1])
                                if (compatible(x, y))
                                    keep.push_back(y);
                            pairs += keep.size();
                            if (keep.empty())
                                continue;
                            for (auto z : *bags[2])
                                if (compatible(x, z))
                                    for (auto y : keep)
                                        require(!compatible(y, z));
                        }
                    }
        }
    std::cout << N << " " << e << " " << number << " " << pairs << " 0" << std::endl;
}
} // namespace

int main() {
    geometry();
    for (int i = 0; i < 125; i++)
        affine[i] = point(digits(i + 125));
    for (int i = 0; i < 156; i++)
        require(bool(i < 31) == bool(!v[i][3]));
    for (int i = 1; i < 125; i++)
        normals[i] = pack(v[point(digits(i))]);
    for (int i = 0; i < 125; i++)
        for (int j = 0; j < 125; j++) {
            Vec a = digits(i), b = digits(j);
            for (int k = 0; k < 3; k++)
                a[k] = (a[k] + 5 - b[k]) % 5;
            packDiff[i][j] = normals[pack(a)];
        }
    chosen = {basis[0], basis[1], basis[2], basis[3], fourth};
    for (int x : chosen)
        change(x, 1);
    // Translate the first pair to 0,d where d is the smallest normalized difference.
    for (int i = 1; i < 125; i++)
        if (normals[i] == i) {
            Set group = {0, i};
            int y = affine[i];
            chosen.push_back(y);
            change(y, 1);
            extend(group, 1, i);
            change(y, -1);
            chosen.pop_back();
        }
    for (int j = 2; j <= 6; j++)
        std::cout << j << " " << visits[j] << " " << systems[j] << " " << bound[j] << " "
                  << assigned[j] << std::endl;
    triples(17, 31);
    triples(18, 31);
    for (int e = 0; e < 31; e++)
        triples(18, e);
}
