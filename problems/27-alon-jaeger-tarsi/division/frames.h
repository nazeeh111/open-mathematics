// Plane orbit enumeration adapted from polar/shapes.h.
#include <algorithm>
#include <array>
#include <stdexcept>
#include <numeric>
#include <vector>
#include <bitset>
namespace enumerate {
using namespace std;
void require(bool x) {
    if (!x)
        throw logic_error("plane enumeration");
}

using V = array<int, 3>;

int inv[] = {0, 1, 3, 2, 4};
int dot(V x, V y) { return inner_product(x.begin(), x.end(), y.begin(), 0) % 5; }
V norm(V x) {
    int h = inv[*find_if(x.begin(), x.end(), [](int a) { return a != 0; })];
    for (int &a : x)
        a = a * h % 5;
    return x;
}
vector<V> P;
int indexof(V x) { return find(P.begin(), P.end(), norm(x)) - P.begin(); }
vector<int> incident[31];

int w[31], m[31], picked[15];

int D, N, B, smallest, low;
bool avail(int p, int a) {
    if (a + w[p] > N - B)
        return false;
    for (int h : incident[p])
        if (m[h] + a > N - D)
            return false;
    return true;
}
void add(int p, int a) {
    w[p] += a;
    for (int h : incident[p])
        m[h] += a;
}

using Mask = unsigned int;
using Map = array<int, 31>;
// Four fixed indices 0,1,6,9 can be omitted from every support.
bitset<(1u << 27)> seen;
unsigned slot(Mask m) {
    require((m & 579) == 579);
    return ((m >> 2) & 15u) | (((m >> 7) & 3u) << 4) | ((m >> 10) << 6);
}
vector<Map> aut;

long long reps[16][16];
vector<array<int, 15>> shapes[16];
int prod[31][31][31], tab[125], normal[31][31];
// Apply the unique projectivity taking each ordered quadrangle
// of this support to the standard frame. Retain the stabilizer.
void canon(int size, Mask root) {
    aut.clear();
    for (int aa = 0; aa < size; ++aa)
        for (int bb = 0; bb < size; ++bb)
            if (aa != bb)
                for (int cc = 0; cc < size; ++cc)
                    if (cc != aa && cc != bb) {
                        int a = picked[aa], b = picked[bb], c = picked[cc];
                        if (!prod[a][b][c])
                            continue;
                        // rows of a transform are forms vanishing at two labels
                        int l = normal[b][c], r = normal[a][c], u = normal[a][b];
                        for (int dd = 0; dd < size; ++dd) {
                            int d = picked[dd];
                            int X = inv[dot(P[l], P[d])], Y = inv[dot(P[r], P[d])],
                                Z = inv[dot(P[u], P[d])];
                            if (!X || !Y || !Z)
                                continue;
                            Mask m = 0;
                            Map t = {};
                            for (int h = 0; h < size; h++) {
                                int p = picked[h],
                                    v = tab[X * dot(P[p], P[l]) % 5 +
                                            5 * (Y * dot(P[p], P[r]) % 5) +
                                            25 * (Z * dot(P[p], P[u]) % 5)];
                                m |= 1u << v;
                                t[p] = v;
                            }
                            seen.set(slot(m));
                            if (m == root)
                                aut.push_back(t);
                        }
                    }
    require(aut.size());
}
// a,b are the sets of points of multiplicity at least 2,3.
void weights(int size, int k, int start, Mask a = 0, Mask b = 0) {
    if (k == N) {
        for (auto &f : aut) {
            Mask x = 0, y = 0;
            for (int i = 0; i < size; i++) {
                int p = picked[i];
                if (w[p] > 1)
                    x |= 1u << f[p];
                if (w[p] > 2)
                    y |= 1u << f[p];
            }
            if (x < a || (x == a && y < b))
                return;
        }
        ++reps[N][size];
        array<int, 15> word{};
        int t = 0;
        for (int i = 0; i < size; i++)
            for (int j = 0; j < w[picked[i]]; j++)
                word[t++] = picked[i];
        require(t == N);
        shapes[N].push_back(word);
        return;
    }
    for (int j = start; j < size; j++)
        if (avail(picked[j], 1)) {
            int i = picked[j];
            add(i, 1);
            weights(size, k + 1, j, a | (1u << i), b | (w[i] > 2 ? 1u << i : 0));
            add(i, -1);
        }
}

void weighted(int size, int lo, int hi) {
    Mask mask = 0;
    for (int i = 0; i < size; i++)
        mask |= 1u << picked[i];
    if (seen.test(slot(mask)))
        return;
    canon(size, mask);

    for (N = lo; N <= hi; N++)
        if (size <= N && *max_element(m, m + 31) <= N - D)
            weights(size, size, 0);
    N = hi;
}
void shortLists(int start, int size) {
    if (size >= smallest)
        weighted(size, low, N);
    if (size == N)
        return;
    for (int p = start; p < 31; p++)
        if (!w[p] && avail(p, 1)) {
            add(p, 1);
            picked[size] = p;
            shortLists(p + 1, size + 1);
            add(p, -1);
        }
}
// One invocation per executable. The largest support bound
// also bounds partial supports at the smaller length.
void run(int firstSize, int from, int to, int distance, int pencil) {
    smallest = firstSize;
    low = from;
    N = to;
    D = distance;
    B = pencil;
    V fr[] = {{1, 0, 0}, {0, 1, 0}, {0, 0, 1}, {4, 4, 4}};
    for (int i = 1; i < 125; i++) {
        V v = {i % 5, i / 5 % 5, i / 25};
        if (norm(v) == v)
            P.push_back(v);
    }
    for (int h = 0; h < 31; h++)
        for (int p = 0; p < 31; p++)
            if (!dot(P[h], P[p]))
                incident[p].push_back(h);
    for (int x = 1; x < 125; x++)
        tab[x] = indexof({x % 5, x / 5 % 5, x / 25});
    for (int i = 0; i < 31; ++i)
        for (int j = 0; j < 31; ++j)
            if (i != j) {
                for (int h : incident[i])
                    if (!dot(P[h], P[j])) {
                        for (int k = 0; k < 31; k++)
                            prod[i][j][k] = dot(P[h], P[k]);
                        normal[i][j] = h;
                    }
            }
    for (int i = 0; i < 4; i++) {
        picked[i] = indexof(fr[i]);
        add(picked[i], 1);
    }

    shortLists(0, 4);
}
} // namespace enumerate
