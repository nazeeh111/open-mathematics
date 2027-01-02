// Visibility directions for the 14-point configuration. C++17, no external data.
// The search needs only the consecutive contacts to be directed.
#ifdef NDEBUG
#error Use the checker with assertions enabled
#endif

#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

namespace {
using namespace std;
using Z = int64_t;
using Vec = array<Z, 4>;  // Cartesian coordinates, then homogeneous coordinate.

#ifndef AXIAL_LENGTH
#define AXIAL_LENGTH 5
#endif
constexpr int axis = AXIAL_LENGTH;
static_assert(axis==3 || axis==5);
constexpr int n = 14;
constexpr int subsets = 1 << n;
constexpr int triples = 364;
constexpr int cells = 878;
using Pool = bitset<cells>;

Vec sites[n];
Vec plane[subsets];
int numberOf[subsets];
int triple[triples];
Pool owners[triples];
Pool compatible[cells];
bool boundary[triples];
Z volume;

struct Cell {
    int vertices;
    Z size;
    int facet[4];
    Vec inward[4];
    vector<int> next[4];
};
Cell cell[cells];

Z dot(Vec a, Vec b) {
    return inner_product(a.begin(), a.end(), b.begin(), Z(0));
}

Vec primitive(Vec p) {
    Z common = 0;
    for (Z x : p) common = gcd(common, x);
    assert(common);
    for (Z &x : p) x /= common;
    return p;
}

Vec equation(int mask) {
    int a[3], count = 0;
    for (int i = 0; i < n; ++i) if (mask >> i & 1) a[count++] = i;
    assert(count == 3);
    Vec p = sites[a[0]], u = sites[a[1]], v = sites[a[2]], h{};
    for (int k = 0; k < 3; ++k) {
        u[k] -= p[k];
        v[k] -= p[k];
    }
    for (int k = 0; k < 3; ++k) {
        int i = (k+1) % 3, j = (k+2) % 3;
        h[k] = u[i]*v[j] - u[j]*v[i];
    }
    h[3] = -dot(h, p);
    return h;
}

Z minor(int mask) {
    int i = __builtin_ctz(mask);
    return dot(plane[mask ^ (1 << i)], sites[i]);
}

void geometry() {
    for (int i = 0; i < 6; ++i) {
        sites[i][i/2] = (i % 2 ? axis : -axis);
        sites[i][3] = 1;
    }
    for (int i = 6; i < n; ++i) {
        for (int k = 0; k < 3; ++k) sites[i][k] = ((i-6) >> (2-k) & 1) ? 2 : -2;
        sites[i][3] = 1;
    }
    int nt = 0, hull = 0, vertices = 0;
    for (int f = 0; f < subsets; ++f) if (__builtin_popcount(f) == 3) {
        int j = nt++;
        triple[j] = f;
        numberOf[f] = j;
        plane[f] = equation(f);
        bool low = false, high = false;
        int coplanar = 0;
        for (Vec p : sites) {
            Z d = dot(plane[f], p);
            low |= d < 0;
            high |= d > 0;
            coplanar += (d == 0);
        }
        if (!low || !high) {
            assert(coplanar == 3);
            boundary[j] = true;
            volume += abs(plane[f][3]);
            vertices |= f;
            ++hull;
        }
    }
    assert(nt == triples && vertices == subsets-1 && hull == 24 && volume == (axis==5 ? 1200 : 576));
    int nc = 0;
    for (int t = 0; t < subsets; ++t) if (__builtin_popcount(t) == 4 && minor(t)) {
        int j = nc++;
        assert(j < cells);
        Cell &c = cell[j];
        c.vertices = t;
        c.size = abs(minor(t));
        assert(c.size >= (axis==5 ? 20 : 9));
        int k = 0;
        for (int i = 0; i < n; ++i) if (t >> i & 1) {
            int f = t ^ (1 << i);
            c.facet[k] = numberOf[f];
            owners[c.facet[k]].set(j);
            Vec a = plane[f];
            if (dot(a, sites[i]) < 0) for (Z &x : a) x = -x;
            c.inward[k++] = primitive(a);
        }
    }
    assert(nc == cells);
}

// Each nonzero cofactor vector of a 4 by 5 homogeneous matrix gives
// an affine dependence. Zero coefficients are omitted. A coplanar
// four-point circuit is detected by adjoining a point off its plane.
void conflicts() {
    set<array<int,2>> signs;
    for (int m = 0; m < subsets; ++m) if (__builtin_popcount(m) == 5) {
        Vec sum{};
        int x = 0, y = 0, sign = 1;
        for (int i = 0; i < n; ++i) if (m >> i & 1) {
            Z z = sign * minor(m ^ (1 << i));
            sign = -sign;
            for (int k = 0; k < 4; ++k) sum[k] += z * sites[i][k];
            if (z > 0) x |= 1 << i;
            if (z < 0) y |= 1 << i;
        }
        assert(sum == Vec{});
        if (x > y) swap(x, y);
        if (x) signs.insert({x, y});
    }
    assert(signs.size() == 1039);
    for (int i = 0; i < cells; ++i) compatible[i].set().reset(i);
    for (auto [l,r] : signs) {
        Pool a, b;
        for (int i = 0; i < cells; ++i) {
            if ((cell[i].vertices & l) == l) a.set(i);
            if ((cell[i].vertices & r) == r) b.set(i);
        }
        for (int i = 0; i < cells; ++i) {
            if (a[i]) compatible[i] &= ~b;
            if (b[i]) compatible[i] &= ~a;
        }
    }
    for (int i = 0; i < cells; ++i) for (int k = 0; k < 4; ++k) {
        int f = cell[i].facet[k];
        for (int j = 0; j < cells; ++j)
            if (compatible[i][j] && owners[f][j]) cell[i].next[k].push_back(j);
        assert(boundary[f] == cell[i].next[k].empty());
    }
    cout << "Hull triangles 24, sixfold volume " << volume << ", cells " << cells
         << ", signed circuits " << signs.size() << endl;
}

// Work in x > y > z > 0, w > 0 and take closures of full-dimensional
// cones. The first four supporting forms are x-y, y-z, z and w.
struct Ray {
    Vec p;
    uint64_t tight;
};

struct Cone {
    vector<Ray> rays = {{{1,0,0,0},14}, {{1,1,0,0},13},
                        {{1,1,1,0},11}, {{0,0,0,1},7}};
    int count = 4;

    Vec point(bool parallel) const {
        Vec p{};
        for (const auto &r : rays) if (!parallel || !r.p[3]) {
            for (int k = 0; k < 4; ++k) p[k] += r.p[k];
        }
        return p;
    }

    bool cut(Vec a) {
        // Every retained primitive ray is bounded by the 3-by-3 minors
        // of three supporting rows. These explicit checks bound all
        // products and differences below by signed 64-bit quantities.
        for (auto x : a) assert(abs(x) <= 125);
        vector<int> pos, neg, zero;
        vector<Z> value;
        for (int i = 0; i < int(rays.size()); ++i) {
            Z d = dot(a, rays[i].p);
            value.push_back(d);
            (d > 0 ? pos : d < 0 ? neg : zero).push_back(i);
        }
        if (pos.empty()) return false;
        if (neg.empty()) return true;
        assert(count < 64);
        uint64_t bit = uint64_t(1) << count++;
        vector<Ray> out;
        for (int i : pos) out.push_back(rays[i]);
        for (int i : zero) out.push_back({rays[i].p, rays[i].tight | bit});
        // Every two-dimensional face lies on at least two common
        // supporting planes. A crossing produces one new extreme ray.
        for (int i : pos) for (int j : neg) {
            auto shared = rays[i].tight & rays[j].tight;
            if (__builtin_popcountll(shared) < 2) continue;
            Vec p;
            for (int k = 0; k < 4; ++k)
                p[k] = value[i]*rays[j].p[k] - value[j]*rays[i].p[k];
            p = primitive(p);
            for (Z x : p) assert(0 <= x && x <= 6*125*125*125);
            assert(dot(a, p) == 0);
            out.push_back({p, shared | bit});
        }
        assert(!out.empty());
        rays.swap(out);
        return true;
    }
};

void subdivide(vector<Cone> &parts, bool useHull) {
    set<Vec> seen;
    for (int j = 0; j < triples; ++j) {
        if (boundary[j] != useHull) continue;
        Vec a = primitive(plane[triple[j]]);
        if (!seen.insert(a).second) continue;
        Vec b = a;
        for (Z &x : b) x = -x;
        seen.insert(b);
        const auto last = parts.size();
        for (size_t i = 0; i < last; ++i) {
            bool pos = false, neg = false;
            for (const auto &r : parts[i].rays) {
                Z h = dot(a, r.p);
                pos |= h > 0;
                neg |= h < 0;
            }
            if (!pos || !neg) continue;
            Cone other = parts[i];
            bool yes = parts[i].cut(a) && other.cut(b);
            assert(yes);
            parts.push_back(std::move(other));
        }
    }
}

bool generic(Vec p) {
    if (p[0] <= p[1] || p[1] <= p[2] || p[2] <= 0) return false;
    for (int f : triple) if (!dot(plane[f], p)) return false;
    return true;
}

void splitCounts(vector<Cone> parts) {
    subdivide(parts, true);
    int inside = 0, parallel = 0;
    for (const auto &cone : parts) {
        Vec p = cone.point(false);
        assert(p[3] > 0 && generic(p));
        bool in = true;
        for (int j = 0; j < triples; ++j) if (boundary[j]) {
            Vec a = plane[triple[j]];
            if ((a[3] > 0) != (dot(a, p) > 0)) in = false;
        }
        inside += in;
        parallel += generic(cone.point(true));
    }
    cout << "Interior, exterior, parallel " << inside << " "
         << parts.size() - inside << " " << parallel << endl;
    if (axis==5) assert(inside == 965 && parts.size() == 5961 && parallel == 75);
    else assert(inside == 926 && parts.size() == 5286 && parallel == 68);
}

// Only non-hull planes matter for consecutive steps.
constexpr int directions = axis==5 ? 3530 : 3289;
constexpr int words = (directions+63)/64;

struct Mask {
    uint64_t bits[words];
    int first, end;
};
Mask permitted[cells][4];

void prepare() {
    vector<Cone> parts(1);
    subdivide(parts, false);
    cout << "Internal-plane chambers " << parts.size() << endl;
    assert(parts.size() == directions);
    for (int i = 0; i < directions; ++i) {
        Vec p = parts[i].point(false);
        assert(p[3] > 0);
        for (int t = 0; t < cells; ++t) for (int k = 0; k < 4; ++k) {
            if (boundary[cell[t].facet[k]]) continue;
            Z d = dot(p, cell[t].inward[k]);
            assert(d);
            if (d > 0) permitted[t][k].bits[i/64] |= uint64_t(1) << (i%64);
        }
    }
    for (auto &row : permitted) for (Mask &m : row) {
        m.first = 0;
        m.end = words;
        while (m.first < m.end && !m.bits[m.first]) ++m.first;
        while (m.first < m.end && !m.bits[m.end-1]) --m.end;
    }
    splitCounts(parts);
}

// Entries outside [first,end) represent zero words and are never read.
bool intersect(const Mask &a, const Mask &b, Mask &r) {
    int lo = max(a.first, b.first), hi = min(a.end, b.end);
    while (lo < hi && !(a.bits[lo] & b.bits[lo])) ++lo;
    if (lo >= hi) return false;
    while (!(a.bits[hi-1] & b.bits[hi-1])) --hi;
    r.first = lo;
    r.end = hi;
    for (int i = lo; i < hi; ++i) r.bits[i] = a.bits[i] & b.bits[i];
    return true;
}

array<Z,64> counts, highest;
array<int,64> path;
Z total;
bool visit(int depth, int t, const Mask &view, const Pool &remaining, Z left) {
    assert(depth < int(counts.size()));
    ++counts[depth];
    left -= cell[t].size;
    assert(left >= 0);
    highest[depth] = max(highest[depth], volume - left);
    path[depth]=cell[t].vertices;
    if (left==(axis==5 ? 25 : 12)) {
        cout << "Order";
        for (int i=1; i<=depth; ++i) cout << ' ' << path[i];
        cout << endl;
    }
    if (!left) {
        cout << "Unexpected complete path. Masks in reverse order." << endl;
        return true;
    }
    Pool pool = remaining & compatible[t];
    for (int k = 0; k < 4; ++k) {
        if ((pool & owners[cell[t].facet[k]]).none()) continue;
        Mask mask;
        if (!intersect(view, permitted[t][k], mask)) continue;
        for (int u : cell[t].next[k])
            if (pool[u] && visit(depth+1, u, mask, pool, left)) {
                cout << cell[u].vertices << " ";
                return true;
            }
    }
    return false;
}
} // namespace

int main() {
    geometry();
    conflicts();
    prepare();
    Mask all;
    fill(all.bits, all.bits+words, ~uint64_t(0));
    all.first = 0;
    all.end = words;
    Pool unused;
    unused.set();
    for (int i = 0; i < cells; ++i) {
        if (visit(1, i, all, unused, volume)) {
            cout << cell[i].vertices << endl;
            return 1;
        }
    }
    for (int i = 1; i < int(counts.size()) && counts[i]; ++i) {
        cout << i << " " << counts[i] << " " << highest[i] << endl;
        total += counts[i];
    }
    assert(*max_element(highest.begin(), highest.end()) == (axis==5 ? 1175 : 564));
    assert(total == (axis==5 ? 226312825 : 265575242) && counts[25] > 0 && counts[26] == 0);
    cout << "All prefixes " << total << ", no path reaching volume " << volume << endl;
}
