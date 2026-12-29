// All pairs of triangulated sides of a path, up to interchange.
// Compile with any C++17 compiler. No files or optional libraries.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using Mask = std::uint64_t;
using Face = std::array<int, 3>;
struct Polygon {
    Mask chords = 0;
    std::vector<Face> triangles;
};
void check(bool b) {
    if (!b) throw std::runtime_error("certificate mismatch");
}
Mask bit(int k) {
    check(0 <= k && k < 64);
    return Mask{1} << k;
}
int first(Mask m) {
    check(m != 0);
    int k = 0;
    while ((m & 1) == 0) { m >>= 1; ++k; }
    return k;
}
int edge_index(int u, int v) {
    check(0 <= u && u < v);
    check(v < 12);
    const int i = v * (v - 1) / 2 + u;
    check(i < 64);
    return i;
}
// The extra last vertex completes a side to a polygon. Discard its triangles.
std::vector<Polygon> generate(int a, int b, int m) {
    if (a + 1 == b) return {Polygon{}};
    std::vector<Polygon> result;
    for (int i = a + 1; i < b; ++i) {
        const auto left = generate(a, i, m), right = generate(i, b, m);
        for (const auto& l : left) for (const auto& r : right) {
            Polygon t = l;
            t.chords |= r.chords;
            t.triangles.insert(t.triangles.end(), r.triangles.begin(), r.triangles.end());
            if (b <= m) {
                t.triangles.push_back({a, i, b});
                t.chords |= bit(edge_index(a, b));
            }
            result.push_back(t);
        }
    }
    return result;
}
struct Search {
    int m, count;
    std::array<Mask, 64> owners{}, forward{}, adj{};
    std::vector<int> path;
    bool dfs(int x, int target, Mask left) const {
        if (left == bit(target)) return (adj[x] & left) != 0;
        const Mask options = adj[x] & left & ~bit(target);
        // A nonterminal neighbor needing x must immediately follow x.
        for (Mask r = options; r; r &= r - 1) {
            const int y = first(r);
            const Mask onward = adj[y] & left;
            if (!onward || !(onward & (onward - 1)))
                return dfs(y, target, left ^ bit(y));
        }
        for (Mask r = options; r; r &= r - 1) {
            const int y = first(r);
            if (dfs(y, target, left ^ bit(y))) return true;
        }
        return false;
    }
    void link(int u, int v) {
        check(u != v);
        adj[u] |= bit(v);
        adj[v] |= bit(u);
    }
    bool trace() {
        const int first_axis = count;
        const int last_axis = count + int(path.size()) - 2;
        if (first_axis == last_axis) return count == 0;
        adj.fill(0);
        Mask used = 0;
        for (int i = 1; i < int(path.size()); ++i) {
            const int x = count + i - 1;
            const int e = edge_index(path[i-1], path[i]);
            used |= bit(e);
            if (i > 1) link(x-1, x);
            for (Mask r = owners[e]; r; r &= r - 1) link(x, first(r));
        }
        for (int e = 0; e < m*(m+1)/2; ++e) {
            const Mask r = owners[e];
            if (r && (r & (r-1)) && !(used & bit(e)))
                link(first(r), first(r & (r-1)));
        }
        const Mask all = bit(last_axis+1)-1;
        return dfs(first_axis, last_axis, all ^ bit(first_axis));
    }
    bool paths(int i) {
        if (i == m) return trace();
        for (Mask r = forward[i]; r; r &= r-1) {
            int j = first(r);
            path.push_back(j);
            const bool good = paths(j);
            path.pop_back();
            if (good) return true;
        }
        return false;
    }
    explicit Search(int n, const std::vector<Face>& t) : m(n), count(int(t.size())) {
        for (int j = 0; j < m; ++j) forward[j] |= bit(j+1);
        for (int j = 0; j < count; ++j) {
            const auto [u,v,w] = t[j];
            forward[u] |= bit(w);
            for (int e : {edge_index(u,v), edge_index(v,w), edge_index(u,w)}) {
                const Mask r = owners[e];
                check(!(r & (r-1)));
                owners[e] |= bit(j);
            }
        }
        path = {0};
    }
};
} // namespace

int main() try {
    const long long totals[] = {0, 1, 2, 8, 50, 387, 3372, 31796, 317654};
    const long long unchanged[] = {0, 1, 2, 6, 35, 262, 2317, 22305, 227706};
    std::cout << "length pairs full shortened\n";
    for (int m = 1; m <= 8; ++m) {
        const auto sides = generate(0, m+1, m);
        long long all = 0, full = 0;
        for (std::size_t i = 0; i < sides.size(); ++i) {
            for (std::size_t j = i; j < sides.size(); ++j) {
                const auto& a = sides[i];
                const auto& b = sides[j];
                if (a.chords & b.chords) continue;
                std::vector<Face> t = a.triangles;
                t.insert(t.end(), b.triangles.begin(), b.triangles.end());
                Search test(m, t);
                check(test.paths(0));
                for (int k = 1; k <= m; ++k) test.path.push_back(k);
                if (test.trace()) ++full;
                ++all;
            }
        }
        std::cout << m << ' ' << all << ' ' << full << ' ' << all-full << std::endl;
        check(all == totals[m] && full == unchanged[m]);
    }
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
