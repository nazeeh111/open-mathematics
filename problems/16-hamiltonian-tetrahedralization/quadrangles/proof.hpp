// Verify the alternative-apex decision trees without using the path
// solver, its edge numbering, or any of its bounds on search effort.
#pragma once
#include "map.hpp"

namespace disks {
using Surface = vector<Sites>; // a list of unordered triangles
struct Proof {
    int apex;
    vector<int> path;
    vector<Sites> branch;
    vector<Proof> child;
};

struct Verify {
    const Surface &tri;
    int n, root;
    Bits full;
    Sites adj[limit] = {};
    Sites banned[limit] = {};
    Bits at[limit] = {};
    int nodes = 0;

    Verify(const Surface &t, int order, int p)
        : tri(t), n(order), root(p), full(bit(t.size()) - 1) {
        require((int) t.size() == 2 * n - 4 && p >= 0 && p < n, "expanded sphere");
        for (int i = 0; i < (int) t.size(); ++i) {
            Sites f = t[i];
            require(popcount(f) == 3 && f < site(n), "triangle range");
            for (Sites set = f; set;) {
                int v = take(set);
                adj[v] |= f ^ site(v);
                at[v] |= bit(i);
                // The opposite edge in a triangle at p must survive.
                if (v != p && (f & site(p))) banned[v] |= f ^ site(v) ^ site(p);
            }
        }
        for (int v = 0; v < n; ++v) {
            require(popcount(adj[v]) >= 4 && popcount(at[v]) == popcount(adj[v]),
                    "vertex degree");
            for (Sites old = adj[v]; old;) {
                require(popcount(at[v] & at[take(old)]) == 2, "edge cofaces");
            }
        }
    }

    // erased records the diagonals chosen on this branch, kept the
    // candidates already ruled out as earlier choices on an ancestor.
    void check(const Proof &pf, const array<Sites, limit> &erased = {},
               array<Sites, limit> kept = {}) {
        ++nodes;
        require(pf.apex >= 0 && pf.apex < n, "apex");
        Bits closed = at[pf.apex];
        Bits todo = closed;
        while (todo) {
            int i = take(todo);
            for (Sites set = tri[i]; set;) {
                int x = take(set);
                for (Sites others = set & erased[x]; others;) {
                    Bits extra = (at[x] & at[take(others)]) & ~closed;
                    todo |= extra;
                    closed |= extra;
                }
            }
        }
        Bits left = full ^ closed;
        Sites last = 0;
        require(!pf.path.empty(), "empty path");
        for (int i : pf.path) {
            require(i >= 0 && i < (int) tri.size() && (left & bit(i)), "path coverage");
            if (last) require(popcount(last & tri[i]) == 2, "path adjacency");
            left ^= bit(i);
            last = tri[i];
        }
        require(!left, "unvisited triangle");

        // Recompute the entire set of possible first changes. A geometric
        // completion either keeps this traversal, or makes one of them.
        array<Sites, limit> boundary{};
        int choices = 0;
        for (int u = 0; u < n; ++u) {
            require(popcount(adj[u] & ~erased[u]) >= 4, "overdrawn vertex");
            if (popcount(adj[u] & ~erased[u]) == 4) continue;
            Sites test = adj[u] & ~erased[u] & ~kept[u] & ~banned[u];
            test &= ~(site(u + 1) - 1);
            while (test) {
                int v = take(test);
                if (popcount(adj[v] & ~erased[v]) <= 4) continue;
                if (popcount(at[u] & at[v] & closed) != 1) continue;
                boundary[u] |= site(v);
                ++choices;
            }
        }
        require((int) pf.branch.size() == choices && pf.child.size() == pf.branch.size(),
                "missing first change");
        for (int i = 0; i < choices; ++i) {
            Sites e = pf.branch[i];
            require(popcount(e) == 2 && e < site(n), "branch edge");
            int u = take(e), v = take(e);
            require(boundary[u] & site(v), "incorrect or repeated change");
            boundary[u] ^= site(v);
            auto del = erased;
            del[u] |= site(v);
            del[v] |= site(u);
            check(pf.child[i], del, kept);
            kept[u] |= site(v);
            kept[v] |= site(u);
        }
    }
};
} // namespace disks
