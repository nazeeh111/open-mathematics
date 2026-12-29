// Independent finite check for the degree-profile test in saturated-lines.tex.
// Compile with c++ -O3 -std=c++17 check_degree_profiles.cpp -o profiles.
// Input W H a b n k, one case per line. The k tiles have width b > a.
// The domain bounds below are for the fixed benchmark, not a general algorithm.
#include <algorithm>
#include <iostream>
#include <vector>

using std::max;
using std::min;
using std::vector;

struct Probe {
    int target, low, high;
};

struct List {
    int cost;
    vector<int> sums;  // prefix sums of degrees in increasing order

    bool dominates(const List& other) const {
        if (cost < other.cost) return false;
        for (size_t i = 1; i < sums.size(); ++i)
            if (sums[i] < other.sums[i]) return false;
        return true;
    }
};

struct Axis {
    int W, H, u, v, K, J, P, Q;
    vector<Probe> probes;
    vector<List> lists[2];

    Axis(int w, int h, int a, int b, int k, int l)
        : W(w), H(h), u(a), v(b), K(k), J(l), P(w/a), Q(h/b) {
        // Enumerate support intersections, including ties. A candidate
        // z/e is in the first interval when X(z/e) = P+t/e, 0 <= t <= e.
        int num = W+1, den = 1;
        for (int j = 1; j <= W/v; ++j) {
            int c = (W-v*j)/u;
            if ((P+1-c)*den < num*j) {
                num = P+1-c;
                den = j;
            }
            for (int i = 0; i < j; ++i) {
                int intercept = (W-v*i)/u;
                int z = intercept-c, e = j-i;
                int t = e*(intercept-P)+i*z;
                if (t < 0 || t > e) continue;
                bool active = true;
                for (int a = 0; a <= W/v; ++a)
                    if ((W-v*a)/u*e+a*z > P*e+t) active = false;
                if (active) probes.push_back({K*z, e-t, t});
            }
        }
        probes.push_back({K*num, 0, den});  // X = P+1
        for (int high : {0, 1}) {
            int needed = 0;
            // Bound the opposite size by total length before enumerating.
            int cap = ((P+1-high)*H-v*J)/u;
            for (Probe z : probes) {
                int a = high ? z.high : z.low;
                int b = high ? z.low : z.high;
                if (a) needed = max(needed, (z.target-b*cap+a-1)/a);
            }
            List state{0, {0}};
            extend(high, P+high, 0, J, needed, state);
        }
    }

    void extend(int high, int left, int smallest, int remain, int needed, List& state) {
        if (left*Q < remain || left*smallest > remain) return;
        if (state.cost+(left*H-remain*v)/u < needed) return;
        if (!left) {
            // Retain every undominated list. This step uses no assumption
            // on the number of distinct degrees or uniqueness at a target.
            auto& candidates = lists[high];
            for (const List& other : candidates)
                if (other.dominates(state)) return;
            auto discarded = [&](const List& other){ return state.dominates(other); };
            candidates.erase(std::remove_if(candidates.begin(), candidates.end(), discarded),
                             candidates.end());
            candidates.push_back(state);
            return;
        }
        int lo = max(smallest, remain-Q*(left-1));
        int hi = min(Q, remain/left);
        for (int d = lo; d <= hi; ++d) {
            int extra = (H-d*v)/u;
            state.cost += extra;
            state.sums.push_back(state.sums.back()+d);
            extend(high, left-1, d, remain-d, needed, state);
            state.sums.pop_back();
            state.cost -= extra;
        }
    }

    bool satisfies(int c, int e) const {
        if (c < 0 || e < 0) return false;
        for (Probe z : probes)
            if (z.low*c+z.high*e < z.target) return false;
        return true;
    }
};

bool compatible(const List& x, const List& y) {
    // Gale--Ryser in its usual descending order. Compare the sum of
    // the largest s row degrees with the truncated column degrees.
    int h = int(y.sums.size())-1;
    for (int s = 1; s <= h; ++s) {
        int limit = 0;
        for (size_t i = 1; i < x.sums.size(); ++i)
            limit += min(s, x.sums[i]-x.sums[i-1]);
        if (y.sums[h]-y.sums[h-s] > limit) return false;
    }
    return true;
}

bool passes(int W, int H, int u, int v, int K, int J) {
    if (J > (W/u)*(H/v) || K > (W/v)*(H/u)) return false;
    Axis x(W, H, u, v, K, J), y(H, W, v, u, K, J);
    for (const List& a : x.lists[0]) for (const List& b : x.lists[1]) {
        if (!x.satisfies(a.cost, b.cost)) continue;
        int best[2]{-1,-1};
        for (int j : {0, 1}) for (const List& r : y.lists[j])
            if (compatible(a, r) && compatible(b, r)) best[j] = max(best[j], r.cost);
        if (y.satisfies(best[0], best[1])) return true;
    }
    return false;
}

int main() {
    int W, H, a, b, n, k;
    while (std::cin >> W) {
        if (!(std::cin >> H >> a >> b >> n >> k) ||
            !(1 <= a && a < b && b <= min(W,H) && max(W,H) <= 320 &&
              max(W,H)/a <= 32 && 1 <= n && n <= 150 && 0 <= k && k <= n))
            return 2;
        std::cout << (passes(W,H,a,b,k,n-k) && passes(W,H,b,a,n-k,k)) << '\n';
    }
    return std::cin.eof() ? 0 : 2;
}
