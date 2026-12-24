// Generate short witnesses to impossible losses. The Python checker
// reconstructs the full family of cases and checks each witness separately.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {
constexpr int n = 9, d = 7, N = 512;
int pop(int x) { return __builtin_popcount(unsigned(x)); }
int first(int x) { return __builtin_ctz(unsigned(x)); }
void require(bool b) {
    if (!b) throw std::runtime_error("three-layer generation failed");
}
using Tests = std::bitset<N>;
using Columns = std::array<Tests,n>;
using Row = std::array<int,n>;
using Net = std::array<Row,d>;
using Path = std::string;
using Limit = std::array<Tests,9>;
using Tag = std::array<int,3>;
using Menu = std::map<Path,std::set<Tag>>;
using Label = std::pair<Path,int>;
Columns inputs, sorted;
Tests eligible[N];

void setup() {
    for (int x = 0; x < N; ++x) {
        for (int i = 0; i < n; ++i) {
            inputs[i][x] = (x >> i) & 1;
            sorted[i][x] = i >= n-pop(x);
        }
        for (int a = 0; a < N; ++a) eligible[a][x] = x && !(x & a);
    }
}

int play(int x, const Row& row) {
    for (int i = 0; i < n; ++i) {
        int j = row[i];
        if (i < j && (x >> i & 1) && !(x >> j & 1)) x ^= (1 << i) | (1 << j);
    }
    return x;
}

struct Side {
    int side, idle[d]{}, extra[d][n]{};
    Net rows;
    Columns v[d+1], fail[d];
    int phys(int i) const { return side ? i : n-1-i; }

    // Work with a lost one. For a left exterior change this means
    // simultaneous reflection and complementation.
    void prepare(const std::string& code, int right) {
        side = right;
        require(code.size() == n*d);
        v[0] = inputs;
        for (int t = 0; t < d; ++t) {
            for (int i = 0; i < n; ++i) {
                int j = code[n*t+phys(i)]-'0';
                require(0 <= j && j < n && code[n*t+j] == '0'+phys(i));
                rows[t][i] = phys(j);
            }
            for (int i = 0; i < n; ++i) {
                int j = rows[t][i];
                if (i == j) idle[t] |= 1 << i;
                if (i < j) require((v[t][i] & ~v[t][j]).any());
                v[t+1][i] = i < j ? v[t][i] & v[t][j] : v[t][i] | v[t][j];
            }
            for (int a = idle[t]; a; a &= a-1) {
                int i = first(a);
                for (int b = a & (a-1); b; b &= b-1)
                    if ((v[t][i] & ~v[t][first(b)]).none()) extra[t][i] |= b & -b;
            }
        }
        require(v[d] == sorted);
        Columns yes;
        for (int i = 0; i < n; ++i)
            yes[i] = i ? sorted[i] & ~sorted[i-1] : sorted[i];
        for (int t = d-1; t >= 0; --t) {
            Columns before = yes;
            for (int i = 0; i < n; ++i) {
                int j = rows[t][i];
                if (i == j) fail[t][i] = v[t][i] & ~yes[i];
                if (i < j) {
                    auto good = yes[i] | (yes[j] & ~v[t+1][i]);
                    before[i] = v[t][i] & good;
                    before[j] = v[t][j] & good;
                }
                for (int b = extra[t][i]; b; b &= b-1) before[first(b)] |= yes[i];
            }
            yes = before;
        }
    }

    void routes(int t, const Tests& left, int mask, Path& path,
                std::vector<Label>& found) const {
        if (left.none()) {
            found.emplace_back(path,mask);
            return;
        }
        if (t == d) return;
        routes(t+1,left,mask,path,found);
        for (int a = idle[t]; a; a &= a-1) {
            int i = first(a);
            if ((left & v[t][i]).none() || (left & fail[t][i]).any()) continue;
            path[t+1] = char('0'+phys(i));
            routes(t+1,left & ~v[t][i],mask,path,found);
            path[t+1] = '-';
        }
    }

    // For every initial word retain all reachable final weights. In
    // one layer choose any matching of unused inactive gates. Other
    // available positions can lose bits independently.
    void bounds(Limit& block, const std::vector<Path>& group) const {
        using Weights = std::array<unsigned,N>;
        Weights after{}, before{};
        for (int x = 0; x < N; ++x)
            if (x == N-(1 << (n-pop(x)))) after[x] = 1u << pop(x);
        for (int t = d-1; t >= 0; --t) {
            int reserved = 0, usable = idle[t];
            for (const auto& path : group) if (path[t+1] != '-') {
                int bit = 1 << phys(path[t+1]-'0');
                reserved |= bit;
                if (path[0]-'0' != side) usable &= ~bit;
            }
            for (int x = 0; x < N; ++x) {
                unsigned keep = 0;
                auto branch = [&](auto&& rec, int free, int y) -> void {
                    if (!free) {
                        keep |= after[y];
                        return;
                    }
                    int i = first(free), bit = 1 << i;
                    free ^= bit;
                    rec(rec,free,y);
                    if (!(y & bit)) return;
                    rec(rec,free,y ^ bit);
                    if (bit & reserved) return;
                    for (int a = extra[t][i] & free & ~reserved & ~y; a; a &= a-1) {
                        int b = a & -a;
                        rec(rec,free ^ b,y ^ bit ^ b);
                    }
                };
                branch(branch,usable,play(x,rows[t]));
                before[x] = keep;
            }
            after = before;
        }
        for (int x = 1; x < N; ++x) {
            require(after[x] >> pop(x) & 1);
            int y = 0;
            for (int a = x; a; a &= a-1) y |= 1 << phys(first(a));
            for (int k = 1; k <= pop(x); ++k) if (!(after[x] >> (pop(x)-k) & 1)) {
                for (int j = k-1; j < n; ++j) block[j].set(y);
                break;
            }
        }
    }

    void add_options(Menu& menu) const {
        std::vector<Label> found, small[n];
        Path path(d+1,'-');
        path[0] = char('0'+side);
        for (int mask = 1; mask < N; ++mask) if (pop(mask) <= 3) {
            int physical = 0;
            for (int a = mask; a; a &= a-1) physical |= 1 << phys(first(a));
            routes(0,eligible[mask],physical,path,found);
        }
        for (const auto& entry : found) {
            const Path& key = entry.first;
            int mask = entry.second;
            for (int a = mask; a; a &= a-1) {
                int bit = a & -a, others = mask ^ bit;
                if (!others) menu[key].insert({bit,bit,bit});
                else if (pop(others) == 1) {
                    menu[key].insert({bit,others,others});
                    menu[key].insert({bit,mask,0});
                } else menu[key].insert({bit,others,0});
                if (pop(mask) <= 2) small[first(bit)].emplace_back(key,others);
            }
        }
        auto merge = [&](auto&& rec, int i, int used, int ones,
                         const Path& route, int costs) -> void {
            int k = pop(used);
            if (k >= 2 && ones >= 2*k-4) menu[route].insert({used,costs,0});
            if (k == 4 || k-ones > 4-k-1) return;
            for (int j = i; j < n; ++j) for (const auto& [p,more] : small[j]) {
                auto z = route;
                bool fits = true;
                for (int a = 1; a <= d; ++a) if (p[a] != '-') {
                    if (z[a] != '-' && z[a] != p[a]) fits = false;
                    z[a] = p[a];
                }
                if (fits) rec(rec,j+1,used | (1 << j),ones+(!more),z,costs | more);
            }
        };
        merge(merge,0,0,0,path,0);
    }
};

bool compatible(const Path& a, const Path& b) {
    int last = 0, limit = d+1;
    for (int t = 1; t <= d; ++t) if (a[t] != '-' && b[t] != '-') {
        if (a[t] != b[t]) last = t;
        else {
            if (a[0] != b[0]) return false;
            limit = std::min(limit,t);
        }
    }
    if (a[0] != b[0]) return true;
    for (int t = last+1; t < limit; ++t) if (a[t] == '-' && b[t] == '-') return true;
    return false;
}

struct Trial {
    int id;
    Side sides[2];
    std::vector<Path> keys;
    std::vector<std::vector<Tag>> options;
    std::vector<std::vector<int>> origins;
    std::vector<std::vector<std::array<int,3>>> prices;
    std::vector<int> chosen;
    int load[n*d+2]{};
    std::set<int> reasons;
    Limit base[2], copy[n];

    void prepare(const std::string& code) {
        Menu menu;
        for (int sign : {0,1}) {
            sides[sign].prepare(code,sign);
            sides[sign].add_options(menu);
        }
        for (const auto& [name,tags] : menu) {
            keys.push_back(name);
            options.emplace_back(tags.begin(),tags.end());
            origins.emplace_back();
            for (auto e : tags)
                if (origins.back().empty() || origins.back().back() != e[0])
                    origins.back().push_back(e[0]);
            prices.emplace_back();
            int cost = 1;
            for (int t = 0; t < d; ++t) if (name[t+1] != '-') {
                prices.back().push_back({n*t+name[t+1]-'0',cost,1 << t});
                cost *= 2;
            }
            prices.back().push_back({n*d+name[0]-'0',cost,1 << d});
        }
    }

    void assign(int t, int covered, int once, int twice, const Limit* low, const Limit* high) {
        require(t < int(chosen.size()));
        int key = chosen[t], side = keys[key][0]-'0';
        const auto& limits = side ? *high : *low;
        int left = int(chosen.size())-t-1;
        for (auto [mask, a, b] : options[key]) {
            if ((covered & mask) || (a & twice) || (b & once)) continue;
            int count = pop(covered | mask);
            if (count+left > n || count+4*left < n) continue;
            const auto& tests = eligible[mask | a];
            auto failure = limits[0] & tests;
            if (failure.any()) {
                int x = 1, k = 0;
                while (!failure[x]) ++x;
                while (!base[side][k][x]) ++k;
                require(k < pop(x));
                reasons.insert((k+1)*1024+side*512+x);
                continue;
            }
            // After the new exposure every applicable bound decreases by one.
            for (int k = 0; k < left; ++k)
                copy[t][k] = limits[k] | (limits[k+1] & tests);
            assign(t+1,covered | mask,once | a,twice | b | (a & once),
                   side ? low : &copy[t],side ? &copy[t] : high);
        }
    }

    void close() {
        std::vector<Path> group;
        for (int i : chosen) group.push_back(keys[i]);
        auto saved = chosen;
        std::stable_sort(chosen.begin(),chosen.end(),[&](int i,int j){
            return options[i].size() < options[j].size();
        });
        reasons.clear();
        for (int side : {0,1}) {
            base[side] = Limit{};
            for (auto& s : group) if (s[0]-'0' == side) {
                sides[side].bounds(base[side],group);
                break;
            }
        }
        assign(0,0,0,0,&base[0],&base[1]);
        std::cout << id;
        for (auto& key : group) std::cout << " " << key;
        std::cout << " /";
        for (int x : reasons) std::cout << " " << x;
        std::cout << '\n';
        chosen = saved;
    }

    void visit(const std::vector<int>& candidates, const std::vector<int>& covered) {
        for (int i : candidates) {
            bool ok = true;
            for (auto [slot,cost,room] : prices[i])
                if (load[slot]+cost > room) ok = false;
            if (!ok) continue;
            Tests seen;
            std::vector<int> partial;
            for (int a : origins[i]) for (int x : covered)
                if (!(x & a) && !seen[x | a]) {
                    seen.set(x | a);
                    if ((x | a) != N-1) partial.push_back(x | a);
                }
            chosen.push_back(i);
            if (seen[N-1]) close();
            if (!partial.empty()) {
                std::vector<int> remaining;
                for (int j : candidates) if (j >= i && compatible(keys[i],keys[j]))
                    remaining.push_back(j);
                for (auto [s,c,k] : prices[i]) load[s] += c;
                visit(remaining,partial);
                for (auto [s,c,k] : prices[i]) load[s] -= c;
            }
            chosen.pop_back();
        }
    }
};
}

int main() try {
    setup();
    int count = 0;
    std::string code;
    while (std::cin >> code) {
        Trial q;
        q.id = count++;
        q.prepare(code);
        std::vector<int> all;
        for (int k = 0; k < int(q.keys.size()); ++k) all.push_back(k);
        q.visit(all,{0});
    }
    require(std::cin.eof() && std::cout.good() && count == 7836);
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
