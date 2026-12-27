// Exact five-layer completion and a deterministic replay of local exclusions.
// Each input line is "n number_of_rows" followed by that many matching codes.
// A..R denote the partners of wires 0..17. A fixed point is an idle wire.
// Use --solve to branch if the local tests leave choices.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using std::vector;
using std::string;
using Bits = std::uint64_t;
using Column = vector<Bits>;
constexpr int max_n = 18;
using Matching = std::array<int, max_n>;

void check(bool b) {
    if (!b) throw std::runtime_error("invalid problem or inconsistent reconstruction");
}
int bit(int i) { return 1 << i; }
int ones(int x) {
    int k = 0;
    for (; x; x &= x-1) ++k;
    return k;
}
int first(int x) {
    check(x != 0);
    int i = 0;
    while (!(x & bit(i))) ++i;
    return i;
}
bool adjacent(int mask) { return (mask & (mask << 1)) != 0; }

Matching identity() {
    Matching u;
    std::iota(u.begin(), u.end(), 0);
    return u;
}
Matching read(const string& s, int n) {
    check(int(s.size()) == n);
    auto r = identity();
    for (int i = 0; i < n; ++i) {
        r[i] = s[i]-'A';
        check(0 <= r[i] && r[i] < n);
    }
    for (int i = 0; i < n; ++i) check(r[r[i]] == i);
    return r;
}
int play(int x, const Matching& row, int n) {
    for (int i = 0; i < n; ++i) {
        int j = row[i];
        if (i < j && (x & bit(i)) && !(x & bit(j))) x ^= bit(i) | bit(j);
    }
    return x;
}

struct Slice {
    int k;
    Bits mask;
};

// A column stores 64 cut words at a time, starting a fresh chunk at each
// new level. The interval of ranks is [lo+1, hi+1] in one-based notation.
struct Signal {
    int lo, hi;
    Column col;
    int variation() const { return bit(hi+1)-bit(lo+1); }
};
struct Source {
    // Position after B, B mate and A mate at that position. The two
    // outputs of a B gate have reciprocal indices in this table.
    int i, b, a, other;
    Signal value;
};
struct Option {
    int take, skip, request;
};
struct Record {
    int a, b; // source indices for the two inputs of C, equal on an idle
    int take, skip;
    int left, right;
};

struct Board {
    // Partial matchings. Unassigned slots differ from explicit idles.
    Matching a, b;
    Board() { a.fill(-1); b.fill(-1); }
    static bool put(Matching& r, int i, int j) {
        if ((r[i] >= 0 && r[i] != j) || (r[j] >= 0 && r[j] != i)) return false;
        r[i] = j;
        r[j] = i;
        return true;
    }
    bool insist(const vector<Source>& sources, int id) {
        const auto& u = sources[id];
        return put(b, u.i, u.b) && put(a, u.i, u.a) &&
               put(a, u.b, sources[u.other].a);
    }
};

struct Endings {
    int n;
    vector<int> cut;
    vector<Slice> chunks;
    int begin[max_n+1]{};
    Signal input[max_n];
    vector<Source> sources;
    vector<int> at[max_n];
    int contexts = 0;
    std::map<std::pair<int, Column>, int> names;
    vector<Record> records;
    vector<int> keep, counts;
    string verdict;
    int cause = 0;
    Matching answer[5];
    std::uint64_t nodes = 0;

    static bool addable(int x, const vector<bool>& present, int n) {
        for (int i = 0; i < n; ++i) {
            int u = x ^ bit(i);
            if (!(x & bit(i)) || !present[u]) continue;
            for (int j = 0; j < n; ++j) {
                if (!(x & bit(j)) && present[x | bit(j)] && present[u | bit(j)])
                    return true;
            }
        }
        return false;
    }

    // In a common test the first row is shared, the remaining codes
    // are alternative second rows. Grow from the anchors inside the
    // intersection of the corresponding two-layer images.
    Endings(int w, const vector<Matching>& prefix, bool common) : n(w) {
        const int size = bit(n);
        vector<bool> seen(size);
        vector<int> groups[max_n+1];
        if (common) {
            check(prefix.size() >= 2);
            vector<bool> shared(size, true);
            for (int t = 1; t < int(prefix.size()); ++t) {
                vector<bool> possible(size);
                for (int x = 0; x < size; ++x) {
                    int y = play(x, prefix[0], n);
                    possible[play(y, prefix[t], n)] = true;
                }
                for (int x = 0; x < size; ++x)
                    if (!possible[x]) shared[x] = false;
            }
            for (int k = 0; k <= n; ++k) {
                check(shared[size-bit(k)]);
                seen[size-bit(k)] = true;
            }
            bool changed = true;
            while (changed) {
                changed = false;
                for (int x = size-1; x >= 0; --x) {
                    if (shared[x] && !seen[x] && addable(x, seen, n))
                        seen[x] = changed = true;
                }
            }
        } else {
            for (int x = 0; x < size; ++x) {
                int y = x;
                for (const auto& row : prefix) y = play(y, row, n);
                seen[y] = true;
            }
        }
        for (int y = 0; y < size; ++y) {
            if (!seen[y]) continue;
            cut.push_back(y);
            groups[n-ones(y)].push_back(y);
        }
        for (int i = 0; i < n; ++i) input[i] = {i, i, {}};
        for (int k = 1; k < n; ++k) {
            begin[k] = int(chunks.size());
            const auto& group = groups[k];
            check(seen[size-bit(k)]);
            for (int off = 0; off < int(group.size()); off += 64) {
                int length = std::min(64, int(group.size())-off);
                Bits mask = length == 64 ? ~Bits(0) : (Bits(1) << length) - 1;
                chunks.push_back({k, mask});
                for (int i = 0; i < n; ++i) {
                    Bits bits = 0;
                    for (int p = 0; p < length; ++p)
                        if (group[off+p] & bit(i)) bits |= Bits(1) << p;
                    push(input[i], i, k, bits, mask);
                }
            }
        }
        begin[n] = int(chunks.size());
    }
    static void push(Signal& u, int i, int k, Bits x, Bits mask) {
        u.col.push_back(x);
        if (x != (i >= k ? mask : 0)) {
            u.lo = std::min(u.lo, k-1);
            u.hi = std::max(u.hi, k);
        }
    }
    bool compare(int i, int j, const Signal& a, const Signal& b,
                 Signal& x, Signal& y, int width) const {
        bool active = false;
        x = {i, i, {}};
        y = {j, j, {}};
        for (int t = 0; t < int(chunks.size()); ++t) {
            auto [k, mask] = chunks[t];
            Bits u = a.col[t], v = b.col[t];
            active |= (u & ~v) != 0;
            push(x, i, k, u & v, mask);
            push(y, j, k, u | v, mask);
            if (x.hi-x.lo >= width || y.hi-y.lo >= width) return false;
        }
        return active;
    }

    void antecedents() {
        Signal one[max_n][max_n];
        vector<int> choices[max_n];
        for (int i = 0; i < n; ++i) {
            one[i][i] = input[i];
            choices[i].push_back(i);
            for (int j = i+1; j < n; ++j)
                if (compare(i, j, input[i], input[j], one[i][j], one[j][i], n)) {
                    choices[i].push_back(j);
                    choices[j].push_back(i);
                }
        }
        for (int i = 0; i < n; ++i) for (int a : choices[i]) {
            const auto& u = one[i][a];
            if (u.hi-u.lo < 8) {
                int p = int(sources.size());
                at[i].push_back(p);
                sources.push_back({i, i, a, p, u});
                ++contexts;
            }
            for (int j = i+1; j < n; ++j) for (int b : choices[j]) {
                if (a == j || b == i || a == b) continue;
                Signal x, y;
                if (!compare(i, j, u, one[j][b], x, y, 8)) continue;
                int p = int(sources.size());
                at[i].push_back(p);
                at[j].push_back(p+1);
                sources.push_back({i, j, a, p+1, std::move(x)});
                sources.push_back({j, i, b, p, std::move(y)});
                ++contexts;
            }
        }
    }

    int request(int i, int k, const Signal& s) {
        Column diff;
        bool changed = false;
        for (int t = begin[k]; t < begin[k+1]; ++t) {
            Bits d = s.col[t] ^ (i >= k ? chunks[t].mask : 0);
            changed |= d != 0;
            diff.push_back(d);
        }
        check(changed);
        int val = int(names.size()) + 1;
        int id = names.emplace(std::make_pair(k, std::move(diff)), val).first->second;
        return i < k ? id : -id;
    }

    vector<Option> alternatives(int i, const Signal& s) {
        vector<Option> out;
        int levels = s.variation();
        if (!adjacent(levels)) out.push_back({levels, 0, 0});
        for (int m = levels; m; m &= m-1) {
            int k = first(m), take = levels ^ bit(k);
            if (!adjacent(take)) out.push_back({take, bit(k), request(i, k, s)});
        }
        return out;
    }

    void emit(int a, int b, const Signal& x, const Signal& y) {
        auto left = alternatives(sources[a].i, x);
        auto right = a == b ? vector<Option>{{0, 0, 0}} : alternatives(sources[b].i, y);
        for (auto u : left) for (auto v : right) {
            int take = u.take | v.take, skip = u.skip | v.skip;
            if ((take & skip) || adjacent(take)) continue;
            if (u.request && std::abs(u.request) == std::abs(v.request)) continue;
            records.push_back({a, b, take, skip, u.request, v.request});
        }
    }

    void generate() {
        antecedents();
        for (int i = 0; i < n; ++i) for (int a : at[i]) {
            const auto& u = sources[a].value;
            if (u.hi-u.lo < 4) emit(a, a, u, u);
            for (int j = i+1; j < n && j-i <= 7; ++j) for (int b : at[j]) {
                if (sources[a].b == j) continue;
                const auto& v = sources[b].value;
                const int l = std::min(u.lo, v.lo), r = std::max(u.hi, v.hi);
                if (u.hi <= v.lo || r-l >= 8 || i-l >= 4 || r-j >= 4) continue;
                // A quick test of just the first chunk at a critical level.
                // Every bit is checked by compare when this succeeds.
                if (l+4 <= r) {
                    int p = begin[l+4], q = begin[r-3];
                    if ((u.col[p] & v.col[p]) ||
                        (chunks[q].mask & ~(u.col[q] | v.col[q]))) continue;
                }
                Board book;
                if (!book.insist(sources, a) || !book.insist(sources, b)) continue;
                Signal x, y;
                if (compare(i, j, u, v, x, y, 4)) emit(a, b, x, y);
            }
        }
        keep.resize(records.size());
        std::iota(keep.begin(), keep.end(), 0);
    }

    // Positive and negative requests are stored in separate consecutive slots.
    static int slot(int code) {
        return 2*std::abs(code) + (code < 0 ? 1 : 0);
    }
    void reduce() {
        while (true) {
            counts.push_back(int(keep.size()));
            int amask[max_n]{}, yes[max_n], no[max_n];
            std::fill_n(yes, n, bit(n)-2);
            std::fill_n(no, n, bit(n)-2);
            vector<bool> present(sources.size()), signs(2*names.size()+2);
            signs[0] = true;
            for (int p : keep) {
                const auto& r = records[p];
                for (int t : {r.a, r.b}) {
                    present[t] = true;
                    auto& u = sources[t];
                    amask[u.i] |= bit(u.a);
                    yes[u.i] &= r.take;
                    no[u.i] &= r.skip;
                }
                signs[slot(r.left)] = signs[slot(r.right)] = true;
            }
            int take = 0, skip = 0;
            for (int i = 0; i < n; ++i) {
                if (!amask[i]) {
                    verdict = "wire";
                    cause = i+1;
                    return;
                }
                take |= yes[i];
                skip |= no[i];
            }
            skip |= (take << 1) | (take >> 1);
            if (take & skip) {
                verdict = "boundary";
                cause = first(take & skip);
                return;
            }
            auto supported = [&](int id) {
                const auto& u = sources[id];
                return present[u.other] && (amask[u.a] & bit(u.i));
            };
            auto bad = [&](int p) {
                const auto& r = records[p];
                return (r.take & skip) || (r.skip & take) ||
                       !signs[slot(-r.left)] || !signs[slot(-r.right)] ||
                       !supported(r.a) || !supported(r.b);
            };
            auto last = std::remove_if(keep.begin(), keep.end(), bad);
            if (last == keep.end()) {
                verdict = "survived";
                return;
            }
            keep.erase(last, keep.end());
        }
    }

    // Exact continuation if the simultaneous deletions did not decide the case.
    struct Partial {
        Board book;
        int used = 0, take = 0, skip = 0;
    };
    vector<int> wires[max_n], selected;
    vector<vector<int>> supplies;
    vector<int> port;

    bool add(const Record& r, Partial& s) const {
        int inside = bit(sources[r.a].i) | bit(sources[r.b].i);
        if ((inside & s.used) || (r.take & s.skip) || (r.skip & s.take)) return false;
        if ((r.left && port[slot(r.left)] >= 0) ||
            (r.right && port[slot(r.right)] >= 0)) return false;
        if (!s.book.insist(sources, r.a) || !s.book.insist(sources, r.b)) return false;
        s.used |= inside;
        s.take |= r.take;
        s.skip |= r.skip | (r.take << 1) | (r.take >> 1);
        return true;
    }

    void finish(const Partial& s) {
        answer[0] = s.book.a;
        answer[1] = s.book.b;
        for (int j = 2; j < 5; ++j) answer[j] = identity();
        auto place = [&](int layer, int i, int j) {
            check(0 <= i && i <= j && j < n);
            auto& a = answer[layer];
            check(a[i] == i && a[j] == j);
            a[i] = j;
            a[j] = i;
        };
        for (int k = s.take; k; k &= k-1)
            place(4, first(k)-1, first(k));
        for (int p : selected) {
            const auto& r = records[p];
            place(2, sources[r.a].i, sources[r.b].i);
            for (int x : {r.left, r.right})
                if (x > 0) place(3, port[slot(x)], port[slot(-x)]);
        }
        for (const auto& r : answer) for (int i = 0; i < n; ++i)
            check(0 <= r[i] && r[i] < n && r[r[i]] == i);
        for (int x : cut) {
            int y = x;
            for (const auto& r : answer) y = play(y, r, n);
            check(y == bit(n)-bit(n-ones(x)));
        }
    }

    bool search(const Partial& s) {
        ++nodes;
        const vector<int>* pivot = nullptr;
        std::size_t best = std::numeric_limits<std::size_t>::max();
        auto consider = [&](const vector<int>& domain) {
            std::size_t size = 0;
            for (int p : domain) {
                Partial trial = s;
                if (add(records[p], trial) && ++size >= best) return true;
            }
            best = size;
            pivot = &domain;
            return size != 0;
        };
        for (int p : selected) {
            const auto& r = records[p];
            for (int x : {r.left, r.right})
                if (x && port[slot(-x)] < 0 && !consider(supplies[slot(-x)]))
                    return false;
        }
        for (int i = 0; i < n; ++i)
            if (!(s.used & bit(i)) && !consider(wires[i])) return false;
        if (!pivot) {
            finish(s);
            return true;
        }
        for (int p : *pivot) {
            Partial child = s;
            const auto& r = records[p];
            if (!add(r, child)) continue;
            if (r.left) port[slot(r.left)] = sources[r.a].i;
            if (r.right) port[slot(r.right)] = sources[r.b].i;
            selected.push_back(p);
            if (search(child)) return true;
            selected.pop_back();
            if (r.left) port[slot(r.left)] = -1;
            if (r.right) port[slot(r.right)] = -1;
        }
        return false;
    }

    bool solve() {
        supplies.resize(2*names.size()+2);
        port.assign(supplies.size(), -1);
        for (int p : keep) {
            const auto& r = records[p];
            wires[sources[r.a].i].push_back(p);
            if (r.a != r.b) wires[sources[r.b].i].push_back(p);
            for (int x : {r.left, r.right}) if (x) supplies[slot(x)].push_back(p);
        }
        return search(Partial{});
    }

    void print(bool exact) {
        generate();
        reduce();
        std::cout << cut.size() << ' ' << contexts << ' ';
        for (int i = 0; i < int(counts.size()); ++i) {
            if (i) std::cout << ',';
            std::cout << counts[i];
        }
        std::cout << ' ' << verdict << ' ' << cause;
        if (exact) {
            bool ok = verdict == "survived" && solve();
            std::cout << ' ' << nodes << (ok ? " yes" : " no");
            if (ok) for (const auto& row : answer) {
                std::cout << ' ';
                for (int i = 0; i < n; ++i) std::cout << char('A'+row[i]);
            }
        }
        std::cout << std::endl;
    }
};
} // namespace

int main(int argc, char** argv) {
    try {
        bool solve = argc == 2 && string(argv[1]) == "--solve";
        bool common = argc == 2 && string(argv[1]) == "--common";
        check(argc == 1 || solve || common);
        int n, t;
        while (std::cin >> n) {
            check(bool(std::cin >> t) && 1 <= n && n <= max_n && t >= 0);
            vector<Matching> rows;
            for (int k = 0; k < t; ++k) {
                string s;
                check(bool(std::cin >> s));
                rows.push_back(read(s, n));
            }
            Endings engine(n, rows, common);
            engine.print(solve);
        }
        check(std::cin.eof());
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
