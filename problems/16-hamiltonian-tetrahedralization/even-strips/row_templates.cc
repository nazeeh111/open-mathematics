// Verify the short templates for marked and exterior even strips.
// Run beside the catalogue and the five template data files.
// C++17, standard library only. There is no search for cycles in this reader.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {
using namespace std;
using Word = uint64_t;
using Triple = array<int, 3>;
using Rotation = vector<Triple>;
using Key = tuple<int, int, int, int>;
using Label = pair<int, int>;
using Sides = bitset<96>;

void require(bool ok, const char* message) {
    if (!ok) throw runtime_error(message);
}
int number(istream& in) {
    int a;
    require(bool(in >> a), "missing integer");
    return a;
}
Word mask(istream& in) {
    Word value;
    require(bool(in >> value), "missing coloring");
    return value;
}
bool end_of_row(istream& row) { return (row >> ws).eof(); }
int slot(const Triple& row, int v) {
    auto p = find(row.begin(), row.end(), v);
    require(p != row.end(), "nonreciprocal link");
    return int(p - row.begin());
}
int count(Word v) {
    int n = 0;
    while (v) { v &= v-1; ++n; }
    return n;
}
Word bit(int i) { return Word(1) << i; }

void check_cubic(const Rotation& g) {
    const int n = int(g.size());
    for (int i = 0; i < n; ++i) {
        Word seen = 0;
        for (int j : g[i]) {
            require(j >= 0 && j < n && j != i && !(seen & bit(j)), "bad neighbor");
            slot(g[j], i);
            seen |= bit(j);
        }
    }
}

map<Label, Rotation> catalogue() {
    ifstream file("catalogue.txt");
    require(bool(file), "cannot read catalogue.txt");
    map<Label, Rotation> inputs;
    string line;
    while (getline(file, line)) {
        istringstream row(line);
        int id = number(row), n = number(row);
        require(n >= 42 && n <= 54 && n % 2 == 0, "bad order");
        Rotation g(n);
        for (auto& adj : g) for (int& j : adj) j = number(row);
        check_cubic(g);
        require(end_of_row(row) && inputs.emplace(Label{id,n}, g).second,
                "bad or duplicate graph");
    }
    require(file.eof() && inputs.size() == 207, "incomplete catalogue");
    return inputs;
}

struct Selection {
    vector<int> sides;
    array<vector<Word>, 3> words;
};
using Choices = map<Label, vector<Selection>>;

Choices read_choices(const char* filename) {
    ifstream file(filename);
    require(bool(file), "cannot read selection data");
    Choices data;
    string line;
    while (getline(file, line)) {
        istringstream row(line);
        int template_id = number(row), f = number(row), n = number(row);
        require(n > 0, "empty list of selections");
        vector<Selection> list;
        while (n--) {
            Selection c;
            int t = number(row);
            require(1 <= t && t <= 3, "bad selection size");
            while (t--) {
                int j = number(row);
                require(j >= 0 && (c.sides.empty() || c.sides.back() < j),
                        "bad side ordering");
                c.sides.push_back(j);
            }
            for (auto& group : c.words) {
                int k = number(row);
                require(k > 0, "no word for a turn");
                while (k--) group.push_back(mask(row));
            }
            require(list.empty() || list.back().sides < c.sides,
                    "duplicate or out-of-order selection");
            list.push_back(c);
        }
        require(end_of_row(row) && data.emplace(Label{template_id,f}, list).second,
                "bad or duplicate template opening");
    }
    require(file.eof(), "error reading selections");
    return data;
}

struct Ladder {
    Rotation graph;
    array<int, 4> marks;
    Word strip = 0;
    array<Word, 2> outer;
    Ladder(const Rotation& seed, int link, int width) : graph(seed) {
        require(link >= 0 && (width >= 2 && width <= 5), "bad template");
        const int n = int(seed.size());
        int first = -1, last = -1;
        for (int i = 0; i < n; ++i)
            for (int j : seed[i]) if (i < j && link-- == 0) {
                first = i;
                last = j;
            }
        require(first >= 0, "unknown link");
        graph.resize(n + 2*(width-1));
        auto node = [=](int col, int row) {
            return col ? n + 2*(col-1) + row : (row ? last : first);
        };
        for (int r = 0; r < 2; ++r) {
            const int v = node(0,r), w = node(0,1-r);
            const int k = slot(seed[v], w);
            const int left = (k + (r ? 1 : 2)) % 3, right = 3-k-left;
            const int out = seed[v][right];
            graph[out][slot(seed[out],v)] = node(width-1,r);
            for (int i = 0; i < width; ++i) {
                int a = node(i,r);
                graph[a][k] = node(i,1-r);
                graph[a][left] = i ? node(i-1,r) : seed[v][left];
                graph[a][right] = i+1 < width ? node(i+1,r) : out;
                strip |= bit(a);
            }
        }
        for (int j = 0; j < 4; ++j)
            marks[j] = node((width == 2 ? 0 : 1) + j/2, j%2);
        outer[0] = bit(first)|bit(last);
        outer[1] = bit(node(width-1,0)) | bit(node(width-1,1));
        check_cubic(graph);
    }
    bool eligible(int f, int a, int b) const {
        if (a == f || b == f) return false;
        Word pair = bit(a) | bit(b);
        return !(pair & strip) || pair == outer[0] || pair == outer[1];
    }
};

struct Side {
    int a, b;
    array<int,2> x;
    Word support() const { return bit(a) | bit(b); }
};

struct Cycle {
    Word holes = 0;
    vector<int> skip;
    int onward(const Rotation& g, int v, int prev) const {
        require(skip[v] >= 0 && skip[v] != prev, "nonedge of cycle");
        for (int w : g[v]) if (w != prev && w != skip[v]) return w;
        throw runtime_error("no continuation");
    }
};

struct Sphere {
    const Rotation& g;
    int n;
    vector<Side> sides;
    vector<Word> triangle, star;
    map<Word,Cycle> cache;

    explicit Sphere(const Rotation& rotations) :
        g(rotations), n(int(g.size())), triangle(n) {
        // Each orbit of the dart-successor map is one site.
        vector<vector<int>> site(n,vector<int>(n,-1));
        for (int i = 0; i < n; ++i) for (int j : g[i]) if (site[i][j] < 0) {
            const int x = int(star.size());
            require(x < n/2+2, "too many sites");
            int a = i, b = j;
            Word nodes = 0;
            do {
                require(site[a][b] < 0 && !(nodes&bit(a)), "bad facial walk");
                site[a][b] = x;
                triangle[a] |= bit(x);
                nodes |= bit(a);
                int c = g[b][(slot(g[b],a)+1)%3];
                a = b;
                b = c;
            } while (a != i || b != j);
            require(count(nodes) >= 4, "short facial walk");
            star.push_back(nodes);
        }
        require(int(star.size()) == n/2+2, "wrong Euler characteristic");
        set<Word> edges;
        for (int i = 0; i < n; ++i) {
            require(count(triangle[i]) == 3, "degenerate triangle");
            for (int j : g[i]) if (i < j) {
                int x = site[i][j], y = site[j][i];
                Word e = bit(x) | bit(y);
                require(x != y && (triangle[i]&triangle[j]) == e &&
                        edges.insert(e).second, "bad side");
                sides.push_back({i,j,{x,y}});
            }
        }
        require(sides.size() == size_t(3*n/2), "missing sides");
    }

    const Cycle& cycle(Word w) {
        auto known = cache.find(w);
        if (known != cache.end()) return known->second;
        require(w && !(w&1) && w < bit(int(star.size())), "bad coloring");
        Cycle c;
        c.skip.resize(n,-1);
        vector<Word> used(n);
        for (const auto& e : sides) {
            if (bool(w&bit(e.x[0])) != bool(w&bit(e.x[1]))) {
                used[e.a] |= bit(e.b);
                used[e.b] |= bit(e.a);
            }
        }
        int first = -1;
        for (int i = 0; i < n; ++i) {
            if (!used[i]) { c.holes |= bit(i); continue; }
            require(count(used[i]) == 2, "not a union of cycles");
            for (int v : g[i]) if (!(used[i]&bit(v))) c.skip[i] = v;
            first = i;
        }
        require(first >= 0, "empty cycle");
        int prev = -1, at = first;
        Word visited = 0;
        do {
            require(!(visited&bit(at)), "repeated node");
            visited |= bit(at);
            int next = c.onward(g, at, prev);
            prev = at;
            at = next;
        } while (at != first);
        require((visited | c.holes) == bit(n)-1, "disconnected coloring");
        return cache.emplace(w,c).first->second;
    }
};

struct Charges {
    int m;
    vector<vector<int>> next;
    unordered_map<Sides,bool> memo;

    Charges(const Sphere& s, int f) : m(int(s.sides.size())), next(2*m) {
        // Literal 2i+b charges side i at its endpoint b.
        for (int p = 0; p < 2*m; ++p) {
            int x = s.sides[p/2].x[p%2], y = s.sides[p/2].x[1-p%2];
            if (s.triangle[f] & bit(x)) {
                next[p].push_back(p^1);
                continue;
            }
            for (int q = 0; q < p; ++q) {
                if (s.sides[q/2].x[q%2] != x) continue;
                int z = s.sides[q/2].x[1-q%2];
                if (s.star[x] & s.star[y] & s.star[z]) continue;
                next[p].push_back(q^1);
                next[q].push_back(p^1);
            }
        }
    }

    bool impossible(Sides enabled) {
        auto saved = memo.find(enabled);
        if (saved != memo.end()) return saved->second;
        int seen[192]{}, queue[192];
        auto reaches_opposite = [&](int start) {
            queue[0] = start;
            seen[start] = start+1;
            int end = 1;
            for (int i = 0; i < end; ++i) {
                for (int v : next[queue[i]]) {
                    if (!enabled[v/2] || seen[v] == start+1) continue;
                    if (v == (start^1)) return true;
                    seen[v] = start+1;
                    queue[end++] = v;
                }
            }
            return false;
        };
        for (int i = 0; i < m; ++i)
            if (enabled[i] && reaches_opposite(2*i) && reaches_opposite(2*i+1))
                return memo[enabled] = true;
        return memo[enabled] = false;
    }

    // For each trial free side, sorted partners become unavailable.
    // If two sides are under trial, use the triples containing both.
    bool force(const vector<Selection>& choices) {
        Sides blocked;
        vector<Sides> partners(m);
        map<int, vector<Sides>> triple;
        for (const auto& r : choices) {
            if (r.sides.size() == 1) {
                blocked.set(r.sides[0]);
            } else if (r.sides.size() == 2) {
                int a = r.sides[0], b = r.sides[1];
                partners[a].set(b);
                partners[b].set(a);
            } else {
                for (int i : r.sides) {
                    auto& others = triple.try_emplace(i,m).first->second;
                    for (int j : r.sides) if (j != i)
                        for (int k : r.sides) if (k != i && k != j)
                            others[j].set(k);
                }
            }
        }
        auto contradiction = [&](int a) {
            Sides known = blocked | partners[a];
            if (impossible(known)) return true;
            const auto pos = triple.find(a);
            for (;;) {
                Sides before = known;
                for (int j = 0; j < m; ++j) {
                    if (known[j] || j == a) continue;
                    Sides test = known | partners[j];
                    if (pos != triple.end()) test |= pos->second[j];
                    if (test != known && impossible(test)) {
                        known.set(j);
                        if (impossible(known)) return true;
                    }
                }
                if (known == before) return false;
            }
        };
        while (!impossible(blocked)) {
            Sides before = blocked;
            for (int i = 0; i < m; ++i) if (!blocked[i] && contradiction(i)) {
                blocked.set(i);
                if (impossible(blocked)) return true;
            }
            if (before == blocked) return false;
        }
        return true;
    }
};

// Search for a dense subset. Reserve both slots of one endpoint and
// one slot of the other. Verify any returned excess by direct counting.
bool dense(const Sphere& s, Sides selected) {
    vector<array<int,2>> edges;
    for (int i = 0; i < int(s.sides.size()); ++i)
        if (selected[i]) edges.push_back(s.sides[i].x);
    auto excess = [&](Word sites) {
        int total = 0;
        for (auto e : edges)
            if ((sites&bit(e[0])) && (sites&bit(e[1]))) ++total;
        return total > 2*count(sites)-3;
    };
    for (auto ends : edges) {
        vector<int> owner(2*s.star.size(),-1);
        owner[2*ends[0]] = owner[2*ends[0]+1] = owner[2*ends[1]] = -2;
        Word seen = 0;
        auto extend = [&](auto& again, int j) -> bool {
            for (int x : edges[j]) {
                if (seen&bit(x)) continue;
                seen |= bit(x);
                for (int k : {2*x,2*x+1}) {
                    int a = owner[k];
                    if (a == -1 || (a >= 0 && again(again,a))) {
                        owner[k] = j;
                        return true;
                    }
                }
            }
            return false;
        };
        for (int j = 0; j < int(edges.size()); ++j) {
            seen = 0;
            if (!extend(extend,j)) {
                require(excess(seen|bit(ends[0])|bit(ends[1])), "bad density witness");
                return true;
            }
        }
    }
    return false;
}

struct Opening {
    const Ladder& ladder;
    Sphere& s;
    int f, m;
    Word fours = 0;
    Sides rim;
    Charges charges;

    Opening(const Ladder& a, Sphere& b, int turn) :
        ladder(a), s(b), f(turn), m(int(s.sides.size())), charges(s,f) {
        for (int v = 0; v < int(s.star.size()); ++v)
            if (count(s.star[v]) == 4 && !(s.star[v]&bit(f))) fours |= bit(v);
        for (int i = 0; i < m; ++i)
            if (s.sides[i].support()&bit(f)) rim.set(i);
        require(rim.count() == 3, "bad rim");
    }

    bool touches(int e, Word sites) const {
        const auto& x = s.sides[e].x;
        return (bit(x[0])|bit(x[1])) & sites;
    }


    // If a side with a one-hole witness for every turn is expanded,
    // that side alone settles the opening. Assume no such expansion.
    // A four-valent site with four such spokes either has an intact
    // usable ring or has degree at least five after expansion.
    array<Word,64> settled{};
    void outside_restrictions(const vector<const Cycle*>& pool) {
        Word holes[3]{};
        for (auto c : pool) if (c->holes && c->skip[f] >= 0)
            holes[slot(s.g[f],c->skip[f])] |= c->holes;
        Word safe = fours;
        for (const auto& e : s.sides) {
            bool solves = !(e.support() & bit(f));
            for (Word h : holes) if (!(h & e.support())) solves = false;
            if (solves) {
                settled[e.a] |= bit(e.b);
                settled[e.b] |= bit(e.a);
            } else {
                safe &= ~(bit(e.x[0])|bit(e.x[1]));
            }
        }
        fours &= ~safe;
    }
    bool eligible(int a, int b) const {
        return !(settled[a] & bit(b)) && ladder.eligible(f,a,b);
    }

    // A sufficient test for an unchanged turn through both nodes.
    // Check the two possible directions and disallow a return that
    // could reverse the group at either of the outside links.
    bool clean(const Cycle& c, int e) const {
        const auto& side = s.sides[e];
        if (c.skip[side.a] == side.b) return false;
        Word used = 0;
        for (int t : {side.a,side.b}) {
            int p = side.a + side.b - t;
            int v = c.onward(s.g,t,p);
            Word x = s.triangle[t] & s.triangle[p] & s.triangle[v];
            require(count(x) == 1, "unknown port");
            used |= x;
            if (eligible(t,v)) {
                int w = c.onward(s.g,v,t);
                if (x&s.triangle[w]) return false;
            }
        }
        return count(used) == 2;
    }

    bool direct(const vector<const Cycle*>& pool, int method) {
        Word holes[3]{};
        array<vector<const Cycle*>,3> cycles;
        for (auto c : pool) if (c->skip[f] >= 0) {
            int k = slot(s.g[f], c->skip[f]);
            if (c->holes) holes[k] |= c->holes;
            else cycles[k].push_back(c);
        }
        if (method == 0)
            return !cycles[0].empty() && !cycles[1].empty() && !cycles[2].empty();

        Sides candidate;
        for (int i = 0; i < m; ++i) if (!rim[i]) {
            bool works = true;
            for (int k = 0; k < 3; ++k) {
                if (holes[k] & s.sides[i].support()) continue;
                bool full = false;
                if (method == 3)
                    for (auto c : cycles[k]) if (clean(*c,i)) { full = true; break; }
                if (!full) works = false;
            }
            if (works) candidate.set(i);
        }
        Word avoid = fours;
        if (method != 3) {
            for (int v = 0; v < int(s.star.size()); ++v) if (fours&bit(v)) {
                bool good = true;
                for (int k = 0; k < 3; ++k) if (!(s.star[v]&holes[k])) good = false;
                if (good) {
                    for (int j = 0; j < m; ++j)
                        require(!touches(j,bit(v)) || candidate[j], "incomplete ring");
                    avoid ^= bit(v);
                }
            }
        }
        for (int j = 0; j < m; ++j) if (touches(j,avoid)) candidate.reset(j);
        return method == 1 ? dense(s,candidate | rim) : charges.impossible(candidate);
    }

    // Recover the actual end of the unexpanded selected side used at
    // triangle t. A return at the same end, or a missing far corner in
    // the matched row, switches this end.
    Word exit_at(const Cycle& c, const Side& e, int t,
                 const vector<int>& mate, const vector<int>& other) const {
        int p = e.a + e.b - t;
        int v = c.onward(s.g,t,p);
        Word ends = s.triangle[p] & s.triangle[t];
        Word exit = ends & s.triangle[v];
        require(count(exit) == 1, "unknown outside face");
        int q = mate[t];
        if (q == v) {
            int w = c.onward(s.g,v,t);
            if (exit & s.triangle[w]) exit ^= ends;
        } else if (q >= 0 && c.skip[q] < 0) {
            require(other[q] >= 0 && q != p, "unexpected omitted row");
            Word common = ends & s.triangle[q] & s.triangle[other[q]];
            if (!common) exit ^= ends;
        }
        return exit;
    }

    bool serves(const Cycle& c, const Selection& r, const vector<int>& mate,
                const vector<int>& other) const {
        for (int j : r.sides) {
            const auto& e = s.sides[j];
            if (c.holes & e.support()) {
                int h = c.skip[e.a] < 0 ? e.a : e.b;
                if (mate[h] >= 0 && c.skip[mate[h]] < 0) return false;
            } else if (exit_at(c,e,e.a,mate,other) == exit_at(c,e,e.b,mate,other)) {
                return false;
            }
        }
        return true;
    }

    void inspect(const Selection& r) {
        Word support = 0;
        vector<int> inside, mate(s.n,-1), other(s.n,-1);
        for (int j : r.sides) {
            require(0 <= j && j < m && !rim[j] && !touches(j,fours), "ineligible side");
            const auto& e = s.sides[j];
            require(!(support & e.support()), "overlap");
            support |= e.support();
            inside.push_back(e.a);
            inside.push_back(e.b);
            other[e.a] = e.b;
            other[e.b] = e.a;
        }
        array<vector<const Cycle*>,3> options;
        for (int k = 0; k < 3; ++k) for (Word w : r.words[k]) {
            const Cycle& c = s.cycle(w);
            require(c.skip[f] == s.g[f][k] && !(c.holes & ~support), "wrong turn or hole");
            for (int j : r.sides) {
                const auto& e = s.sides[j];
                if (c.holes&e.support())
                    require(count(c.holes&e.support()) == 1, "two omitted cells in one pair");
                else
                    require(c.skip[e.a] != e.b, "two visits to a selected side");
            }
            options[k].push_back(&c);
        }
        // Enumerate every partial matching incident with the support.
        // -1 is undecided, -2 stays unmatched. Other edges are irrelevant.
        auto enumerate = [&](auto& again, size_t i) -> void {
            if (i == inside.size()) {
                for (const auto& group : options) {
                    bool found = false;
                    for (const Cycle* c : group)
                        if (serves(*c,r,mate,other)) { found = true; break; }
                    require(found, "matching not served");
                }
                return;
            }
            int a = inside[i];
            if (mate[a] >= 0) { again(again,i+1); return; }
            mate[a] = -2;
            again(again,i+1);
            for (int b : s.g[a]) if (mate[b] == -1 && eligible(a,b)) {
                mate[a] = b;
                mate[b] = a;
                again(again,i+1);
                mate[b] = -1;
            }
            mate[a] = -1;
        };
        enumerate(enumerate,0);
    }
};

struct Counts {
    long long direct[5]{}, selections[4]{}, pool_words = 0, words = 0;
    long long common[4]{}, links[4]{}, alternatives = 0;
};

// A separate four-row supplement avoids branching on the expansion of
// an exterior link in the two odd-width records of the companion paper.
void odd_cases(const map<Label,Rotation>& input) {
    const auto row = read_choices("odd-extra.txt");
    const array<Key,3> keys{{{20595,48,28,3}, {20595,48,28,5}, {82,50,17,3}}};
    long long sets = 0;
    for (Label p : {Label{0,49}, Label{1,51}, Label{2,8}, Label{2,16}}) {
        auto [lab,n,e,width] = keys[p.first];
        Ladder ladder(input.at({lab,n}),e,width);
        require(ladder.strip & bit(p.second), "unmarked odd opening");
        Sphere s(ladder.graph);
        Opening at(ladder,s,p.second);
        const auto& list = row.at(p);
        for (const auto& r : list) at.inspect(r);
        require(at.charges.force(list), "unproved odd opening");
        sets += static_cast<long long>(list.size());
    }
    require(row.size() == 4, "unexpected odd opening");
    cout << "odd supplement " << row.size() << " openings, " << sets << " selections\n";
}

// Treat one chosen even strip outside the opening as a two-column
// template. Its last column can be replaced by any odd number of
// columns. We test both outermost rungs as eligible, which is stronger.
void outside(const map<Label,Rotation>& input) {
    auto choices = read_choices("beside.txt");
    ifstream file("outside.txt");
    require(bool(file), "cannot read outside.txt");
    set<tuple<int,int,int>> seen;
    Counts tally;
    string line;
    int uid = 0;
    while (getline(file,line)) {
        istringstream row(line);
        int lab = number(row), n = number(row), e = number(row);
        require(seen.emplace(lab,n,e).second, "duplicate outside template");
        Ladder ladder(input.at({lab,n}),e,2);
        Sphere s(ladder.graph);
        vector<int> mode(n);
        for (int f = 0; f < n; ++f) if (!(bit(f)&ladder.strip)) {
            mode[f] = number(row);
            require(0 <= mode[f] && mode[f] <= 4, "bad outside method");
        }
        vector<const Cycle*> pool;
        vector<int> full(n);
        Word last = 0;
        while (!end_of_row(row)) {
            Word w = mask(row);
            const auto& c = s.cycle(w);
            require(w > last && count(c.holes) <= 1, "bad outside pool");
            last = w;
            pool.push_back(&c);
            if (!c.holes) for (int f = 0; f < n; ++f)
                full[f] |= 1 << slot(s.g[f],c.skip[f]);
        }
        tally.pool_words += static_cast<long long>(pool.size());
        int worst = 0;
        for (int f = 0; f < n; ++f) if (!(bit(f)&ladder.strip)) {
            ++tally.direct[mode[f]];
            if (mode[f] == 0) {
                require(full[f] == 7, "missing spanning cycle");
                ++tally.common[0];
                continue;
            }
            Opening at(ladder,s,f);
            if (mode[f] >= 3) at.outside_restrictions(pool);
            int cost = 1;
            if (mode[f] < 4) {
                require(at.direct(pool,mode[f]), "outside direct test failed");
            } else {
                auto entry = choices.find({uid,f});
                require(entry != choices.end(), "missing outside selections");
                for (const auto& r : entry->second) {
                    at.inspect(r);
                    ++tally.selections[r.sides.size()];
                    cost = max(cost,int(r.sides.size()));
                    for (const auto& group : r.words) {
                        tally.words += static_cast<long long>(group.size());
                        if (group.size() > 1) ++tally.alternatives;
                    }
                }
                require(at.charges.force(entry->second), "outside charge test failed");
                choices.erase(entry);
            }
            ++tally.common[cost];
            worst = max(worst,cost);
        }
        ++tally.links[worst];
        ++uid;
    }
    require(file.eof() && choices.empty(), "incomplete outside replay");
    for (const auto& item : input) {
        auto [lab,n] = item.first;
        for (int j = 0; j < 3*n/2; ++j)
            require(seen.count({lab,n,j}) == 1, "missing outside template");
    }
    require(uid == 15378, "wrong outside link count");
    cout << "outside templates " << uid << " pool words " << tally.pool_words << '\n';
    cout << "outside openings by method";
    for (auto v : tally.direct) cout << ' ' << v;
    cout << "\noutside openings by bound";
    for (auto v : tally.common) cout << ' ' << v;
    cout << "\noutside links by bound";
    for (auto v : tally.links) cout << ' ' << v;
    cout << "\noutside selections by size";
    for (int i : {1,2,3}) cout << ' ' << tally.selections[i];
    cout << "\noutside words in selections " << tally.words << " multiple options "
         << tally.alternatives << '\n';
}

int run() {
    const auto input = catalogue();
    auto choices = read_choices("moves.txt");
    outside(input);
    odd_cases(input);
    ifstream file("short.txt");
    require(bool(file), "cannot read short.txt");
    set<Key> seen;
    map<tuple<int,int,int>,int> bound;
    Counts count_all;
    string line;
    int uid = 0;
    while (getline(file,line)) {
        istringstream row(line);
        int lab = number(row), n = number(row), e = number(row), width = number(row);
        Key key{lab,n,e,width};
        require((width == 2 || width == 4) && seen.insert(key).second, "bad template key");
        Ladder ladder(input.at({lab,n}),e,width);
        Sphere s(ladder.graph);
        int mode[4];
        for (int& j : mode) {
            j = number(row);
            require(0 <= j && j <= 4, "bad method number");
        }
        vector<const Cycle*> pool;
        Word last = 0;
        while (!end_of_row(row)) {
            Word w = mask(row);
            const auto& c = s.cycle(w);
            require(w > last && count(c.holes) <= 1, "bad word in primary pool");
            last = w;
            pool.push_back(&c);
        }
        count_all.pool_words += static_cast<long long>(pool.size());
        for (int j = 0; j < 4; ++j) {
            const int f = ladder.marks[j];
            Opening at(ladder,s,f);
            ++count_all.direct[mode[j]];
            int price = 0;
            if (mode[j] != 4) {
                require(at.direct(pool,mode[j]), "failed individual side test");
                price = mode[j] ? 1 : 0;
            } else {
                auto entry = choices.find({uid,f});
                require(entry != choices.end(), "missing choices");
                for (const auto& r : entry->second) {
                    at.inspect(r);
                    ++count_all.selections[r.sides.size()];
                    price = max(price,int(r.sides.size()));
                    for (const auto& group : r.words) {
                        count_all.words += static_cast<long long>(group.size());
                        if (group.size() > 1) ++count_all.alternatives;
                    }
                }
                require(at.charges.force(entry->second), "charge contradiction not reached");
                choices.erase(entry);
            }
            ++count_all.common[price];
            auto& worst = bound[{lab,n,e}];
            worst = max(worst,price);
        }
        ++uid;
    }
    require(file.eof() && uid == 5566 && choices.empty(), "incomplete replay");
    for (auto [key,n] : bound) {
        auto [lab,order,e] = key;
        for (int w : {2,4})
            require(seen.count({lab,order,e,w}) == 1, "missing companion template");
        ++count_all.links[n];
    }
    require(bound.size() == 2783, "wrong link count");
    cout << "templates " << uid << " pool words " << count_all.pool_words << '\n';
    cout << "openings by method";
    for (auto v : count_all.direct) cout << ' ' << v;
    cout << "\nopenings by bound";
    for (auto v : count_all.common) cout << ' ' << v;
    cout << "\nlinks by bound";
    for (auto v : count_all.links) cout << ' ' << v;
    cout << "\nselections by size";
    for (int k : {1,2,3}) cout << ' ' << count_all.selections[k];
    cout << "\nwords in selections " << count_all.words << " multiple options "
         << count_all.alternatives << '\n';
    return 0;
}
} // namespace

int main() {
    try {
        return run();
    } catch (const std::exception& e) {
        std::cerr << "verification failed: " << e.what() << '\n';
        return 1;
    }
}
