// Exhaustive table calculation for triangulated polygon blocks.
// Build with a C++17 compiler.  Read the output of emit.py on standard input.
#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace std;
using Word = string;
using Words = vector<Word>;
using u64 = uint64_t;

void require(bool ok, const string& reason) {
    if (!ok) throw runtime_error(reason);
}

struct Mask {
    u64 lo = 0, hi = 0;
    Mask() = default;
    Mask(u64 low, u64 high = 0): lo(low), hi(high) {}
    bool operator==(Mask x) const { return lo == x.lo && hi == x.hi; }
    bool operator<(Mask x) const {
        return hi != x.hi ? hi < x.hi : lo < x.lo;
    }
    Mask operator&(Mask x) const { return {lo & x.lo, hi & x.hi}; }
    Mask operator|(Mask x) const { return {lo | x.lo, hi | x.hi}; }
    void add(Mask x) { lo |= x.lo; hi |= x.hi; }
    int count() const { return __builtin_popcountll(lo) + __builtin_popcountll(hi); }
    bool any() const { return lo || hi; }
    bool contains(Mask x) const { return (x & *this) == x; }
    template<class F> void each(F f) const {
        for (u64 x = lo; x; x &= x - 1) f(__builtin_ctzll(x));
        for (u64 x = hi; x; x &= x - 1) f(64 + __builtin_ctzll(x));
    }
};

Mask bit(int k) {
    require(k >= 0 && k < 128, "matching index out of range");
    return k < 64 ? Mask(u64(1) << k) : Mask(0, u64(1) << (k - 64));
}
using Family = vector<Mask>;

bool covers(const Family& row, Mask x) {
    return any_of(row.begin(), row.end(), [=](Mask y) { return x.contains(y); });
}
bool include(Family& row, Mask x) {
    if (covers(row, x)) return false;
    row.erase(remove_if(row.begin(), row.end(),
        [=](Mask y) { return y.contains(x); }), row.end());
    row.push_back(x);
    return true;
}
Family lower(Family row) {
    sort(row.begin(), row.end(), [](Mask x, Mask y) {
        return x.count() != y.count() ? x.count() < y.count() : x < y;
    });
    row.erase(unique(row.begin(), row.end()), row.end());
    Family answer;
    for (auto x: row) if (!covers(answer, x)) answer.push_back(x);
    return answer;
}
Family unite(Family x, const Family& y) {
    x.insert(x.end(), y.begin(), y.end());
    return lower(x);
}

Word ordered(Word w) {
    Words pairs;
    for (size_t i = 0; i < w.size(); i += 2) {
        Word q = w.substr(i, 2);
        sort(q.begin(), q.end());
        pairs.push_back(q);
    }
    sort(pairs.begin(), pairs.end());
    return accumulate(pairs.begin(), pairs.end(), Word());
}
Words planar(const string& seq) {
    if (seq.empty()) return {""};
    Words z = planar(seq.substr(1));
    for (size_t j = 1; j < seq.size(); ++j)
        for (auto& a: planar(seq.substr(1, j - 1)))
            for (auto& b: planar(seq.substr(j + 1)))
                z.push_back(ordered(seq.substr(0, 1) + seq[j] + a + b));
    sort(z.begin(), z.end());
    return z;
}
Words five = planar("02431"), six = planar("012543"), seven = planar("0126543");
const Words triangle = {"01", "02", "12"}, wire = {"", "01"};
const Words columns[2] = {{"", "01", "23", "0123"}, {"02", "03", "12", "13", "0123"}};

Mask encode(const Words& words, const Word& s) {
    auto it = lower_bound(words.begin(), words.end(), s);
    require(it != words.end() && *it == s, "unexpected result " + s);
    return bit(int(it - words.begin()));
}

// Glue path edges by union-find.  An insertion within a component
// creates a forbidden cycle, including a pair of parallel edges.
using Piece = pair<string, Word>;
Word trace(const string& out, initializer_list<Piece> pieces) {
    int parent[128], deg[128] = {};
    iota(parent, parent + 128, 0);
    auto root = [&](int i) {
        while (parent[i] != i) i = parent[i];
        return i;
    };
    for (const auto& [s, w]: pieces)
        for (size_t i = 0; i < w.size(); i += 2) {
            int a = s.at(w.at(i) - '0'), b = s.at(w.at(i + 1) - '0');
            ++deg[a]; ++deg[b];
            if (root(a) == root(b)) return "!";
            parent[root(a)] = root(b);
        }
    for (int i = 0; i < 128; ++i)
        if (deg[i] && deg[i] != (out.find(char(i)) == string::npos ? 2 : 1)) return "!";
    Word z;
    for (size_t i = 0; i < out.size(); ++i) if (deg[int(out[i])])
        for (size_t j = i + 1; j < out.size(); ++j)
            if (root(out[i]) == root(out[j])) {
                z += char('0' + i);
                z += char('0' + j);
            }
    return z;
}

Mask joins(const string& out, const Words& words, initializer_list<Piece> pieces) {
    Word w = trace(out, pieces);
    return w == "!" ? Mask() : encode(words, w);
}

Mask column(int i) {
    Mask x;
    for (auto& a: columns[i]) for (auto& b: wire)
        x.add(joins("ABCDEF", six, {{"ADBE", a}, {"CF", b}}));
    return x;
}
Mask edge(int i) {
    Mask x;
    for (auto& a: columns[i]) for (auto& b: triangle)
        x.add(joins("ABCDEFG", seven, {{"ADBE", a}, {"CFG", b}}));
    return x;
}
Mask station(bool positive) {
    Mask x;
    const Words leaf = {"23", "24", "34", "0123", "0124", "0134"};
    for (auto& a: (positive ? five : leaf)) if (!a.empty())
        for (auto& b: triangle)
            x.add(joins("ABCDEF", six, {{"ADBEx", a}, {"CFx", b}}));
    return x;
}

Family reflection(const Words& words) {
    Family perm;
    for (auto w: words) {
        for (char& a: w) if (a != '6') a = char('0' + (a - '0' + 3) % 6);
        perm.push_back(encode(words, ordered(w)));
    }
    return perm;
}
using Row = array<Mask, 127>;
template<class T> Mask apply_row(const T& row, Mask x) {
    Mask value;
    x.each([&](int i) { value.add(row[i]); });
    return value;
}
Family reflect(const Family& before, const Words& words = seven) {
    const auto perm = reflection(words);
    Family result;
    for (auto x: before) result.push_back(apply_row(perm, x));
    return lower(result);
}

struct Product {
    vector<Row> data;
    template<class F> Product(const Words& left, const Words& right, F rule) {
        for (const auto& a: left) {
            Row row{};
            for (size_t j = 0; j < right.size(); ++j) row[j] = rule(a, right[j]);
            data.push_back(row);
        }
    }
    Row image(Mask x) const {
        Row z{};
        for (size_t i = 0; i < data.size(); ++i) z[i] = apply_row(data[i], x);
        return z;
    }
    Family operator()(const Family& left, const Family& right) const {
        set<Mask> out;
        for (Mask y: right) {
            auto row = image(y);
            for (Mask x: left) out.insert(apply_row(row, x));
        }
        return lower(Family(out.begin(), out.end()));
    }
};

const Product multiply(six, six, [](Word a, Word b) {
    return joins("ABCDEF", six, {{"ABCuvw", a}, {"uvwDEF", b}});
});
const Product append(seven, six, [](Word a, Word b) {
    return joins("ABCDEFG", seven, {{"ABCuvwG", a}, {"uvwDEF", b}});
});
const Product split(seven, seven, [](Word a, Word b) {
    Mask z;
    for (auto& c: triangle)
        z.add(joins("ABCDEFG", seven, {{"ABCuvwi", a}, {"uvwDEFj", b}, {"ijG", c}}));
    return z;
});
const Product seal(seven, seven, [](Word a, Word b) {
    return joins("ABCDEF", six, {{"ABCuvwi", a}, {"uvwDEFi", b}});
});

Family read_family(size_t expected) {
    size_t n = 0;
    cin >> n;
    require(n == expected, "unexpected input family size");
    Family out;
    while (n--) {
        u64 v = 0;
        cin >> v;
        require(cin && v > 0 && !(v & 1) && (v >> 51) == 0, "bad six-port table");
        out.emplace_back(v);
    }
    require(lower(out).size() == expected, "input is not minimal");
    return lower(out);
}

// Retain each prefix's weight capped at two, last-leaf flag and
// indicator that some letter was not a plain leaf.
struct Prefix {
    Mask value;
    int weight;
    bool leaf, mixed;
    int key() const { return 4 * weight + 2 * int(leaf) + int(mixed); }
};
Family mixed(const Family& bridges, const Family& triangles) {
    vector<Prefix> letters = {{station(false), 1, true, false},
                              {station(true), 1, false, true}};
    for (Mask t: bridges) letters.push_back({t, 2, false, true});
    for (Mask t: triangles) letters.push_back({t, 2, false, true});
    vector<Row> tables;
    for (auto r: letters) tables.push_back(multiply.image(r.value));
    const Row columns6[2] = {multiply.image(column(0)), multiply.image(column(1))};
    auto extend = [&](const Prefix x, auto action) {
        for (int i: {0, 1}) {
            Mask left = apply_row(columns6[i], x.value);
            for (size_t j = 0; j < letters.size(); ++j) {
                auto a = letters[j];
                if (!i && x.leaf && a.leaf) continue;
                action(Prefix{apply_row(tables[j], left), min(2, x.weight + a.weight),
                              a.leaf, x.mixed || a.mixed});
            }
        }
    };
    array<Family, 12> rows;
    vector<Prefix> queue;
    auto add = [&](Prefix v) {
        if (include(rows[v.key()], v.value)) queue.push_back(v);
    };
    for (auto x: letters) add(x);
    for (size_t j = 0; j < queue.size(); ++j) {
        Prefix x = queue[j];
        const auto& row = rows[x.key()];
        if (find(row.begin(), row.end(), x.value) != row.end()) extend(x, add);
    }
    size_t count = 0, checks = 0;
    auto confirm = [&](Prefix v) {
        require(covers(rows[v.key()], v.value), "prefix induction failed");
        ++checks;
    };
    for (auto x: letters) confirm(x);
    for (int k = 0; k < 12; ++k) for (auto x: rows[k]) {
        ++count;
        extend({x, k / 4, bool(k & 2), bool(k & 1)}, confirm);
    }
    cout << "Prefixes " << count << ", starting and extension tests " << checks << '\n';
    return unite(rows[9], rows[11]);
}

Family erase_bottom(const Family& sectors) {
    Family trim;
    for (const auto& w: seven)
        trim.push_back(w.find('6') == string::npos ? encode(six, w) : Mask());
    Family out;
    for (auto x: sectors) out.push_back(apply_row(trim, x));
    return lower(out);
}

void dimensions(string name, initializer_list<pair<size_t, size_t>> tests) {
    cout << name;
    for (auto [value, target]: tests) {
        cout << ' ' << value << flush;
        require(value == target, "unexpected size in " + name);
    }
    cout << '\n' << flush;
}

void openings(const Family& B, const Family& E, const Family& D,
              const Family& U, const Family& V) {
    // Remove a boundary triangle of a polygonal block.
    Family side = reflect(append(reflect(V), B));
    for (Mask x: side) for (auto& col: columns) {
        set<string> targets;
        x.each([&](int i) {
            for (auto& v: col)
                targets.insert(trace("ABC", {{"abAcdBC", seven[i]}, {"acbd", v}}));
        });
        for (auto& w: triangle) require(targets.count(w), "side opening");
    }
    // Remove an all-blue triangle.  The side not touched by the path
    // has its seventh port switched off.  The other two are endpoints.
    Family all = unite(D, E);
    Family F = erase_bottom(all);
    Family G = multiply(multiply(B, F), B);
    Family A = unite(U, V);
    Family C = append(all, G);
    Row mates{};
    for (size_t i = 0; i < seven.size(); ++i)
        for (size_t j = 0; j < seven.size(); ++j)
            if (trace("AB", {{"abcdefA", seven[i]}, {"defabcB", seven[j]}}) == "01")
                mates[i].add(bit(int(j)));
    for (Mask x: A) {
        Mask compatible = apply_row(mates, x);
        for (Mask y: C) require((compatible & y).any(), "central opening");
    }
    dimensions("Side, inactive, path, first, second",
               {{side.size(),701}, {F.size(),330}, {G.size(),363},
                {A.size(),1824}, {C.size(),1769}});
    cout << "Pairs at an internal triangle " << A.size() * C.size() << '\n';
}


// At the final two arms of a fan, expose one column inside the first
// arm and the column between arms.  Number T1, S1 and S2 as 0, 1 and 2.
Mask omit_column(int gap) {
    const Words empty = {""};
    Mask x;
    for (auto& a: (gap == 0 ? empty : triangle))
        for (auto& b: (gap == 1 ? empty : triangle))
            for (auto& c: wire)
                x.add(joins("ABCDEF", six, {{"ADu", a}, {"BEu", b}, {"CF", c}}));
    return x;
}
Mask omit_lower() {
    Mask x;
    for (auto& a: triangle) for (auto& c: triangle)
        x.add(joins("ABCDEFG", seven, {{"ADu", a}, {"BEu", ""}, {"CFG", c}}));
    return x;
}
Mask finish(Mask first, Mask u, Mask e, Mask v) {
    Mask left = apply_row(append.image(u), first);
    Mask whole = apply_row(split.image(e), left);
    return apply_row(seal.image(edge(0)), apply_row(append.image(v), whole));
}

void fan(const Family& P, const Family& E, const Family& T) {
    require(reflect(P,six) == P && reflect(T,six) == T, "asymmetry");
    auto advance = [&](const Family& f) { return split(append(f, P), E); };
    Family S = advance(advance({edge(0)}));
    for (;;) {
        auto next = unite(S, advance(S));
        if (next == S) break;
        S = next;
    }
    require(S.size() == 190, "fan closure");
    Mask complete;
    for (size_t i = 1; i < six.size(); ++i) complete.add(bit(int(i)));
    Mask cross = encode(six, "1425"), left = encode(six, "0415");
    Mask right = encode(six, "1324");
    for (Mask m: {cross, left, right}) {
        Mask with_one_loss(complete.lo ^ m.lo);
        require(covers(T, with_one_loss), "single missing matching");
    }
    Mask la(complete.lo ^ left.lo ^ cross.lo), ra(complete.lo ^ right.lo ^ cross.lo);
    require(apply_row(reflection(six), la) == ra, "reflected losses");
    auto pure = [&](Mask middle) {
        return apply_row(multiply.image(station(false)),
               apply_row(multiply.image(middle), station(false)));
    };
    int checked = 0, lcount = 0, rcount = 0;
    for (Mask s: S) for (Mask u: P) for (Mask v: P) for (Mask e: E) {
        ++checked;
        Mask h = finish(s, u, e, v);
        if (covers(T, h)) continue;
        require(e == edge(1), "missing column in exceptional fan");
        if (h == ra) {
            ++rcount;
            continue;
        }
        require(h == la, "new failure in fan");
        ++lcount;
        for (int gap = 0; gap < 3; ++gap) {
            Mask z = finish(s, pure(omit_column(gap)), gap == 2 ? omit_lower() : e,
                            pure(column(1)));
            require(z.contains(cross | left), "missed insertion in fan");
        }
    }
    dimensions("Fan prefixes, tests, left and right exceptions",
               {{S.size(),190}, {size_t(checked),9500}, {size_t(lcount),2},
                {size_t(rcount),2}});
}

void check(const Family& B, const Family& strong, const Family& P, const Family& T) {
    Family E = lower({edge(0), edge(1)});
    Family U = append(E, B);
    Family D = split(U, E);
    dimensions("Boundary and first sector", {{U.size(),518}, {D.size(),525}});
    // Saturate under the cases with one and two internal edges.
    Family V, two, one;
    for (;;) {
        V = append(D, B);
        one = split(U, D);
        two = split(V, D);
        Family extra = unite(one, two);
        Family next = unite(D, unite(extra, reflect(extra)));
        cout << "Sector candidate " << next.size() << '\n' << flush;
        if (next == D) break;
        D = next;
    }
    require(reflect(B, six) == B && reflect(D) == D, "reflection");
    for (Mask x: one) require(covers(D, x), "one internal side");
    for (Mask x: two) require(covers(D, x), "two internal sides");
    dimensions("Sectors and extensions", {{D.size(),1899}, {V.size(),2155}});

    // The root lies at an ear, or split at a diagonal from the root.
    auto accept = [&](const string& name, const Family& result) {
        for (Mask x: result) require(covers(T, x), "attachment: " + name);
        cout << name << " " << result.size() << '\n' << flush;
    };
    accept("Root at an ear", seal(append(one,B),E));
    accept("Long or mixed middle arm", seal(append(D,strong),D));

    // Sides of a root diagonal, each read from the root.  The first
    // column belongs to the parent word and is left out here.
    Family zero = {edge(0)};
    Family c0 = split(append(zero,P),E);
    Family c1 = split(append(zero,strong),E);
    Family c2 = split(append(zero,B),D);
    Family c3 = split(V,E);
    const Family& c4 = two;
    Family useful = unite(c1, unite(c2,c4));
    Family possible = unite(useful, unite(c0,c3));
    cout << "Five categories " << c0.size() << " " << c1.size() << " "
         << c2.size() << " " << c3.size() << " " << c4.size() << '\n';
    accept("Diagonal with a selected side", seal(append(useful,P),reflect(possible)));
    fan(P, E, T);
    openings(B, E, D, U, V);
}

int main() {
    require(five.size() == 21 && six.size() == 51 && seven.size() == 127, "port orders");
    for (auto& w: six) if (!w.empty()) {
        string actual;
        cin >> actual;
        require(actual == w, "six-port order disagrees");
    }
    Family k = read_family(286), t = read_family(121), pure = read_family(33);
    Family short_arms = read_family(5);
    cin >> ws;
    require(cin.eof(), "trailing input");
    Family others = mixed(k, t), strong = unite(pure, others);
    Family B = unite(strong, short_arms);
    dimensions("Pure, mixed, combined, all arms", {{pure.size(),33}, {others.size(),724},
                                    {strong.size(),681}, {B.size(),503}});
    check(B, strong, short_arms, t);
    cout << "Polygon tests passed.\n";
}
