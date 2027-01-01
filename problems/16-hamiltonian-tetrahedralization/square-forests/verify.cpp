// Finite proof for a pentagonal disk with square regions.
// C++17, no input files. Enumerate pairings in lexicographic order.
// A word lists pairs. Bit 0 denotes the empty word, for wires only.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
namespace {
using Word = std::string;
using Words = std::vector<Word>;
using Bits = std::uint64_t;

void check(bool ok, const std::string& reason) {
    if (!ok) throw std::runtime_error(reason);
}

struct Mask {
    Bits low = 0, high = 0;
    bool operator==(Mask b) const { return low == b.low && high == b.high; }
    bool operator<(Mask b) const {
        if (high != b.high) return high < b.high;
        return low < b.low;
    }
    bool contains(Mask a) const {
        return (a.low & ~low) == 0 && (a.high & ~high) == 0;
    }
    int size() const {
        return __builtin_popcountll(low) + __builtin_popcountll(high);
    }
    void set(unsigned i) {
        check(i < 128, "word index");
        (i < 64 ? low : high) |= Bits(1) << (i % 64);
    }
    void add(Mask b) { low |= b.low; high |= b.high; }
    template<class Callback> void each(const Callback& f) const {
        for (Bits b = low; b; b &= b - 1) f(__builtin_ctzll(b));
        for (Bits b = high; b; b &= b - 1) f(64 + __builtin_ctzll(b));
    }
};
using List = std::vector<Mask>;

List minimal(List a) {
    std::sort(a.begin(), a.end());
    a.erase(std::unique(a.begin(), a.end()), a.end());
    std::sort(a.begin(), a.end(), [](Mask u, Mask v) { return u.size() < v.size(); });
    List result;
    for (Mask x : a) {
        bool dominated = false;
        for (Mask y : result) {
            if (y.size() == x.size()) break;
            if (x.contains(y)) { dominated = true; break; }
        }
        if (!dominated) result.push_back(x);
    }
    return result;
}

// Independently enumerate all partial pairings by first unused label.
// Discard pairs with alternating endpoints on the boundary.
struct Catalogue {
    Word order;
    Words entries;

    explicit Catalogue(const Word& cyclic) : order(cyclic) {
        Word labels = order;
        std::sort(labels.begin(), labels.end());
        enumerate(labels, "");
        std::sort(entries.begin(), entries.end());
        check(entries.at(0).empty() && entries.size() <= 128, "catalogue");
    }

    void enumerate(const Word& available, const Word& prefix) {
        if (available.empty()) { entries.push_back(prefix); return; }
        enumerate(available.substr(1), prefix);
        char a = available[0];
        for (std::size_t j = 1; j < available.size(); ++j) {
            char b = available[j];
            auto i = order.find(a), k = order.find(b);
            if (i > k) std::swap(i,k);
            auto between = [&](char c) { auto x = order.find(c); return i < x && x < k; };
            bool good = true;
            for (std::size_t u = 0; u < prefix.size(); u += 2)
                if (between(prefix[u]) != between(prefix[u+1])) good = false;
            if (good) enumerate(available.substr(1,j-1)+available.substr(j+1),
                                prefix+a+b);
        }
    }

    unsigned index(const Word& w) const {
        auto it = std::lower_bound(entries.begin(), entries.end(), w);
        check(it != entries.end() && *it == w, "word " + w);
        return static_cast<unsigned>(it - entries.begin());
    }

    Mask all() const {
        Mask m;
        for (unsigned i = 1; i < entries.size(); ++i) m.set(i);
        return m;
    }
};

const Catalogue cat[]{Catalogue(""),Catalogue("0"),Catalogue("01"),Catalogue("012"),Catalogue("0123"),Catalogue("01234"),Catalogue("012345"),Catalogue("0123456")};
const Words T{"01","02","12"},Q{"01","02","03","12","13","23","0123","0312"},I{"","01"};
struct Endpoints {
    std::array<char,128> mate{};
    bool add(const Word& labels, const Word& w) {
        for (std::size_t j = 0; j < w.size(); j += 2) {
            unsigned a = labels.at(w[j]-'0'), b = labels.at(w[j+1]-'0');
            if (mate[a] == static_cast<char>(b)) return false;
            unsigned l = mate[a] ? static_cast<unsigned>(mate[a]) : a;
            unsigned r = mate[b] ? static_cast<unsigned>(mate[b]) : b;
            mate[a] = mate[b] = 0;
            mate[l] = static_cast<char>(r);
            mate[r] = static_cast<char>(l);
        }
        return true;
    }
    void record(Mask& answer, const Catalogue& target) {
        Word w;
        for (unsigned i = 0; i < target.order.size(); ++i) {
            unsigned v = 'A'+i;
            if (!mate[v]) continue;
            unsigned u = static_cast<unsigned>(mate[v]);
            if (u < 'A' || u >= 'A' + target.order.size()) return;
            w.push_back(static_cast<char>('0'+i));
            w.push_back(static_cast<char>('0'+u-'A'));
            mate[u] = mate[v] = 0;
        }
        for (char x : mate) if (x) return;
        answer.set(target.index(w));
    }
};


// The three small strips. Number vertices 0,...,n-1 (green),
// 5,...,5+n (red), 10 (center) and, when used, 11 (parent).
// Each internal edge has its own label. A rim edge has label A, B, ...
struct Strip {
    struct Edge {
        int u, v;
        unsigned triangles;
    };
    vector<array<int,3>> faces;
    vector<int> boundary;
    vector<Edge> interior;
    array<int,12> degree{};
    array<bool,12> rim{};
    Words sides;
    vector<Mask> byOmission;

    Strip(int n, bool bridge) {
        check(n == 3 || (n == 4 && !bridge), "strip length");
        for (int i = 0; i < n; ++i) {
            faces.push_back({i,i+5,i+6});
            faces.push_back({10,i+5,i+6});
            if (i) faces.push_back({i-1,i,i+5});
        }
        if (bridge) {
            faces.push_back({10,11,5});
            faces.push_back({10,11,5+n});
        }
        boundary = {0,5,bridge ? 11 : 10,5+n};
        for (int i = n-1; i>0; --i) boundary.push_back(i);
        using Pair = pair<int,int>;
        map<Pair,char> labels;
        map<Pair,unsigned> incidence;
        for (unsigned i = 0; i < boundary.size(); ++i) {
            int a = boundary[i], b = boundary[(i+1)%boundary.size()];
            rim[a] = true;
            labels[minmax(a,b)] = char('A'+i);
        }
        for (unsigned i = 0; i < faces.size(); ++i) {
            auto face = faces[i];
            for (int j = 0; j < 3; ++j) {
                ++degree[face[j]];
                incidence[minmax(face[j],face[(j+1)%3])] |= 1u<<i;
            }
        }
        for (auto& entry : incidence) {
            auto edge = entry.first;
            unsigned f = entry.second;
            if (labels.count(edge)) check(__builtin_popcount(f)==1,"rim edge");
            else {
                check(__builtin_popcount(f)==2,"two-sided edge");
                labels[edge] = char('a'+interior.size());
                interior.push_back({edge.first,edge.second,f});
            }
        }
        for (auto face : faces) {
            Word name;
            for (int i = 0; i < 3; ++i)
                name += labels.at(minmax(face[i],face[(i+1)%3]));
            sides.push_back(name);
        }
        // A surviving triangle must use exactly two sides.
        byOmission.resize(1u << faces.size());
        paths(0,0,Endpoints{});
    }

    void paths(unsigned next, unsigned omit, const Endpoints& state) {
        if (next == faces.size()) {
            auto end = state;
            end.record(byOmission[omit],cat[boundary.size()]);
            return;
        }
        bool maySkip = __builtin_popcount(omit) < 2;
        unsigned more = omit | (1u<<next);
        for (const auto& e : interior)
            if ((e.triangles & more) == e.triangles) maySkip = false;
        if (maySkip) paths(next+1,more,state);
        for (const auto& choice : T) {
            auto end = state;
            if (end.add(sides[next],choice)) paths(next+1,omit,end);
        }
    }

    bool feasible(unsigned blocked) const {
        // Incoming edges of a site carry their incident face masks.
        array<array<unsigned,2>,12> at{};
        array<int,12> in{},out{};
        auto visit = [&](auto&& self, unsigned i, int count) -> bool {
            while (i < interior.size() && !(interior[i].triangles & blocked)) ++i;
            if (i == interior.size()) return true;
            Edge e = interior[i];
            for (int u : {e.u,e.v}) {
                int v = e.u+e.v-u;
                if (in[u]==2 || (in[u]==1 && !(at[u][0]&e.triangles))) continue;
                if (!rim[v] && out[v] >= degree[v]-3) continue;
                int heads = count + (rim[u] && in[u]==0);
                if (heads > int(boundary.size())-3) continue;
                at[u][in[u]++] = e.triangles;
                ++out[v];
                if (self(self,i+1,heads)) return true;
                --out[v];
                --in[u];
            }
            return false;
        };
        return visit(visit,0,0);
    }

    List minima() const {
        List tables;
        for (unsigned blocked = 0; blocked < byOmission.size(); ++blocked) {
            if (!feasible(blocked)) continue;
            Mask answer;
            for (unsigned omit = 0; omit < byOmission.size(); ++omit)
                if (!(blocked & omit)) answer.add(byOmission[omit]);
            tables.push_back(answer);
        }
        auto out = minimal(tables);
        sort(out.begin(),out.end());
        return out;
    }
};


// Cache the outcome of joining two variable tables to fixed pieces.
// Upper-case letters name exterior ports, lower-case letters seams.
using Piece = pair<Word,Words>;
struct Join {
    const Catalogue& target;
    vector<Piece> extras;
    vector<vector<Mask>> rules;
    vector<Word> seen;
    // Every seam occurs twice. On the second occurrence its use is
    // already fixed by the first piece. Check this before recursing.
    bool fits(unsigned i, const Endpoints& s, const Word& w) const {
        for (char digit : seen[i]) {
            unsigned side = extras[i].first[digit-'0'];
            if (bool(s.mate[side]) != (w.find(digit)!=Word::npos)) return false;
        }
        return true;
    }
    void assign(unsigned i, Endpoints s, Mask& out) {
        if (i==extras.size()) {
            s.record(out,target);
            return;
        }
        for (const Word& request : extras[i].second) {
            if (!fits(i,s,request)) continue;
            auto end = s;
            if (end.add(extras[i].first,request)) assign(i+1,end,out);
        }
    }
    Join(int n, Word left, Word right, vector<Piece> pieces)
        : target(cat[n]), extras(pieces) {
        Word labels = left+right;
        for (const auto& item : extras) {
            Word previous;
            for (unsigned i = 0; i < item.first.size(); ++i)
                if (labels.find(item.first[i])!=Word::npos) previous += char('0'+i);
            seen.push_back(previous);
            labels += item.first;
        }
        for (unsigned i = 0; i < labels.size(); ++i) {
            char v = labels[i];
            int expected = v>='A' && v<'A'+n ? 1 : 2;
            check(count(labels.begin(),labels.end(),v)==expected,"seam incidence");
        }
        for (int j = 0; j < n; ++j)
            check(labels.find(char('A'+j))!=Word::npos,"missing exterior side");
        auto& a = cat[left.size()].entries;
        auto& b = cat[right.size()].entries;
        rules.assign(a.size(),vector<Mask>(b.size()));
        for (unsigned i = 0; i < a.size(); ++i) {
            for (unsigned j = 0; j < b.size(); ++j) {
                Endpoints s;
                if (s.add(left,a[i]) && s.add(right,b[j]))
                    assign(0,s,rules[i][j]);
            }
        }
    }
    Mask apply(Mask x, Mask y) const {
        Mask out;
        x.each([&](int i) {
            if (out.size() == int(target.entries.size())-1) return;
            auto& row = rules[i];
            y.each([&](int j) { out.add(row[j]); });
        });
        return out;
    }
};
const Join& lookup(int n, Word a, Word b, const vector<Piece>& extras = {}) {
    static map<pair<int,Words>,Join> cache;
    Words key{a,b};
    for (const auto& piece : extras) {
        Word s = piece.first+":";
        for (const Word& w : piece.second) s += w+";";
        key.push_back(s);
    }
    return cache.try_emplace(make_pair(n,key),n,a,b,extras).first->second;
}
Mask unary(int n, Word left, Mask x, const vector<Piece>& extras = {}) {
    return lookup(n,left,"",extras).apply(x,{1,0});
}
Word rev(Word s) {
    reverse(s.begin(),s.end());
    return s;
}
Word serial(char a, int n) {
    Word s;
    for (int i = 0; i < n; ++i) s += char(a+i);
    return s;
}
Word line(Word sides, int d, int start) {
    return sides + serial('A'+start,d);
}
Piece column(char l, char r, int flag, char side) {
    Word w;
    w += l;
    w += r;
    return flag ? Piece{w+side,T} : Piece{w,I};
}

// Check sufficiency and derive all minimal sufficient tables.
bool singleTest(Mask x) {
    for (int i = 0; i < 5; ++i) {
        auto partner = [&](int d) {
            Word w;
            w += char('0'+i);
            w += char('0'+(i+d)%5);
            sort(w.begin(),w.end());
            return (x.low >> cat[5].index(w)) & 1;
        };
        for (int d = 1; d <= 4; ++d)
            if (!partner(d) && !partner(d%4+1)) return false;
    }
    return true;
}
Mask doubles() {
    Mask x;
    for (int i = 1; i <= 20; ++i)
        if (cat[5].entries.at(i).size()==4) x.set(i);
    return x;
}
const Mask D = doubles(), P = cat[5].all();
bool sufficient(Mask x) {
    return x.contains(D) && singleTest(x);
}
List standards() {
    Mask singles{P.low ^ D.low,0};
    List out;
    for (Bits s = singles.low; ; s = (s-1) & singles.low) {
        Mask x{D.low | s,0};
        if (singleTest(x)) out.push_back(x);
        if (s==0) break;
    }
    check(out.size()==51,"sufficient tables");
    auto result = minimal(out);
    check(result.size()==15,"sufficient minima");
    for (auto x : result) check(x.size()==17,"minimum cardinality");
    return result;
}

// Open strips have two lateral and two lower sides, then d rim sides.
// The order is left, lower-left, lower-right, right, reversed rim.
const Mask J = unary(4,"",{1,0},{{"ADu",T},{"BCu",T}});
const Mask S = cat[4].all();
const Join& concatenate(int a, int b, int f) {
    static const Join* memo[4][4][2]{};
    auto& cached = memo[a][b][f];
    if (!cached) {
        cached = &lookup(4+a+b+f,line("ABno",a,4+b+f),line("pnCD",b,4),
                         {column('o','p',f,'E'+b)});
    }
    return *cached;
}
Mask wrap(int d, Mask open, bool square) {
    Word name = line("AuvD",d,4);
    if (square) return unary(4+d,name,open,{{"uBCv",Q}});
    return unary(4+d,name,open,{{"uBe",T},{"vCe",T}});
}
const Join& ring(int a, int b, int f, int g) {
    check(a+b+f+g==5,"ring width");
    return lookup(5,"pqrk"+rev(serial('A',a)),"trql"+rev(serial('A'+a+f,b)),
                  {column('k','t',f,'A'+a),column('l','p',g,'E')});
}

struct Input {
    int d;
    Mask m;
    int arity;
};
vector<Input> red{{0,cat[3].all(),1},{1,S,1}};
Mask station(Input a) {
    return unary(4+a.d,line("AuD",a.d,4),a.m,{{"uBC",T}});
}


// Attach a triangle or square under a sequence of branches.
// 'outside' counts unused lower sides exposed on the new boundary.
Mask attach(const vector<Input>& piece, const vector<int>& flags,
            bool closed, bool square, int outside) {
    int d = 0, weight = 0;
    for (int i : flags) d += i;
    for (auto& a : piece) {
        d += a.d;
        weight += a.arity;
    }
    int n = (closed ? 0 : outside+2)+d;
    check(n <= 7 && weight+outside==(square?4:3),"bad pieces");
    Word base;
    vector<Piece> extra;
    vector<pair<Word,Mask>> assigned;
    int offset = 0;
    for (int i = 0; i < int(piece.size()); ++i) {
        const auto& a = piece[i];
        Word left = (!i && !closed) ? "A" : serial('p'+i,1);
        bool last = i+1==int(piece.size());
        Word right = (last && !closed) ? serial('B'+outside,1) : serial('t'+i,1);
        Word sides = serial('j'+base.size(),a.arity);
        base += sides;
        Word labels = left+sides+right+serial('A'+n-offset-a.d,a.d);
        offset += a.d;
        assigned.emplace_back(labels,a.m);
        if (i < int(flags.size())) {
            if (flags[i]) ++offset;
            extra.push_back(column(right[0],last?'p':char('q'+i),flags[i],'A'+n-offset));
        }
    }
    extra.emplace_back(base+rev(serial('B',outside)),square?Q:T);
    // Cache the two largest factors as the arguments of Join::apply.
    stable_sort(assigned.begin(),assigned.end(),
                [](const auto& a,const auto& b) { return a.second.size()>b.second.size(); });
    for (unsigned j = 2; j < assigned.size(); ++j) {
        auto& p = assigned[j];
        Words words;
        p.second.each([&](int i) { words.push_back(cat[p.first.size()].entries.at(i)); });
        extra.emplace_back(p.first,words);
    }
    const auto& op = lookup(n,assigned[0].first,assigned[1].first,extra);
    return op.apply(assigned[0].second,assigned[1].second);
}

// List all sequences and flag choices around a square or triangle.
// At a red triangular center two zero-width children are forbidden.
// At a square they must be separated by a flag.
template<class F>
void arrange(const vector<Input>& options, bool closed, int d,
             int arity, bool noNeighbors, const F& emit) {
    vector<Input> pieces;
    auto visit = [&](auto&& self, int remaining, int current) -> void {
        if (remaining) {
            for (const auto& a : options) {
                if (a.arity > remaining || current+a.d > d) continue;
                pieces.push_back(a);
                self(self,remaining-a.arity,current+a.d);
                pieces.pop_back();
            }
            return;
        }
        int n = int(pieces.size());
        check(n>=2,"short sequence");
        int count = closed ? n : n-1;
        for (int bits = 0; bits < (1<<count); ++bits) {
            if (current+__builtin_popcount(unsigned(bits)) != d) continue;
            vector<int> flags;
            bool ok = true;
            for (int i = 0; i < count; ++i) {
                int value = (bits>>i)&1;
                if (!pieces[i].d && !pieces[(i+1)%n].d && (noNeighbors || !value))
                    ok = false;
                flags.push_back(value);
            }
            if (ok) emit(pieces,flags);
        }
    };
    visit(visit,arity,0);
}
void buildRed() {
    for (int i : {0,1}) {
        Mask x = attach({red[i],red[1-i]},{1},false,false,1);
        check(x.size()==16 && !sufficient(x),"terminal");
        red.push_back({2,x,1});
    }
    for (Mask x : standards()) red.push_back({2,x,1});
    check(red.size()==19,"red branch count");
}


// A tag stores width, capped weight and two end types.
// 0 positive width letter, 1 S, 2 one J, 3 two consecutive J.
// Prefixes with a run of three J are handled separately.
using Tag = array<int,4>;
using Family = map<Tag,List>;
bool insert(List& a, Mask x) {
    check(x.size()>0 && !(x.low&1),"empty table or empty request");
    for (Mask y : a) if (x.contains(y)) return false;
    a.erase(remove_if(a.begin(),a.end(),[&](Mask y){ return y.contains(x); }),a.end());
    a.push_back(x);
    return true;
}
struct Entry {
    Tag tag;
    Mask table;
    bool letter;
};
struct Grammar {
    Family letters, prefixes;
    List open[3], ordinary[3];
    vector<Entry> todo;

    void add(Tag tag, Mask x, bool letter) {
        if (insert((letter?letters:prefixes)[tag],x)) todo.push_back({tag,x,letter});
    }
    void branch(int d, Mask x) {
        check(d==1 || d==2,"branch width");
        add({d,2,0,0},x,true);
    }
    void append(const Entry& initial, const Entry& next) {
        auto [a,c,l,r] = initial.tag;
        auto [b,h,k,e] = next.tag;
        if (a+b>3 || (r==3 && k==2)) return;
        int left = (l==2 && c==1 && k==2) ? 3 : l;
        int right = (r==2 && e==2) ? 3 : e;
        for (int f = (r && k); f<=1 && a+b+f<=3; ++f) {
            Mask x = concatenate(a,b,f).apply(initial.table,next.table);
            add({a+b+f,min(5,c+h),left,right},x,false);
        }
    }
    void generate(const List& three, const List& bridged) {
        add({0,1,2,2},J,true);
        add({0,2,1,1},S,true);
        for (const auto& a : red) if (a.d) add({a.d,1,0,0},station(a),true);
        for (int d : {1,2}) {
            arrange(red,false,d,2,false,[&](const auto& pieces,const auto& f) {
                branch(d,attach(pieces,f,false,true,2));
            });
        }
        for (Mask x : bridged) branch(2,x);
        for (Mask x : three) {
            insert(open[2],x);
            branch(2,wrap(2,x,true));
        }
        vector<Entry> oldPrefixes, oldLetters;
        for (unsigned i = 0; i < todo.size(); ++i) {
            auto a = todo[i];
            const auto& now = (a.letter ? letters : prefixes).at(a.tag);
            if (find(now.begin(),now.end(),a.table)==now.end()) continue;
            if (a.letter) {
                add(a.tag,a.table,false);
                for (const auto& b : oldPrefixes) append(b,a);
                oldLetters.push_back(a);
            } else {
                int d = a.tag[0], cost = a.tag[1];
                if (d<=2 && cost>=3 && insert(ordinary[d],a.table)) {
                    branch(d,wrap(d,a.table,false));
                    if (insert(open[d],a.table)) branch(d,wrap(d,a.table,true));
                }
                for (const auto& b : oldLetters) append(a,b);
                oldPrefixes.push_back(a);
            }
        }
        int count[4]{};
        for (auto& row : prefixes) count[row.first[0]] += int(row.second.size());
        cout << "prefixes";
        for (int n : count) cout << ' ' << n;
        cout << "\nopen " << open[1].size() << ' ' << open[2].size()
             << "\nbranches " << letters.at({1,2,0,0}).size() << ' '
             << letters.at({2,2,0,0}).size() << endl;
    }
};
struct Stats {
    int tested = 0, full = 0, minimum = 20;
    map<Bits,int> exceptional;
    void test(Mask x) {
        ++tested;
        check(!(x.low&1),"empty word");
        if (x==P) ++full;
        else {
            if (!sufficient(x)) {
                cerr << "failed on test " << tested << ", missing";
                for (int i = 1; i <= 20; ++i)
                    if (!(x.low&(Bits(1)<<i))) cerr << ' ' << cat[5].entries[i];
                cerr << endl;
                throw runtime_error("insufficient table");
            }
            minimum = min(minimum,x.size());
            if (x.size()<=18) ++exceptional[x.low];
        }
    }
    void report(const char* label,int count,int complete,int least) const {
        check(tested==count && full==complete && minimum==least,"center statistics");
        cout << label << ' ' << tested << " full " << full << " least "
             << minimum << endl;
        for (auto p : exceptional) {
            cout << "  " << p.second << " missing";
            for (int i=1; i<=20; ++i) if (!(p.first&(Bits(1)<<i))) cout << " " << cat[5].entries[i];
            cout << endl;
        }
    }
};


// Two red chord branches together can carry the whole disk.
// Rotate or reflect so the last joint has a flag.
void shortChord() {
    int tests = 0;
    for (const auto& a : red) for (const auto& b : red) {
        if (a.d<1 || b.d!=2) continue;
        const auto& op = a.d==1 ?
            lookup(5,"pqrA","tqsDC",{{"rtB",T},{"spE",T}}) :
            lookup(5,"pqrBA","rqsDC",{{"spE",T}});
        check(op.apply(a.m,b.m)==P,"short red chord");
        ++tests;
    }
    check(tests==306,"red chord count");
    cout << "red chord " << tests << " full" << endl;
}

void fixedCenters(const Grammar& grammar) {
    Stats triangles,virtualRed,virtualBlue;
    arrange(red,true,5,3,true,[&](const auto& pieces,const auto& flags) {
        triangles.test(attach(pieces,flags,true,false,0));
    });
    triangles.report("triangle",3933,3933,20);
    for (const auto& a : red) for (const auto& b : red) if (a.d && b.d) {
        for (int i : {0,1}) for (int j : {0,1}) {
            int k = 5-a.d-b.d-i-j;
            if (k<0 || k>1) continue;
            const auto& op = lookup(5,line("lqr",a.d,5-i-a.d),line("stw",b.d,k),
                {column('a','l',i,'E'),column('r','s',j,'A'+b.d+k),
                 column('w','b',k,'A'),{"aqtb",Q}});
            virtualRed.test(op.apply(a.m,b.m));
        }
    }
    virtualRed.report("red square",970,970,20);
    auto options = red;
    for (int d : {1,2})
        for (Mask x : grammar.open[d]) options.push_back({d,x,2});
    arrange(options,true,5,4,false,[&](const auto& pieces,const auto& flags) {
        virtualBlue.test(attach(pieces,flags,true,true,0));
    });
    virtualBlue.report("blue square",365266,365246,19);
}

// Fits a cyclic join when neither side starts with three J.
bool permitted(int right, int left, int flag) {
    if (right && left && !flag) return false;
    return !(right>=2 && left>=2 && right+left>=5);
}
void ordinaryCenter(const Family& prefixes) {
    Stats tests;
    for (auto& left : prefixes) for (auto& right : prefixes) {
        auto [a,u,l,r] = left.first;
        auto [b,v,s,t] = right.first;
        int f = 2-a, g = 3-b;
        if (f<0 || f>1 || g<0 || g>1 || u+v<5) continue;
        if (!permitted(r,s,f) || !permitted(t,l,g)) continue;
        const auto& op = ring(a,b,f,g);
        for (Mask y : right.second) {
            vector<Mask> withY(op.rules.size());
            for (unsigned i = 0; i < withY.size(); ++i)
                y.each([&](int j) { withY[i].add(op.rules[i][j]); });
            for (Mask x : left.second) {
                Mask m;
                x.each([&](int i){ m.add(withY[i]); });
                tests.test(m);
            }
        }
    }
    tests.report("ordinary",4163248,4160297,19);
}

void longRuns(const Family& prefixes, const List& strips, int n) {
    Stats tests;
    for (const auto& entry : prefixes) {
        auto [d,c,l,r] = entry.first;
        if (n+c<5 || (n==3 && (l>=2 || r>=2))) continue;
        if (n==4 && c==1 && d==0) continue;  // five ordinary J, below
        for (int f = (l>0); f <= 1; ++f) {
            int g = 5-(n-1)-d-f;
            if (g<(r>0) || g>1) continue;
            const auto& op = ring(n-1,d,f,g);
            for (Mask x : strips) for (Mask y : entry.second) {
                Mask result = op.apply(x,y);
                if (result.size()<19)
                    check(n==3 && d==2 && c==2 && l==0 && r==0 && f+g==1 &&
                          result.size()==18,
                          "position of exceptional tables");
                tests.test(result);
            }
        }
    }
    if (n==3) tests.report("run of three",26191,26041,18);
    else tests.report("run of four",7878,7778,19);
}
// A complementary strip of weight and width two with positive
// ends consists either of two stations or of a single blue child.
// In the latter case re-center it at that child.
void moveCenter(const List& three, const List& bridged) {
    Mask y = station(red.at(1));
    Mask pair = concatenate(1,1,0).apply(y,y);
    int total = 0, partial = 0;
    for (int f : {0,1}) {
        const auto& rule = ring(2,2,f,1-f);
        for (Mask a : three) {
            check(rule.apply(a,pair)==P,"two width-one stations");
            ++total;
            for (Mask b : bridged) {
                Mask m = rule.apply(a,b);
                check(sufficient(m) && m.size()>=19,"two three-station runs");
                ++total;
                if (!(m==P)) ++partial;
            }
        }
    }
    check(total==374 && partial==8,"move counts");
    cout << "moving the center " << total << " full " << total-partial
         << " least 19" << endl;
}
void allFive(const List& four) {
    // Fix one cut for all singles. For double pairs one may choose
    // the starting point anew, independently of all blocked sides.
    Mask common = P;
    vector<Bits> losses;
    for (Mask x : four) {
        Mask outer = ring(3,0,1,1).apply(x,J);
        check(singleTest(outer),"singles on five ordinary stations");
        Bits lost = (P.low ^ outer.low) & ~D.low;
        check(__builtin_popcountll(lost)<=2,"at least eight singles");
        if (__builtin_popcountll(lost)==2 && find(losses.begin(),losses.end(),lost)==losses.end())
            losses.push_back(lost);
        common.low &= outer.low;
    }
    check(losses.size()==3,"pairs of lost singles");
    for (Bits lost : losses) {
        cout << "ring may miss";
        for (int i=1; i<=20; ++i)
            if (lost&(Bits(1)<<i)) cout << ' ' << cat[5].entries[i];
        cout << endl;
    }
    Mask rotations;
    Word order = "ABCDE";
    for (int i = 0; i < 5; ++i) {
        rotations.add(unary(5,order,common));
        rotate(order.begin(),order.begin()+1,order.end());
    }
    check(common.size()==12 && rotations.contains(D),"doubles on five ordinary stations");
    cout << "five ordinary stations " << common.size()
         << " common requests, rotations cover all doubles" << endl;
}
}
int main() {
    buildRed();
    shortChord();
    List three = Strip(3,false).minima(), four = Strip(4,false).minima();
    List bridged = Strip(3,true).minima();
    check(three.size()==11 && four.size()==26 && bridged.size()==16,"strip counts");
    cout << "strips " << three.size() << ' ' << four.size()
         << ' ' << bridged.size() << endl;
    Grammar grammar;
    grammar.generate(three,bridged);
    allFive(four);
    moveCenter(three,bridged);
    longRuns(grammar.prefixes,three,3);
    longRuns(grammar.prefixes,four,4);
    ordinaryCenter(grammar.prefixes);
    fixedCenters(grammar);
    cout << "all center tests passed" << endl;
}
