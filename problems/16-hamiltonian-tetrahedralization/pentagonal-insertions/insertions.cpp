// Reproduce the marked strip and seven-port computations.
// The catalogue, endpoint algorithm, products and sector checks are adapted
// from polygon-blocks/sectors2.cpp, open-mathematics revision 52d968c4.
// A matching is a string of pairs.  Bit zero is the empty matching.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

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

void put(List& out, const List& a) { out.insert(out.end(), a.begin(), a.end()); }
List counted(const char *name, List a, std::size_t size) {
    std::cout << name << ' ' << a.size() << '\n' << std::flush;
    check(a.size() == size, std::string("cardinality of ") + name);
    return a;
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
const Catalogue c2("01"), c3("012"), c5("02431"), c6("012543"), c7("0126543");
const Words triangle{"01","02","12"};
const Words column[2]{{"","01","23","0123"}, {"02","03","12","13","0123"}};

// The outstanding endpoints are an involution.  Adding a path ab
// concatenates two existing paths, extends one of them, or starts a
// new one. Closing a cycle makes this choice unusable.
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
Mask product(const Catalogue& target, const Word& u, const Words& a,
             const Word& v, const Words& b, const Word& z="", const Words& c={""}) {
    Mask answer;
    for (const auto& x : a) for (const auto& y : b) for (const auto& t : c) {
        Endpoints s;
        if (s.add(u,x) && s.add(v,y) && s.add(z,t)) s.record(answer,target);
    }
    return answer;
}

struct Operator {
    using Row = std::array<Mask,128>;
    std::vector<Row> rows;
    Operator(const Catalogue& target, const Catalogue& a, const Word& u,
             const Catalogue& b, const Word& v, const Word& entry="")
            : rows(a.entries.size()) {
        Words extra = entry.empty() ? Words{""} : triangle;
        for (unsigned i = 0; i < a.entries.size(); ++i)
            for (unsigned j = 0; j < b.entries.size(); ++j)
                rows[i][j] = product(target,u,{a.entries[i]},v,{b.entries[j]},entry,extra);
    }

    Row half(Mask b) const {
        Row r{};
        for (unsigned i=0; i<rows.size(); ++i)
            b.each([&](int j) { r[i].add(rows[i][j]); });
        return r;
    }
    static Mask apply(Mask a, const Row& r) {
        Mask result;
        a.each([&](int i) { result.add(r[i]); });
        return result;
    }
    List operator()(const List& a, const List& b) const {
        // Minimize in batches to keep the working memory small. Inclusion
        // commutes with all extensions, so early minimization is valid.
        List raw, out;
        for (Mask y : b) {
            auto r = half(y);
            if (a.size()<250) {
                for (Mask x : a) raw.push_back(apply(x,r));
            } else {
                std::array<std::array<Mask,256>,16> chunk{};
                for (int j=0; j<16; ++j)
                    for (unsigned k=1; k<256; ++k) {
                        Mask m=chunk[j][k&(k-1)];
                        m.add(r[8*j+__builtin_ctz(k)]);
                        chunk[j][k]=m;
                    }
                for (Mask x : a) {
                    Mask z;
                    for (int j=0; j<8; ++j) {
                        z.add(chunk[j][(x.low>>(8*j))&255]);
                        z.add(chunk[j+8][(x.high>>(8*j))&255]);
                    }
                    raw.push_back(z);
                }
            }
            if (raw.size() > 65536) {
                put(out,minimal(std::move(raw)));
                raw.clear();
            }
        }
        put(out,minimal(std::move(raw)));
        return minimal(std::move(out));
    }
};

Mask shift(Mask a) {
    Mask b;
    a.each([&](int j) {
        Endpoints s;
        check(s.add("DEFABCG",c7.entries.at(j)), "reflection");
        s.record(b,c7);
    });
    check(b.size() == a.size(), "size after reflection");
    return b;
}
List reflected(List a) {
    auto n = a.size();
    for (std::size_t i=0; i<n; ++i) a.push_back(shift(a[i]));
    return minimal(std::move(a));
}

List input(std::size_t size) {
    std::size_t n=0;
    std::cin >> n;
    check(n == size, "arm input size");
    List x(n);
    for (auto& m : x) {
        std::cin >> m.low;
        check(bool(std::cin) && m.size() > 0 && c6.all().contains(m), "arm input");
    }
    check(minimal(x).size() == n, "redundant arm");
    return x;
}

const Catalogue c4("0231"), cyclic5("01234");
const Words full5(cyclic5.entries.begin()+1, cyclic5.entries.end());
const Words slit5(c5.entries.begin()+1, c5.entries.end());
const Words leaf5{"23","24","34","0123","0124","0134"};
const Mask identity = product(c6,"AD",{"","01"},"BE",{"","01"},"CF",{"","01"});
const Mask P = product(c6,"ADBE",column[1],"CF",{"","01"});
const Mask D = product(c6,"BCFEu",full5,"ADu",triangle);

Words read6(Mask x) {
    Words w;
    x.each([&](unsigned i){ w.push_back(c6.entries.at(i)); });
    return w;
}
bool covers(const List& family, Mask x) {
    return std::any_of(family.begin(),family.end(),[=](Mask m){return x.contains(m);});
}
bool equal_lists(List x, List y) {
    std::sort(x.begin(),x.end());
    std::sort(y.begin(),y.end());
    return x == y;
}
List unite(List x, const List& y) {
    put(x,y);
    return minimal(std::move(x));
}

struct State {
    int weight, width;
    bool first, last, marked, pure;
    std::array<int,6> key() const { return {weight,width,first,last,marked,pure}; }
    bool operator<(State b) const { return key() < b.key(); }
};
struct Bound { State state; Mask mask; };
struct Profiles {
    List ordinary, marked, bridges;
    List bare2, bare3, bare4, right3, both3;
};

Profiles strips(const List& k, const List& t, const Operator& multiply) {
    Mask leaf = product(c6,"ADBEu",leaf5,"CFu",triangle);
    Mask wide = product(c6,"ADBEu",slit5,"CFu",triangle);
    check(D.low==1016477561890354ULL && D.size()==32,"marked letter");
    List big;
    constexpr int expected[6][3] = {
        {1192,976922,8}, {1225,1023564,12}, {1237,1043486,20},
        {1271,1092502,22}, {1275,1101042,23}, {1276,1104459,23}
    };
    for (unsigned round=0; ; ++round) {
        check(round<6,"marked bridges did not stabilize");
        std::vector<Bound> letters{
            {{1,0,true,true,false,true},leaf},
            {{1,2,false,false,false,false},wide},
            {{2,1,true,true,true,false},D}
        };
        for (auto m : k) letters.push_back({{2,2,false,false,false,false},m});
        for (auto m : t) letters.push_back({{3,2,false,false,false,false},m});
        for (auto m : big) letters.push_back({{2,2,false,false,true,false},m});

        // The suffix includes the column immediately before its letter.
        struct Suffix { State state; int step; Operator::Row row; };
        std::vector<Suffix> suffixes[2];
        for (auto [s,x] : letters) {
            auto base=multiply.half(x);
            auto preceded=multiply.half(Operator::apply(P,base));
            for (int flag : {0,1}) {
                if (!flag || !s.first) suffixes[flag].push_back({s,0,base});
                suffixes[flag].push_back({s,1,preceded});
            }
        }
        auto extend = [&](State u, Mask x, auto use) {
            for (const Suffix& letter : suffixes[u.last]) {
                State v=letter.state;
                State next{std::min(4,u.weight+v.weight),
                           std::min(2,u.width+letter.step+v.width),
                           u.first,v.last,u.marked||v.marked,u.pure&&v.pure};
                use(next,Operator::apply(x,letter.row));
            }
        };
        std::map<State,List> rows;
        std::vector<Bound> queue;
        auto offer = [&](State s, Mask x) {
            auto& row=rows[s];
            if (covers(row,x)) return;
            auto superset=[=](Mask m){ return m.contains(x); };
            row.erase(std::remove_if(row.begin(),row.end(),superset),row.end());
            row.push_back(x);
            queue.push_back({s,x});
        };
        for (auto [s,x] : letters) offer(s,x);
        for (std::size_t i=0; i<queue.size(); ++i) {
            auto [s,x]=queue[i];
            const auto& row=rows.at(s);
            if (std::find(row.begin(),row.end(),x)!=row.end()) extend(s,x,offer);
        }

        // Test every initial and one-step inclusion against the final rows.
        int tests=0, states=0;
        auto confirm=[&](State s, Mask x) {
            check(covers(rows.at(s),x),"word closure");
            ++tests;
        };
        for (auto [s,x] : letters) confirm(s,x);
        Profiles r;
        r.bridges=big;
        for (const auto& [s,row] : rows) for (Mask x : row) {
            ++states;
            extend(s,x,confirm);
            if (s.pure || s.weight<2) continue;
            r.bare2.push_back(x);
            if (s.weight>=3) {
                r.bare3.push_back(x);
                for (Mask end : {P,identity}) if (!s.last || end==P) {
                    Mask right=Operator::apply(x,multiply.half(end));
                    r.right3.push_back(right);
                    for (Mask start : {P,identity}) if (!s.first || start==P) {
                        r.both3.push_back(Operator::apply(start,multiply.half(right)));
                    }
                }
            }
            if (s.weight>=4) r.bare4.push_back(x);
            if (!s.marked) {
                r.ordinary.push_back(x);
                continue;
            }
            r.marked.push_back(x);
            check(s.width==2 || (s.width==1 && s.weight==2 && x==D),"marked width");
            if (s.weight>=3)
                r.bridges.push_back(product(c6,"ABuDEv",read6(x),"uCx",triangle,"vFx",triangle));
            if (s.weight>=4)
                check(product(c5,"ACuBDv",read6(x),"uvE",triangle)==c5.all(),"marked root");
        }
        r.bridges=minimal(r.bridges);
        r.marked=minimal(r.marked);
        r.ordinary=minimal(r.ordinary);
        std::cout << "Round " << round+1 << ", prefixes " << states << ", tests "
                  << tests << ", bridges " << r.bridges.size() << std::endl;
        check(states==expected[round][0] && tests==expected[round][1] &&
              int(r.bridges.size())==expected[round][2],"prefix counts");
        if (equal_lists(r.bridges,big)) {
            check(round==5 && r.ordinary.size()==724 && r.marked.size()==31,"arm counts");
            return r;
        }
        big=r.bridges;
    }
}

// Enumerate allowable third matchings at each ordered pair of first
// matchings, separately for the three possible single pairs. Then combine
// whole tables by union. A third table must meet each surviving list.
void blue_triangle(const List& base, const List& strict, bool side) {
    const List& ends=side ? strict : base;
    const Word a1=side ? "abAcdu" : "abucdv";
    const Word a2=side ? "cdvefg" : "cdwefz";
    const Word a3=side ? "efhabB" : "eftaby";
    const Word t1=side ? "uvi" : "uyA";
    const Word t2=side ? "ghj" : "vwB";
    const Word t3=side ? "ijC" : "ztC";
    Operator::Row supports[3][51]{};
    for (int i=1; i<=50; ++i) for (int j=1; j<=50; ++j) {
        Endpoints state;
        if (!state.add(a1,c6.entries[i]) || !state.add(a2,c6.entries[j])) continue;
        for (int k=1; k<=50; ++k) {
            auto current=state;
            if (!current.add(a3,c6.entries[k])) continue;
            Mask total;
            for (const auto& a : triangle)
                for (const auto& b : triangle)
                    for (const auto& c : triangle) {
                        auto x=current;
                        if (x.add(t1,a) && x.add(t2,b) && x.add(t3,c)) x.record(total,c3);
                    }
            total.each([&](unsigned y) {
                check(y>0 && y<=3,"pair");
                supports[y-1][i][j].set(k);
            });
        }
    }
    for (auto& source : supports) {
        List expect;
        for (Mask v : base) {
            Operator::Row good{};
            for (int i=1; i<=50; ++i) good[i]=Operator::apply(v,source[i]);
            for (Mask x : ends) expect.push_back(Operator::apply(x,good));
        }
        for (Mask q : minimal(expect)) for (Mask z : ends)
            check(q.low&z.low,"triangle opening");
    }
    std::cout << (side ? "Side" : "Central") << " triangle cases "
              << ends.size()*base.size()*ends.size() << std::endl;
}

void openings(Profiles r, const List& single, const Operator& multiply) {
    List enhanced=r.bare2;
    for (unsigned j=0; j<single.size(); ++j) {
        auto a=single[j];
        r.bare2.push_back(a);
        if (j>=1) {
            r.bare3.push_back(a);
            auto right=Operator::apply(a,multiply.half(P));
            r.right3.push_back(right);
            r.both3.push_back(Operator::apply(P,multiply.half(right)));
        }
        if (j>=2) r.bare4.push_back(a);
        if (j==1) a.set(c6.index("031245"));
        if (j==2) {
            a.set(c6.index("0412"));
            a.set(c6.index("1345"));
        }
        enhanced.push_back(a);
    }
    auto low=counted("Bare weight two",minimal(r.bare2),419);
    auto mid=counted("Bare weight three",minimal(r.bare3),387);
    auto high=counted("Bare weight four",minimal(r.bare4),166);
    List unit{identity,P};
    auto frame=[&](const List& row){ return multiply(multiply(unit,row),unit); };
    auto framed3=counted("Any ends, weight three",frame(mid),354);
    auto framed4=counted("Any ends, weight four",frame(high),191);
    auto first=counted("Left end, weight two",multiply(unit,low),381);
    auto strict=counted("Left end, strict corner",multiply(unit,enhanced),387);
    auto right=counted("Right end forced at flag",minimal(r.right3),327);
    auto both=counted("Both ends forced at flags",minimal(r.both3),226);

    for (Mask m : framed4)
        check(product(c3,"uvBxyC",read6(m),"uxvyA",leaf5)==c3.all(),"one blue opening");
    Operator bridge(c3,c6,"xyAvzi",c6,"vzjxyB","ijC");
    for (Mask m : bridge(mid,framed3))
        check(m==c3.all(),"blue bridge opening");
    for (Mask m : both) {
        // Unselected red B opening in cyclic order ay,yh,hz,zb,ba.
        auto row=read6(m);
        Mask table=product(cyclic5,"vABzDC",row,"vzE",triangle);
        bool single_pair=false;
        table.each([&](int i){ single_pair |= cyclic5.entries[i].size()==2; });
        check(single_pair,"B opening");
        // Replaced red B just under an absent top face.
        check(product(c3,"AuvBwx",row,"uvxwC",full5)==c3.all(),"B top");
        // Expose one contact on each side of a cut. The original
        // three exterior contacts are single lowercase names, hence unused.
        Mask closed;
        for (char name : Word("uvwx")) {
            Word a="puvqwx", b="uvxwt";
            a.at(a.find(name))='A';
            b.at(b.find(name))='B';
            closed.add(product(c2,a,row,b,full5));
        }
        check(closed==c2.all(),"cycle at B");
    }
    for (Mask m : right)
        check(product(c4,"BDtvwu",read6(m),"Avx",triangle,"Ctuwx",full5)==c4.all(),
              "B neighboring green column");
    blue_triangle(first,strict,false);
    blue_triangle(first,strict,true);
}

void check_products() {
    check(c6.entries.size()==51 && c7.entries.size()==127,"word counts");
    for (std::size_t i=1; i<c6.entries.size(); ++i) {
        Word w;
        std::cin >> w;
        check(w==c6.entries[i],"word order");
    }
    List k=input(286), t=input(121), pure=input(33), small=input(5);
    unsigned n=0;
    std::cin >> n;
    check(n==10,"single-omission input length");
    List single(n);
    for (Mask& x : single) {
        std::cin >> x.low;
        check(bool(std::cin) && x.size()>0 && c6.all().contains(x),"single-omission input");
    }
    std::cin >> std::ws;
    check(std::cin.eof(),"unexpected input");
    Operator multiply(c6,c6,"ABCuvw",c6,"uvwDEF");
    auto r=strips(k,t,multiply);
    openings(r,single,multiply);

    List e;
    for (const auto& x : column) e.push_back(product(c7,"ADBE",x,"CFG",triangle));
    Operator append(c7,c7,"ABCuvwG",c6,"uvwDEF"),
             prepend(c7,c6,"ABCuvw",c7,"uvwDEFG"),
             join(c7,c7,"ABCuvwi",c7,"uvwDEFj","ijG"),
             seal(c6,c7,"ABCuvwi",c7,"uvwDEFi");
    auto strong=counted("Ordinary strong",unite(r.ordinary,pure),681);
    auto b=counted("All ordinary arms",unite(strong,small),503);
    auto test_triangle=[&](const List& other, int n) {
        auto via=join(append(e,r.marked),e);
        auto row=counted("Triangle with marked arm",seal(append(via,other),e),n);
        for (Mask m : row) check(covers(t,m),"marked triangle");
    };
    test_triangle(b,11);
    test_triangle(r.marked,6);
    b=counted("Enlarged arms",unite(b,r.marked),507);
    strong=counted("Enlarged strong",unite(strong,r.marked),669);
    List u=counted("U",append(e,b),523);
    List d0=counted("D0",join(u,e),531), d=d0, l, v;
    constexpr int sizes[][3]={{1649,2162,1767},{2145,2538,1917},
                              {2178,2546,1921},{2178,2546,1921}};
    for (int cycle=0; ; ++cycle) {
        check(cycle<4,"sector closure did not stabilize");
        v=counted("V",append(d,b),sizes[cycle][0]);
        List a=join(u,d);
        put(a,join(v,d));
        l=counted("L",reflected(a),sizes[cycle][1]);
        List merged=d;
        put(merged,l);
        merged=counted("D",minimal(std::move(merged)),sizes[cycle][2]);
        if (merged.size()==d.size()) {
            std::sort(merged.begin(),merged.end());
            std::sort(d.begin(),d.end());
            if (merged==d) {
                check(cycle==3,"diagonal stages");
                break;
            }
        }
        d=std::move(merged);
    }
    for (Mask x : l) check(std::any_of(d.begin(),d.end(),
        [&](Mask p){ return x.contains(p); }),"incomplete diagonal closure");

    for (Mask m : d)
        check(std::binary_search(d.begin(),d.end(),shift(m)),"diagonal reflection");
    for (const auto& family : {b,strong}) for (Mask m : family) {
        Mask reverse;
        m.each([&](int i){
            Endpoints path;
            check(path.add("DEFABC",c6.entries.at(i)),"arm reflection");
            path.record(reverse,c6);
        });
        check(std::find(family.begin(),family.end(),reverse)!=family.end(),
              "arm reflection invariance");
    }
    auto verify=[&](const Word& label, const List& family, bool available) {
        int exceptional=0;
        for (Mask m : family) {
            if (!std::any_of(t.begin(),t.end(),[&](Mask p){ return m.contains(p); }))
                ++exceptional;
        }
        std::cout << label << ", minimal tables " << family.size()
                  << ", without a triangle bound " << exceptional << std::endl;
        check(!available || exceptional==0,"diagonal test "+label);
    };
    List ends=join(u,d);
    verify("ear", seal(append(ends,b),e),true);
    verify("diagonal, middle arm long or mixed",seal(append(d,strong),d),true);
    List zero{e[0]};
    std::array<List,5> source{
        join(append(zero,small),e),
        join(append(zero,strong),e),
        join(append(zero,b),d),
        join(v,e),
        join(v,d)
    };
    auto flip=[](List list){
        for (auto& m : list) m=shift(m);
        return list;
    };
    for (unsigned i=0; i<source.size(); ++i) {
        auto a=append(source[i],small);
        constexpr unsigned sizes[]={10,793,1140,1277,319};
        check(source[i].size()==sizes[i],"category");
        std::cout << "Category " << i << ' ' << source[i].size() << std::endl;
        for (unsigned j=0; j<=i; ++j) {
            Word tag=std::to_string(i)+"/"+std::to_string(j);
            bool exception=(i==0 || i==3) && (j==0 || j==3);
            verify(tag,seal(a,flip(source[j])),!exception);
        }
    }

    {
        auto before=[&](const List& row) { return join(append(row,small),e); };
        List f=before(before(zero));
        for (;;) {
            auto g=before(f);
            put(g,f);
            g=minimal(std::move(g));
            std::sort(f.begin(),f.end());
            std::sort(g.begin(),g.end());
            if (g==f) break;
            f=std::move(g);
        }
        f=counted("Fan prefixes",f,190);
        auto bits=[](Words words) {
            Mask x;
            for (const auto& w:words) x.set(c6.index(w));
            return x;
        };
        auto invariant=[](const List& family) {
            for (Mask m : family) {
                Mask reflected;
                m.each([&](int j) {
                    Endpoints s;
                    check(s.add("DEFABC",c6.entries.at(j)),"six-port reversal");
                    s.record(reflected,c6);
                });
                check(std::find(family.begin(),family.end(),reflected)!=family.end(),"reflection");
            }
        };
        invariant(t);
        invariant(small);
        Mask common=bits({"1425"}), other=bits({"0415"}), reverse=bits({"1324"});
        auto covered=[&](Mask x) {
            return std::any_of(t.begin(),t.end(),[&](Mask y){return x.contains(y);});
        };
        Mask all=c6.all();
        check(covered({all.low^common.low,0}),"their union");
        auto apply=[](const Operator& op,Mask m, Mask n) {
            return Operator::apply(m,op.half(n));
        };
        // Replace a single station or column by its actual two triangle
        // incidences. The empty word marks just one missing triangle.
        Words gap{""},wire{"","01"};
        Mask j=product(c6,"AD",wire,"BEu",triangle,"CFu",triangle);
        auto arm=[&](bool top, bool bottom) {
            Mask p=product(c6,"ADu",top?gap:triangle,"BEu",bottom?gap:triangle,
                           "CF",wire);
            return apply(multiply,apply(multiply,j,p),j);
        };
        Mask missingS=product(c7,"ADu",triangle,"BEu",gap,"CFG",triangle);
        Mask intact=arm(false,false);
        auto exit=[&](Mask pref,Mask first,Mask col,Mask last) {
            Mask x=apply(append,pref,first);
            x=apply(join,x,col);
            x=apply(append,x,last);
            return apply(seal,x,e[0]);
        };
        unsigned tested=0, need=0, reversed=0;
        for (Mask pref : f) for (Mask first : small) for (int i : {0,1}) for (Mask last : small) {
            ++tested;
            Mask h=exit(pref,first,e[i],last);
            if (covered(h)) continue;
            Mask absent{all.low&~h.low,0};
            if (absent.low==(common.low|reverse.low)) {
                ++reversed;
                continue;
            }
            ++need;
            check(absent.low==(common.low|other.low) && i==1,"unexpected fan case");
            for (Mask z : {exit(pref,arm(true,false),e[1],intact),
                           exit(pref,arm(false,true),e[1],intact),
                           exit(pref,intact,missingS,intact)}) {
                check(z.contains(absent),"missing single-omission repair");
            }
        }
        std::cout << "Fan products " << tested << ", repaired " << need
                  << ", reversed " << reversed << std::endl;
        check(tested==9500 && need==2 && reversed==2,"fan counts");
    }

    List side=counted("side",prepend(b,v),703);
    for (Mask x : side) {
        Words ws;
        x.each([&](int i){ ws.push_back(c7.entries.at(i)); });
        for (const auto& col : column)
            check(product(c3,"abAcdBC",ws,"acbd",col)==c3.all(),"side opening");
    }
    List f, h=d;
    put(h,e);
    for (Mask x : h) {
        Mask z;
        x.each([&](int i) {
            const auto& w=c7.entries.at(i);
            if (w.find('6')==Word::npos) z.set(c6.index(w));
        });
        f.push_back(z);
    }
    f=counted("F",minimal(f),330);
    List g=counted("G",multiply(multiply(b,f),b),377);
    List a=counted("A",append(h,b),1842);
    List c=counted("C",append(h,g),1833);
    Operator cyclic(c2,c7,"abcdefA",c7,"defabcB");
    for (Mask x : cyclic(a,c)) check(x==c2.all(),"central opening");
}
} // namespace
int main() {
    try {
        check_products();
        std::cout << "Marked words, children, sectors and openings passed.\n";
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
