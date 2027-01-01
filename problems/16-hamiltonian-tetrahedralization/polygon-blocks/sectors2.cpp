// Independent finite check for the seven-contact recurrence.
// Compile as C++17.  Read the six-contact arm input on standard input.
// A matching is a string of pairs.  Bit zero is the empty matching.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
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

List seen(const char* name,List x) {
    std::cout << name << " " << x.size() << std::endl;
    return x;
}

List arms(const List& k, const List& t, const List& pure,
          const Operator& multiply) {
    // Only the weight (saturated at 3), the final letter being a leaf,
    // and the presence of a non-leaf matter in this fixed point.
    Mask leaf = product(c6,"AD",{"","01"},"BEu",triangle,"CFu",triangle);
    Mask wide = product(c6,"ADBEx",
        Words(c5.entries.begin()+1,c5.entries.end()),"CFx",triangle);
    Mask col = product(c6,"ADBE",column[1],"CF",{"","01"});
    struct Suffix {
        int weight;
        bool is_leaf;
        Operator::Row r;
    };
    using State = std::array<int,3>;
    std::vector<Suffix> allowed[2];
    std::vector<std::pair<State,Mask>> queue;
    std::array<std::array<std::array<List,2>,2>,4> rows;
    auto offer = [&](State state, Mask m) {
        auto [weight,last,mixed] = state;
        auto& row=rows[weight][last][mixed];
        for (Mask v : row) if (m.contains(v)) return;
        row.erase(std::remove_if(row.begin(),row.end(),
            [&](Mask v){ return v.contains(m); }),row.end());
        row.push_back(m);
        queue.emplace_back(state,m);
    };
    auto letter = [&](int weight, bool is_leaf, Mask m) {
        offer({weight,is_leaf,!is_leaf},m);
        auto a=multiply.half(m), b=multiply.half(Operator::apply(col,a));
        for (int j=0; j<2; ++j) {
            if (!j || !is_leaf) allowed[j].push_back({weight,is_leaf,a});
            allowed[j].push_back({weight,is_leaf,b});
        }
    };
    letter(1,true,leaf);
    letter(1,false,wide);
    for (Mask x : k) letter(2,false,x);
    for (Mask x : t) letter(3,false,x);
    for (std::size_t i=0; i<queue.size(); ++i) {
        auto [state,m]=queue[i];
        auto [weight,last,mixed]=state;
        auto& row=rows[weight][last][mixed];
        if (std::find(row.begin(),row.end(),m)==row.end()) continue;
        for (const auto& s : allowed[last])
            offer({std::min(3,weight+s.weight),s.is_leaf,mixed || !s.is_leaf},
                  Operator::apply(m,s.r));
    }
    List mixed=rows[3][0][1];
    put(mixed,rows[3][1][1]);
    put(mixed,rows[2][0][1]);put(mixed,rows[2][1][1]);
    mixed=counted("mixed",minimal(mixed),724);
    put(mixed,pure);
    return counted("arms",minimal(mixed),681);
}

void check_products() {
    check(c6.entries.size()==51 && c7.entries.size()==127,"word counts");
    for (std::size_t i=1; i<c6.entries.size(); ++i) {
        Word w;
        std::cin >> w;
        check(w==c6.entries[i],"word order");
    }
    List k=input(286), t=input(121), pure=input(33),small=input(5);
    std::cin >> std::ws;
    check(std::cin.eof(),"unexpected input");
    Operator multiply(c6,c6,"ABCuvw",c6,"uvwDEF");
    auto strong=arms(k,t,pure,multiply);
    auto b=strong;
    put(b,small);
    b=counted("all arms",minimal(b),503);
    List e;
    for (const auto& x : column) e.push_back(product(c7,"ADBE",x,"CFG",triangle));
    Operator append(c7,c7,"ABCuvwG",c6,"uvwDEF"),
             prepend(c7,c6,"ABCuvw",c7,"uvwDEFG"),
             join(c7,c7,"ABCuvwi",c7,"uvwDEFj","ijG"),
             seal(c6,c7,"ABCuvwi",c7,"uvwDEFi");
    List u=counted("U",append(e,b),518);
    List d0=counted("D0",join(u,e),525), d=d0, l, v;
    for (int cycle=0; ; ++cycle) {
        check(cycle<8,"sector closure did not stabilize");
        v=seen("V",append(d,b));
        List a=join(u,d);
        put(a,join(v,d));
        l=seen("L",reflected(a));
        List merged=d;
        put(merged,l);
        merged=seen("D",minimal(std::move(merged)));
        if (merged.size()==d.size()) {
            std::sort(merged.begin(),merged.end());
            std::sort(d.begin(),d.end());
            if (merged==d) break;
        }
        d=std::move(merged);
    }
    for (Mask x : l) check(std::any_of(d.begin(),d.end(),
        [&](Mask p){ return x.contains(p); }),"incomplete diagonal closure");

    check(v.size()==2155 && l.size()==2522 && d.size()==1899,"sector counts");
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
        check(!available || exceptional==0,"child table");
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
        check(source[i].size()==std::array<unsigned,5>{10,813,1132,1265,323}[i],
              "classification count");
        auto a=append(source[i],small);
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

    List side=counted("side",prepend(b,v),701);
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
    List g=counted("G",multiply(multiply(b,f),b),363);
    List a=counted("A",append(h,b),1824);
    List c=counted("C",append(h,g),1769);
    Operator cyclic(c2,c7,"abcdefA",c7,"defabcB");
    for (Mask x : cyclic(a,c)) check(x==c2.all(),"central opening");
}
} // namespace
int main() {
    try {
        check_products();
        std::cout << "Independent seven-contact checks passed.\n";
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
