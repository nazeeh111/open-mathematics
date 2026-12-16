// Finite bound on antichains for full swap layers at order 16.
// C++17. Assertions are part of the verification.
// No data files or external libraries. See rounds.md for the proof.
//
// The primary run takes coefficientwise upper envelopes after x = 1 + y.
// With --audit we work at x = 1, using every input map at every state
// and direct subset summation instead of the fast subset transform.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <vector>

#ifdef NDEBUG
#error "Compile with assertions enabled."
#endif

namespace {
using std::array;
using std::cout;
using std::endl;
using std::map;
using std::set;
using std::vector;
constexpr int m = 8, all = (1<<m)-1;
using Byte = std::uint8_t;
using Row = array<Byte,m>;
using Map = array<Byte,all+1>;
int pop(int s) { return __builtin_popcount(static_cast<unsigned>(s)); }
int pos(int s) { assert(s); return __builtin_ctz(static_cast<unsigned>(s)); }

struct Perm {
    Map p;
    explicit Perm(const Row& r) {
        p[0]=0;
        for (int i=1; i<=all; ++i)
            p[i]=p[i&(i-1)] | (1<<r[pos(i)]);
    }
};

struct Shape {
    Row ends{};
    Map inside{};
    vector<int> two, three, four;
    vector<Perm> internal, exchange;
    explicit Shape(const vector<int>& lengths, const vector<Perm>& perms) {
        vector<int> blocks;
        Row first{};
        int start=0;
        // In a block the output swap j uses old swaps j and j+1,
        // cyclically. On the new side the old incidence pairs are
        // (j-1,j), giving the same multiset of two-element masks.
        for (int w : lengths) {
            int s=((1<<w)-1)<<start;
            blocks.push_back(s);
            if (w==2) two.push_back(s);
            if (w==3) three.push_back(s);
            for (int j=0; j<w; ++j) {
                first[start+j]=start;
                ends[start+j]=(1<<(start+j)) | (1<<(start+(j+1)%w));
            }
            start+=w;
        }
        assert(start==m);
        for (int s=0; s<=all; ++s) {
            int n=0;
            for (int z : ends) n+=((s&z)==z);
            inside[s]=n;
            if (pop(s)==4) {
                int free=0;
                for (int z : ends) free+=((s&z)==0);
                assert(free==n);
                if (n==4 && s<(all^s)) four.push_back(s);
            }
        }
        assert(two.size()<=4 && three.size()<=2 && four.size()<=3);
        for (const Perm& t : perms) {
            bool fixed=true, moves=true;
            for (int b : blocks) {
                if (t.p[b]!=b) fixed=false;
                if (std::find(blocks.begin(),blocks.end(),t.p[b])==blocks.end())
                    moves=false;
            }
            if (fixed) {
                bool ok=true;
                for (int e : ends)
                    if (std::find(ends.begin(),ends.end(),t.p[e])==ends.end()) ok=false;
                if (ok) internal.push_back(t);
            }
            if (moves) {
                for (int j=0; j<m; ++j) {
                    int k=pos(t.p[1<<j]);
                    if (k-first[k]!=j-first[j]) moves=false;
                }
                if (moves) exchange.push_back(t);
            }
        }
        assert(!internal.empty() && !exchange.empty());
    }
};
vector<Shape> shapes;

struct Link {
    int type;
    Row parents{};
    Map need{}, confined{};
    Link(int kind, const Perm& p) : type(kind) {
        const auto& q=shapes[type];
        for (int i=0; i<m; ++i) parents[i]=p.p[q.ends[i]];
        for (int t=1; t<=all; ++t) {
            need[t]=need[t&(t-1)] | parents[pos(t)];
            int c=0;
            for (int a : parents) c+=((a&t)==a);
            confined[t]=c;
            assert(pop(need[t])>=pop(t));
        }
    }
};
vector<Link> links;
vector<vector<int>> from;

void initialize(bool audit) {
    vector<Perm> perms;
    Row x{0,1,2,3,4,5,6,7};
    do { perms.emplace_back(x); } while (std::next_permutation(x.begin(),x.end()));
    assert(perms.size()==40320);
    const vector<vector<int>> types{
        {2,2,2,2},{2,2,4},{2,3,3},{2,6},{3,5},{4,4},{8}
    };
    for (const auto& s : types) shapes.emplace_back(s,perms);
    set<Row> seen;
    for (int i=0; i<(int)shapes.size(); ++i) {
        for (const auto& p : perms) {
            Row a{};
            for (int j=0; j<m; ++j) a[j]=p.p[shapes[i].ends[j]];
            std::sort(a.begin(),a.end());
            if (seen.insert(a).second) links.emplace_back(i,p);
        }
    }
    assert(links.size()==6202);
    cout<<"maps "<<links.size()<<endl;
    from.resize(shapes.size());
    for (int i=0; i<(int)shapes.size(); ++i) {
        seen.clear();
        const auto& q=shapes[i];
        for (int e=0; e<(int)links.size(); ++e) {
            Row a=links[e].parents;
            std::sort(a.begin(),a.end());
            if (!audit && seen.count(a)) continue;
            from[i].push_back(e);
            if (audit) continue;
            for (const auto& p : q.internal) {
                Row b{};
                for (int j=0; j<m; ++j) b[j]=p.p[a[j]];
                std::sort(b.begin(),b.end());
                seen.insert(b);
            }
        }
        if (!audit) assert(seen.size()==6202);
        cout<<"type "<<i<<" internal "<<q.internal.size()<<" exchange "
            <<q.exchange.size()<<" maps "<<from[i].size()<<endl;
    }
}

struct Run {
    int age=0, entry=0;
    bool permits(int size,int leaving) const {
        assert(age>=2 && age<=2*size-1 && 0<=entry && entry<size);
        if (age==2*size-1) return entry==0 && leaving==0;
        if (age==2*size-2) return entry+leaving<=size;
        return true;
    }
    bool operator<(const Run& b) const {
        return std::tie(age,entry)<std::tie(b.age,b.entry);
    }
    bool operator==(const Run& b) const { return age==b.age && entry==b.entry; }
};

template<std::size_t N>
void permuteRuns(array<Run,N>& out,const array<Run,N>& in,
                 const vector<int>& sets,const Perm& p,bool unordered) {
    for (std::size_t i=0; i<sets.size(); ++i) {
        int s=p.p[sets[i]];
        if (unordered) s=std::min(s,all-s);
        auto it=std::find(sets.begin(),sets.end(),s);
        assert(it!=sets.end());
        out[i]=in[it-sets.begin()];
    }
}

struct State {
    int type=0;
    array<Run,4> two{};
    array<Run,2> three{};
    array<Run,3> four{};
    auto key() const { return std::tie(type,two,three,four); }
    bool operator<(const State& b) const { return key()<b.key(); }
    bool operator==(const State& b) const { return key()==b.key(); }
    State rename(const Perm& p) const {
        const auto& q=shapes[type];
        State t{};
        t.type=type;
        permuteRuns(t.two,two,q.two,p,false);
        permuteRuns(t.three,three,q.three,p,false);
        permuteRuns(t.four,four,q.four,p,true);
        return t;
    }
    State canonical() const {
        State k=*this;
        for (const auto& p : shapes[type].exchange) k=std::min(k,rename(p));
        return k;
    }
    void print() const {
        const auto& q=shapes[type];
        cout<<" type "<<type;
        auto show=[](const auto& sets,const auto& runs) {
            cout<<" [";
            for (std::size_t j=0; j<sets.size(); ++j)
                cout<<(j?",":"")<<runs[j].age<<'/'<<runs[j].entry;
            cout<<']';
        };
        show(q.two,two); show(q.three,three); show(q.four,four);
    }
};

template<std::size_t N>
bool checkEnds(const vector<int>& sets,const array<Run,N>& runs,const Link& g) {
    for (std::size_t i=0; i<sets.size(); ++i) {
        int s=sets[i], r=g.confined[s];
        if (pop(s)==4) assert(r==g.confined[all^s]);
        if (!runs[i].permits(pop(s),r)) return false;
    }
    return true;
}

template<std::size_t N>
void propagate(const vector<int>& sets, const array<Run,N>& runs,
               const vector<int>& next, array<Run,N>& out,
               const Link& g,const Shape& q) {
    for (std::size_t i=0; i<next.size(); ++i) {
        int s=g.need[next[i]], w=pop(s);
        assert(pop(next[i])==w);
        if (w==4) s=std::min(s,all^s);
        int x=q.inside[s];
        if (x==w) {
            auto it=std::find(sets.begin(),sets.end(),s);
            assert(it!=sets.end());
            Run prev=runs[it-sets.begin()];
            out[i]={prev.age+1,prev.entry};
        } else out[i]={2,x};
    }
}

bool advance(const State& s, const Link& g, State& out) {
    const auto& q=shapes[s.type];
    const auto& n=shapes[g.type];
    if (!checkEnds(q.two,s.two,g) || !checkEnds(q.three,s.three,g) ||
        !checkEnds(q.four,s.four,g)) return false;
    out.type=g.type;
    propagate(q.two,s.two,n.two,out.two,g,q);
    propagate(q.three,s.three,n.three,out.three,g,q);
    propagate(q.four,s.four,n.four,out.four,g,q);
    return true;
}

// In the primary run x=1+y. All coefficients are nonnegative. The
// endpoint of a sweep is checked before feeding it to the next sweep.
struct Polynomial {
    array<std::uint64_t,9> c{};
    void addProduct(const Polynomial& a) {
        assert(!a.c[8]);
        for (int i=0; i<9; ++i) c[i]+=a.c[i]+(i==0?0:a.c[i-1]);
    }
    void take(const Polynomial& a) {
        for (int i=0; i<9; ++i) c[i]=std::max(c[i],a.c[i]);
    }
    void validate() const {
        for (auto v : c) assert(v<=10000000);
    }
    std::uint64_t scalar() const { return c[0]; }
    void print() const { for (auto v : c) cout<<' '<<v; }
};

struct Integer {
    std::uint64_t v=0;
    void take(const Integer& x) { v=std::max(v,x.v); }
    void validate() const { assert(v<=10000000); }
    std::uint64_t scalar() const { return v; }
    void print() const { cout<<' '<<v; }
};

template<class T> using Vector=array<T,256>;
using PolyVec=Vector<Polynomial>;
using IntVec=Vector<Integer>;

PolyVec transform(const Link& g,const PolyVec& f) {
    PolyVec z{};
    for (int i=0; i<=all; ++i) z[i]=f[g.need[i]];
    for (int b=1; b<=128; b*=2) {
        for (int s=0; s<=all; ++s) if (!(s&b))
            z[s].addProduct(z[s|b]);
    }
    return z;
}

IntVec transform(const Link& g,const IntVec& f) {
    IntVec z{};
    for (int s=0; s<=all; ++s) {
        for (int t=s; t<=all; t=(t+1)|s) z[s].v+=f[g.need[t]].v;
    }
    return z;
}

template<class T> using Table=map<State,Vector<T>>;

template<class T>
void fold(const Table<T>& raw,Table<T>& out) {
    for (const auto& [s,v] : raw) {
        State k=s.canonical();
        auto& w=out[k];
        for (const auto& p : shapes[s.type].exchange) if (s.rename(p)==k)
            for (int j=0; j<=all; ++j) w[j].take(v[p.p[j]]);
    }
    for (auto& [s,v] : out) {
        auto w=v;
        for (const auto& p : shapes[s.type].internal)
            for (int j=0; j<=all; ++j) v[j].take(w[p.p[j]]);
    }
}

using Pred=map<State,set<State>>;
template<class T>
void run(const Vector<T>& first) {
    Table<T> active;
    for (int i=0; i<(int)shapes.size(); ++i) {
        const auto& q=shapes[i];
        State s{};
        s.type=i;
        for (std::size_t j=0;j<q.two.size();j++) s.two[j]={2,0};
        for (std::size_t j=0;j<q.three.size();j++) s.three[j]={2,0};
        for (std::size_t j=0;j<q.four.size();j++) s.four[j]={2,0};
        // The distribution for the first layer is symmetric in all
        // eight input names. Use the identity labeling for type i.
        Row r{0,1,2,3,4,5,6,7};
        active[s]=transform(Link(i,Perm(r)),first);
    }
    array<Pred,16> pred;
    array<map<State,std::uint64_t>,16> value;
    set<State> survivors;
    cout<<"layers states raw extensions upper_coefficients"<<endl;
    for (int t=2;t<=15;t++) {
        Table<T> raw;
        Pred parents;
        T peak{};
        std::uint64_t steps=0;
        for (auto& [s,v] : active) {
            for (const auto& w : v) w.validate();
            peak.take(v[0]);
            value[t][s]=v[0].scalar();
            if (t==15) {
                if (v[0].scalar()>=195472) survivors.insert(s);
                continue;
            }
            for (int index : from[s.type]) {
                const auto& g=links[index];
                State y{};
                if (!advance(s,g,y)) continue;
                auto h=transform(g,v);
                auto& c=raw[y];
                if (h[0].scalar()>=c[0].scalar()) {
                    if (h[0].scalar()>c[0].scalar()) parents[y].clear();
                    parents[y].insert(s);
                }
                for (int j=0; j<=all; ++j) c[j].take(h[j]);
                ++steps;
            }
        }
        cout<<t<<' '<<active.size()<<' '<<raw.size()<<' '<<steps;
        peak.print(); cout<<endl;
        active.clear();
        if (t==15) break;
        fold(raw,active);
        for (const auto& [s,v] : raw) {
            State k=s.canonical();
            if (active.at(k)[0].scalar()==v[0].scalar()) {
                auto& u=parents.at(s);
                pred[t+1][k].insert(u.begin(),u.end());
            }
        }
    }
    cout<<"equality candidates in reverse order"<<endl;
    for (int t=15; t>=2; --t) {
        set<State> old;
        for (const State& s : survivors) {
            cout<<t<<' '<<value[t].at(s);
            s.print(); cout<<endl;
            if (t>2) {
                auto& r=pred[t].at(s);
                old.insert(r.begin(),r.end());
            }
        }
        assert(!survivors.empty());
        survivors.swap(old);
    }
}
} // namespace

int main(int argc,char** argv) {
    bool audit=(argc==2 && std::string(argv[1])=="--audit");
    if (argc!=1 && !audit) return 2;
    initialize(audit);
    if (audit) {
        IntVec f{};
        for (int s=0;s<=all;s++) f[s].v=1u<<(m-pop(s));
        run(f);
    } else {
        PolyVec f{};
        for (int s=0;s<=all;s++) {
            f[s].c[0]=1;
            for (int j=pop(s);j<m;j++) f[s].addProduct(Polynomial(f[s]));
        }
        run(f);
    }
}
