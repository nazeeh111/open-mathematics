// Strict profiles and direct rotation traversal on sixteen couples.
// C++17. Run with --lists to print complete best-first rankings.
#ifdef NDEBUG
#error Keep all assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <string>
#include <utility>
#include <unordered_set>
#include <vector>
using namespace std;
using I=int64_t;
using U=uint64_t;
using Profile=array<vector<int>,16>;
using Match=array<int,16>;
using Pair=array<int,2>;
using Poly=array<I,9>;

struct Market {
    Match wife{};
    array<Pair,8> unit{};
    Profile men,women;
    vector<unsigned> events;
    vector<pair<unsigned,bool>> contacts;
    Market() {
        iota(wife.begin(),wife.end(),0);
        for(int i=0;i<16;++i) {
            men[i]={i}; women[i]={i}; unit[i/2][i%2]=i;
        }
        for(auto p:unit) cycle({p[0],p[1]});
    }
    void cycle(vector<int> c) {
        auto old=wife;
        unsigned mask=0;
        for(size_t j=0;j<c.size();j++) {
            int m=c[j], w=old[c[(j+1)%c.size()]];
            assert(!count(men[m].begin(),men[m].end(),w));
            men[m].push_back(w); women[w].push_back(m);
            mask|=1u<<m;
            wife[m]=w;
        }
        events.push_back(mask);
    }
    void step(int i,int j,bool longer=false) {
        auto a=unit[i],b=unit[j];
        if(longer) {
            cycle({a[0],b[1],a[1],b[0]});
            cycle({a[0],a[1]}); cycle({b[0],b[1]});
        } else {
            cycle({a[0],b[0]}); cycle({a[1],b[1]});
            unit[i]={a[0],b[0]}; unit[j]={a[1],b[1]};
        }
        contacts.emplace_back((1u<<i)|(1u<<j),longer);
    }
    void twice(int i,int j) {step(i,j);step(i,j);}
    void complete() {
        for(auto& row:women) reverse(row.begin(),row.end());
        for(auto p:{&men,&women}) for(auto& row:*p) {
            for(int i=0;i<16;++i) if(!count(row.begin(),row.end(),i)) row.push_back(i);
            auto a=row;
            sort(a.begin(),a.end());
            assert(a.size()==16);
            for(int i=0;i<16;++i) assert(a[i]==i);
        }
    }
};

// Scan the actual rotations, tracking forbidden men's lines from above.
// A forbidden rotation sends the exclusion down all its lines.
Poly history(const vector<unsigned>& events) {
    vector<Poly> v(65536), w(65536);
    for(auto& a:v) a[0]=1;
    for(auto s:events) {
        for(unsigned b=0;b<65536;++b) {
            if(s&b) w[b]=v[b|s];
            else {
                w[b]=v[b];
                assert(v[b|s][8]==0);
                for(int i=1;i<=8;++i) w[b][i]+=v[b|s][i-1];
            }
        }
        v.swap(w);
    }
    return v[0];
}

// Clear denominators in the mask recursion of the contact lemma.
I contact(const Market& m,I x,bool relax) {
    I t=1+x;
    array<I,256> v{},w{};
    for(unsigned b=0;b<256;++b) {
        v[b]=1;
        for(int i=0;i<8;++i) if(b>>i&1) v[b]*=t;
    }
    for(auto [s,longer]:m.contacts) {
        I u=t*t-1;
        if(longer) u+=relax?u:x;
        for(unsigned b=0;b<256;++b) {
            I z=v[b&~s];
            w[b]=(b&s)==s?v[b]+u*z:(b&s)?t*z:z;
        }
        v=w;
    }
    return v.back();
}
I eval(const Poly& p,I x) {
    I y=0;
    for(int i=8;i>=0;i--) y=x*y+p[i];
    return y;
}

struct Direct {
    Match mr[16]{}, wr[16]{};
    const Profile& men;
    unordered_set<U> seen;
    vector<Match> queue;
    unsigned pairs[16]{};
    explicit Direct(const Market& m):men(m.men) {
        for(int i=0;i<16;++i) for(int j=0;j<16;++j) {
            mr[i][men[i][j]]=j;
            wr[i][m.women[i][j]]=j;
        }
        Match top{};
        for(int i=0;i<16;++i) top[i]=men[i][0];
        add(top);
        for(size_t k=0;k<queue.size();++k) scan(queue[k]);
    }
    void add(Match p) {
        U key=0;
        for(int w:p) key=(key<<4)|w;
        if(seen.insert(key).second) queue.push_back(p);
    }
    void scan(Match p) {
        Match inv{},next{},visit{};
        inv.fill(-1); next.fill(-1);
        for(int i=0;i<16;++i) {
            assert(inv[p[i]]<0);
            inv[p[i]]=i;
            pairs[i]|=1u<<p[i];
        }
        for(int i=0;i<16;++i) {
            int r=mr[i][p[i]];
            for(int j=0;j<r;++j) {
                int w=men[i][j];
                assert(wr[w][inv[w]]<wr[w][i]);
            }
            for(int j=r+1;j<16;++j) {
                int w=men[i][j];
                if(wr[w][i]<wr[w][inv[w]]) {next[i]=inv[w];break;}
            }
        }
        // Directed cycles give the rotations exposed at this assignment.
        for(int i=0;i<16;++i) {
            int j=i;
            while(j>=0 && !visit[j]) {visit[j]=i+1;j=next[j];}
            if(j<0 || visit[j]!=i+1) continue;
            int start=j;
            auto q=p;
            do {q[j]=p[next[j]];j=next[j];} while(j!=start);
            add(q);
        }
    }
};

bool emit=false;
void check(const char* name,Market m) {
    m.complete();
    if(emit) for(const auto* lists:{&m.men,&m.women}) {
        printf("%s %s\n",name,lists==&m.men?"men":"women");
        for(auto& row:*lists) {for(int j:row) printf(" %d",j);puts("");}
    }
    Poly a=history(m.events);
    for(int x=1;x<=9;++x) {
        assert(eval(a,x)==contact(m,x,false));
        assert(eval(a,x)<=contact(m,x,true));
    }
    Direct d(m);
    assert(I(d.seen.size())==eval(a,1));
    int shared=0,missing=0,cost=0;
    for(auto s:m.events) cost+=__builtin_popcount(s);
    for(int i=0;i<16;++i) for(int w=0;w<16;++w) {
        if(d.pairs[i]>>w&1) shared+=(d.mr[i][w]+d.wr[w][i]!=15);
        else ++missing;
    }
    assert(cost+16+missing==256);
    printf("%s steps %zu rotations %zu pairs %d rank sums unequal to 15 on %d stable pairs\n",
           name,m.contacts.size(),m.events.size(),256-missing,shared);
    printf("antichains");
    for(I v:a) printf(" %lld",(long long)v);
    printf(" stable %zu relaxed %lld\n",d.seen.size(),(long long)contact(m,1,true));
}
void control(bool longStep) {
    // The order-eight word comes from saturated-control.txt by eliminating
    // available swaps successively from the first choices.
    const Pair base[]={{0,6},{1,3},{2,7},{4,5},{0,4},{5,6},{0,1},{2,4},
        {3,5},{6,7},{0,4},{1,2},{3,7},{5,6},{0,6},{1,7},{2,3},{4,5},
        {0,4},{1,2},{3,7},{5,6},{0,1},{2,4},{3,5},{6,7},{1,3},{2,7}};
    Market m;
    for(auto [i,j]:base) {
        if(longStep && i==0 && j==6) {m.step(i,j,true);longStep=false;}
        else m.twice(i,j);
    }
    check(m.events.size()==120?"asynchronous":"four-cycle",m);
}
void mixed() {
    Market m;
    // Unpaired contacts in both halves, then a crossing of halves.
    for(int b:{0,4}) {
        m.twice(b,b+1); m.twice(b+2,b+3);
        m.step(b,b+2); m.step(b+1,b+3);
        m.step(b,b+1); m.step(b+2,b+3);
        m.twice(b,b+2); m.twice(b+1,b+3);
    }
    for(int i=0;i<4;++i) m.twice(i,i+4);
    for(int b:{0,4}) {
        m.twice(b,b+1); m.twice(b+2,b+3);
        m.twice(b,b+2); m.twice(b+1,b+3);
        m.twice(b,b+1);
        m.step(b+2,b+3);
        if(!b) m.step(b+2,b+3);
    }
    check("mixed",m);
}
int main(int argc,char** argv) {
    emit=argc==2 && string(argv[1])=="--lists";
    Market m;
    for(int k=1;k<=7;++k) {
        int bit=k&-k;
        for(int i=0;i<8;++i) if(!(i&bit)) m.twice(i,i+bit);
    }
    check("binary",m);
    control(false);
    control(true);
    mixed();

    // An advance changing three double marks can give six contacts
    // with two-unit support. The unaffected fourth mark is shared.
    Market t;
    for(int i=0;i<8;i+=2) t.twice(i,i+1);
    t.twice(1,2); t.twice(3,4); t.twice(0,5);
    check("six in a link",t);
}
