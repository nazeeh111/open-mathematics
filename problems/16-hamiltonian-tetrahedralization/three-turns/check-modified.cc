// Additional independent test. Read one challenge per line from standard input:
// record, old order, expanded link, width, opening, count and candidate endpoint pairs.
// Pass the original catalogue as the sole argument. Compile with c++ -O3 -std=c++17.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using namespace std;
using Bits=uint64_t;
using Pair=pair<int,int>;
using Graph=vector<array<int,3>>;
static Bits bit(int n){assert(0<=n && n<64);return Bits(1)<<n;}
static int first(Bits x){assert(x);return __builtin_ctzll(x);}
static int slot(const array<int,3>& row,int item){
    int i=int(find(row.begin(),row.end(),item)-row.begin());
    assert(i<3);return i;
}
static vector<Pair> links(const Graph& g){
    vector<Pair> out;
    for(int i=0;i<int(g.size());i++)for(int j:g[i]) if(i<j)out.emplace_back(i,j);
    return out;
}
static Graph strip(Graph g,int e,int width){
    auto [i,j]=links(g).at(e);
    int n=int(g.size());
    g.resize(n+2*(width-1));
    for(int r:{0,1}){
        int s=r?j:i,t=r?i:j;
        int d=r?-1:1;
        int middle=slot(g[s],t);
        int il=(middle-d+3)%3,ir=(middle+d+3)%3;
        int left=g[s][il],right=g[s][ir];
        int end=n+2*(width-2)+r;
        g[right][slot(g[right],s)]=end;
        for(int c=0;c<width;c++){
            int id=c?n+2*(c-1)+r:s;
            g[id][il]=c==0?left:(c==1?s:id-2);
            g[id][ir]=c==width-1?right:(c?id+2:n+r);
            g[id][middle]=c?(id^1):t;
        }
    }
    return g;
}
static vector<Bits> triangles(const Graph& g){
    int n=int(g.size()),site=0;
    vector<Bits> T(n);
    bool seen[64][64]={};
    for(int i=0;i<n;i++)for(int j:g[i]){
        if(seen[i][j])continue;
        int t=i,s=j;
        do{
            assert(!seen[t][s]);
            seen[t][s]=true;
            T[t]|=bit(site);
            int u=g[s][(slot(g[s],t)+1)%3];
            t=s;s=u;
        }while(t!=i || s!=j);
        site++;
    }
    assert(2*site==n+4);
    return T;
}

struct Search{
    int marked,n;
    Bits mask[64]={},omit[64]={};
    int turns=0;
    long long matchings=0,cycles=0;
    array<int,3> neighbors;
    void enumerate(Bits left){
        if(!left){
            matchings++;
            Bits prev=0,v=bit(marked),seen=0;
            do{
                seen|=v;
                int t=first(v);
                Bits choices=mask[t]&~omit[t]&~prev;
                assert(choices);
                prev=v;
                v=choices&-choices;
            }while(!(v&seen));
            if(__builtin_popcountll(seen)==n){
                cycles++;
                turns|=1<<slot(neighbors,first(omit[marked]));
            }
            return;
        }
        int best=4,u=-1;
        for(Bits scan=left;scan;scan&=scan-1){
            int t=first(scan),k=__builtin_popcountll(mask[t]&left);
            if(k<best){best=k;u=t;if(k<=1)break;}
        }
        for(Bits options=mask[u]&left;options;options&=options-1){
            int v=first(options);
            omit[u]=bit(v);omit[v]=bit(u);
            enumerate(left^bit(u)^bit(v));
        }
    }
    // Replace old nodes i,j by the two outer tetrahedra, and append the middle.
    // Its forced two edges preclude the chord between the two outer cells.
    void solve(const Graph& g,const vector<Bits>& T,int F,int i,int j){
        n=int(g.size())+1;marked=F;
        int center=n-1;
        assert(n<64 && i!=F && j!=F);
        Bits ends=T[i]&T[j];assert(__builtin_popcountll(ends)==2);
        Bits anchor=ends&-ends;
        neighbors=g[F];
        for(int t=0;t<center;t++)if(t!=i && t!=j){
            for(int h=0;h<3;h++){
                int u=g[t][h];
                if(u==i || u==j){
                    assert(__builtin_popcountll(ends&T[t])==1);
                    u=(T[t]&anchor)?i:j;
                    if(t==F)neighbors[h]=u;
                    mask[u]|=bit(t);
                }
                mask[t]|=bit(u);
            }
        }
        mask[center]=bit(i)|bit(j);
        mask[i]|=bit(center);mask[j]|=bit(center);
        for(int t=0;t<n;t++)assert(__builtin_popcountll(mask[t])==(t==center?2:3));
        enumerate(bit(center)-1);
    }
};

int main(int argc,char** argv){
    assert(argc==2);
    ifstream in(argv[1]);
    int r,n,e,k,F,num;
    map<Pair,Graph> catalogue;
    while(in>>r>>n){
        Graph g(n);
        for(auto& row:g)for(int& v:row)in>>v;
        assert(in);catalogue[{r,n}]=g;
    }
    long long matches=0,cycles=0;
    int cases=0,tests=0,success=0;
    set<tuple<int,int,int>> keys;
    while(cin>>r>>n>>e>>k>>F>>num){
        assert(keys.insert({r,n,e}).second);
        set<Pair> expected,observed;
        for(int h=0;h<num;h++){
            int a,b;cin>>a>>b;
            assert(cin && a<b);expected.emplace(a,b);
        }
        assert(int(expected.size())==num);
        auto g=strip(catalogue.at({r,n}),e,k);
        auto T=triangles(g);
        for(auto [i,j]:links(g))if(i!=F && j!=F){
            Search z;z.solve(g,T,F,i,j);
            tests++;matches+=z.matchings;cycles+=z.cycles;
            if(z.turns==7){
                Bits ends=T[i]&T[j];
                observed.emplace(first(ends),first(ends&(ends-1)));
            }
        }
        assert(observed==expected);
        cases++;
        success+=int(observed.size());
    }
    assert(cases==42 && tests==3219 && success==76);
    cout<<cases<<" openings, "<<tests<<" modified duals, "<<success<<" common single-change sides, "
        <<matches<<" matchings and "<<cycles<<" cycles\n";
}
