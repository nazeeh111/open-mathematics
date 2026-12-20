// Reversals inside a prescribed side of a three-vertex separator.
#ifdef NDEBUG
#error This checker requires ordinary assertions
#endif
#include "extension-fragments.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <cstdlib>
using namespace std;

namespace {
using Row = unsigned;
using Core = array<Row,12>;
constexpr Row b(int i){return 1u<<i;}
inline int first(Row m){return __builtin_ctz(m);}
struct Check {
    int s,n;
    Row B,all;
    Core g{};
    int weights[12][12]{};
    int c[343]{},t[343]{};
    array<uint64_t,11> stats{};
    uint64_t bad=0;
    explicit Check(int a):s(a),n(a+3),B(b(s)-1),all(b(n)-1){}
    // For a pivot the word either has no step from it (state 0),
    // or steps to B, the first other pivot, or the second other pivot.
    // Odd states are true steps. Even states need a nonempty outside path.
    void codes(){
        for(int i=s;i<n;i++)for(int j=0;j<n;j++)if(i!=j){
            int k=j<s?0:j-s+1-int(j>i);
            weights[i][j]=(2+2*k-((g[i]>>j)&1))*(i==s?1:i==s+1?7:49);
            assert(1<=weights[i][j]&&weights[i][j]<=294);
        }
    }
    void paths(int u,int dst,Row free,int code,int sign){
        Row nx = (u<s?g[u]:all) & free;
        if(nx & b(dst)){
            c[code+weights[u][dst]]+=sign;
            nx^=b(dst);
        }
        for(;nx;nx&=nx-1){
            int v=first(nx);
            paths(v,dst,free^b(v),code+weights[u][v],sign);
        }
    }
    // Contract one 7-state axis. Output state 0 has no replacement.
    // Output states 1 to 4 carry the four masks on two other pivots.
    static void project(const int* from,int* to,int stride,int slices){
        for(int q=0;q<slices;q++)for(int i=0;i<stride;i++){
            auto p=from+q*stride*7+i;
            auto r=to+q*stride*5+i;
            int always=p[stride]+p[2*stride];
            int one=p[3*stride]+p[4*stride];
            int two=p[5*stride]+p[6*stride];
            r[0]=p[0]+p[stride]+p[3*stride]+p[5*stride];
            r[stride]=always;
            r[2*stride]=always+one;
            r[3*stride]=always+two;
            r[4*stride]=always+one+two;
        }
    }
    bool passes(int u,int v){
        assert(g[u]&b(v));
        fill(c,c+343,0);
        paths(u,v,all^b(u),0,1);
        paths(v,u,all^b(v),0,-1);
        project(c,t,1,49);
        project(t,c,5,7);
        project(c,t,25,1);
        --t[0]; // exclude direct step with no replacement
        return t[0]<0 && *max_element(t+1,t+125)<=0;
    }
    int tryEdges(){
        codes();
        // Try large upward degree gaps first. No sign assumption is used.
        for(int family=0;family<=3;family++) {
            array<pair<int,int>,66> candidates{};
            int count=0;
            for(int i=0;i<n;i++)for(Row bits=g[i];bits;bits&=bits-1){
                int j=first(bits);
                if(2*int(i>=s)+int(j>=s)!=family)continue;
                int gap=pop(g[j])-pop(g[i]);
                candidates[count++]={-gap,12*i+j};
            }
            sort(candidates.begin(),candidates.begin()+count);
            for(int j=0;j<count;j++){
                auto code=candidates[j].second;
                if(passes(code/12,code%12))return family;
            }
        }
        return 4;
    }
    void core(){
        ++stats[1];
        // A step from a side vertex has no shortcut outside the core.
        for(int i=0;i<s;i++)for(Row bits=g[i];bits;bits&=bits-1){
            int j=first(bits);
            if(!(g[i]&~(g[j]|b(j)))&&(j>=s || (g[j]&~g[i])))return;
        }
        ++stats[2];
        // Every smaller nonempty part of the side must have four external
        // out-neighbors, since our own side was chosen of minimum size.
        for(Row y=1;y<B;y++){
            Row adj=0;
            for(Row h=y;h;h&=h-1)adj|=g[first(h)];
            if(pop(adj&~y)<4)return;
        }
        ++stats[3];
        // A nontransitive module wholly in the side stays one in the full graph.
        for(Row y=1;y<=B;y++)if(pop(y)>=3){
            bool mod=true;
            for(Row h=all^y;h;h&=h-1){
                auto z=g[first(h)]&y;
                if(z&&z!=y){mod=false;break;}
            }
            if(mod){
                Row r=y;
                while(r){
                    Row p=r;
                    for(;p;p&=p-1)if((g[first(p)]&r)==(r^b(first(p))))break;
                    if(!p)return;
                    r^=b(first(p));
                }
            }
        }
        ++stats[4];
        int f=tryEdges();
        ++stats[5+f];
        if(f==4){
            if(bad++<12){
                cout<<"uncovered";
                for(int i=0;i<n;i++)cout<<" "<<g[i];
                cout<<endl;
            }
        }
    }
    void assign(int i){
        if(i==s){core();return;}
        auto base=g[i]&B;
        for(Row m=0;m<8;m++)if(pop(base)+pop(m)>=4){
            g[i]=base|(m<<s);
            for(int j=0;j<3;j++)
                g[s+j]=(g[s+j]&~b(i))|(((~m>>j)&1)<<i);
            assign(i+1);
        }
    }
    void run(const Graph& base){
        copy_n(base.begin(),s,g.begin());
        // Check strong connectivity by all nonempty proper cuts.
        for(Row y=1;y<B;y++){
            Row h=y;
            while(h&&!(g[first(h)]&~y))h&=h-1;
            if(!h)return;
        }
        ++stats[0];
        for(auto piv:{array<Row,3>{6,4,0},array<Row,3>{2,4,1}}){
            for(int j=0;j<3;j++)g[s+j]=piv[j]<<s;
            assign(0);
        }
    }
};
}
int main(int argc,char**argv){
    int hi=argc>1?atoi(argv[1]):7;
    if(hi<1||hi>7)return 2;
    bool ok=true;
    for(int i=1;i<=hi;i++){
        Check test(i);
        auto bases=allBases(i,false);
        int index=0;
        for(auto &h:bases){
            test.run(h);
            if(i==7&&++index%16==0)
                cerr<<"parents "<<index<<" eligible "<<test.stats[4]<<" failures "<<test.bad<<endl;
        }
        cout<<"side "<<i<<" bases "<<bases.size()<<" strong "<<test.stats[0]
          <<" degrees "<<test.stats[1]<<" shortcuts "<<test.stats[2]
          <<" smaller "<<test.stats[3]<<" modules "<<test.stats[4]
          <<" witnesses";
        for(int a=5;a<10;a++)cout<<" "<<test.stats[a];
        cout<<endl;
        ok&=!test.bad;
    }
    return ok?0:1;
}
