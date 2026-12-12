// Local search on full sign rows. All 166 lag pairs are in the objective.
// Each run is a separate deterministic shard, with no nonexistence meaning.
// At h=1 there is no symmetry or compression restriction.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
constexpr int n=333, maxlag=166;
using U=uint64_t;
using Word=array<int,n>;
using Rows=array<Word,2>;
using Score=array<int,maxlag>;
using Change=array<int8_t,maxlag>;

static void must(bool ok){if(!ok){cerr<<"inconsistent state\n";exit(2);}}
struct RNG {
    U state;
    U number(){
        U z=(state+=0x9e3779b97f4a7c15ULL);
        z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
        z=(z^(z>>27))*0x94d049bb133111ebULL;
        return z^(z>>31);
    }
    int pick(int m){must(m>0);return int(number()%m);}
};
static int defect(const Rows& r,int s){
    int ans=-165;
    for(auto& x:r)for(int i=0;i<n;++i)ans+=x[i]*x[(i+s)%n];
    return ans;
}
static int folded(int x,int y){
    int d=abs(x-y);
    return min(d,n-d);
}

struct Orbit {
    vector<int> positions;
    vector<Change> other;
    struct Effect {int b,k,amount;};
    vector<Effect> effects;
};
struct Layout {
    int h,m;
    vector<int> shifts,single,large;
    vector<Orbit> o;
    explicit Layout(int unit):h(unit),m(unit==1?1:(unit==73?2:3)){
        int rank[n]={};
        fill_n(rank,n,-1);
        for(int i=0;i<n;++i)if(rank[i]<0){
            Orbit a;
            int j=i;
            do{
                a.positions.push_back(j);
                rank[j]=int(o.size());
                j=j*h%n;
            }while(j!=i);
            must(a.positions.size()==1||int(a.positions.size())==m);
            (a.positions.size()==1?single:large).push_back(int(o.size()));
            o.push_back(a);
        }
        int idx[maxlag+1];fill_n(idx,maxlag+1,-1);
        for(int s=1;s<=maxlag;++s)if(idx[s]<0){
            int t=s;
            do{
                idx[t]=int(shifts.size());
                t=folded(0,h*t%n);
            }while(t!=s);
            shifts.push_back(s);
        }
        // N_i N_j correlations in distinct orbits. Count an unordered
        // pair once at its actual folded lag, not once per orbit of lags.
        for(auto& a:o){
            a.other.resize(o.size());
            for(int j=0;j<int(o.size());++j){
                for(int u:a.positions)for(int v:o[j].positions){
                    if(&a==&o[j]&&u>=v)continue;
                    int s=folded(u,v),k=idx[s];
                    if(shifts[k]==s)++a.other[j][k];
                }
                if(&a!=&o[j])for(int k=0;k<int(shifts.size());++k)
                    if(a.other[j][k])a.effects.push_back({j,k,a.other[j][k]});
            }
        }
    }
};

struct State {
    const Layout& l;
    int d;
    vector<int> bit[2];
    vector<Score> grad[2];
    Score err{};
    int cost=0;
    State(const Layout& l0,const Rows& x):l(l0),d(int(l.shifts.size())){
        for(int t=0;t<2;++t){
            must(accumulate(x[t].begin(),x[t].end(),0)==166);
            for(auto& a:l.o){
                int b=x[t][a.positions.front()];
                for(int j:a.positions)must(x[t][j]==b);
                bit[t].push_back(b);
            }
            grad[t].resize(l.o.size());
            for(int i=0;i<int(l.o.size());++i)
                for(int j=0;j<int(l.o.size());++j)if(i==j||bit[t][j])
                    for(int k=0;k<d;++k)grad[t][i][k]+=l.o[i].other[j][k];
        }
        for(int k=0;k<d;++k){
            err[k]=defect(x,l.shifts[k]);cost+=err[k]*err[k];
        }
    }
    Rows expand()const{
        Rows out{};
        for(int i=0;i<int(l.o.size());++i)for(int j:l.o[i].positions)
            for(int t=0;t<2;++t)out[t][j]=bit[t][i];
        return out;
    }
    void check()const{
        Rows x=expand();
        for(const auto& a:x)must(accumulate(a.begin(),a.end(),0)==166);
        int c=0;
        for(int k=0;k<d;++k){
            must(err[k]==defect(x,l.shifts[k]));c+=err[k]*err[k];
        }
        must(c==cost);
    }
    // Every accepted move flips an occupied and a vacant orbit of the
    // same size, or an m-orbit against m singletons.
    int delta(int t,const int* changes,int q,Score& z)const{
        fill_n(z.begin(),d,0);
        for(int i=0;i<q;++i){
            int a=changes[i],sg=1-2*bit[t][a];
            const auto& g=grad[t][a];
            for(int k=0;k<d;++k)z[k]+=sg*g[k];
            for(int j=0;j<i;++j){
                int b=changes[j],mult=sg*(1-2*bit[t][b]);
                auto& v=l.o[a].other[b];
                for(int k=0;k<d;++k)z[k]+=mult*v[k];
            }
        }
        int c=0;
        for(int k=0;k<d;++k)c+=(2*err[k]+z[k])*z[k];
        return c;
    }
    void apply(int t,const int* changes,int q,const Score& z,int diff){
        for(int i=0;i<q;++i){
            int a=changes[i],sg=1-2*bit[t][a];
            bit[t][a]^=1;
            for(auto e:l.o[a].effects)grad[t][e.b][e.k]+=sg*e.amount;
        }
        for(int k=0;k<d;++k)err[k]+=z[k];
        cost+=diff;
    }
};
int main(int argc,char** argv){
    if(argc!=4)return 1;
    int h=atoi(argv[1]),steps=atoi(argv[3]);
    must(h==1||h==10||h==73||h==121||h==211);
    must(steps>0&&steps<=100000000);
    RNG rng{strtoull(argv[2],nullptr,10)};
    Layout l(h);
    Rows x{};
    for(auto& a:x){
        string w;cin>>w;
        must(w.size()==n);
        for(int i=0;i<n;++i){
            must(w[i]=='-'||w[i]=='+');a[i]=w[i]=='-';
        }
    }
    State s(l,x);
    int record=s.cost,accepted=0,at=0;
    Rows best=x;
    int cap=h==1?190:300;
    constexpr int span=40000;
    for(int i=0;i<steps&&record>0;++i){
        int t=rng.pick(2),q=2;
        int pos[4]={};
        auto& b=s.bit[t];
        if(h!=1 && l.single.size()>=size_t(l.m) && rng.pick(80)==0){
            pos[0]=l.large[rng.pick(int(l.large.size()))];
            array<int,9> choices{};
            int count=0;
            for(int j:l.single)if(b[j]!=b[pos[0]])choices[count++]=j;
            if(count<l.m)continue;
            for(int j=0;j<l.m;++j){
                int k=rng.pick(count);
                pos[1+j]=choices[k];choices[k]=choices[--count];
            }
            q=l.m+1;
        }else{
            auto& set=(h==1||rng.pick(16)==0)?l.single:l.large;
            pos[0]=set[rng.pick(int(set.size()))];
            pos[1]=set[rng.pick(int(set.size()))];
            if(b[pos[0]]==b[pos[1]])continue;
        }
        Score z{};
        int diff=s.delta(t,pos,q,z);
        int u=span-1-(i%span);
        int lim=int((int64_t(cap)*u*u)/(int64_t(span)*span));
        if(diff<=0||(diff<lim&&rng.pick(lim)>=diff)){
            s.apply(t,pos,q,z,diff);++accepted;
            if(s.cost<record){best=s.expand();record=s.cost;at=i+1;}
            if(accepted%2048==0)s.check();
        }
    }
    s.check();
    int full=0,miss=0;
    for(int k=1;k<=166;++k){
        int v=defect(best,k);
        full+=v*v;miss+=v!=0;
    }
    State result(l,best);must(result.cost==record);result.check();
    cout<<h<<" "<<argv[2]<<" "<<steps<<" "<<accepted<<" "<<at<<" "
        <<record<<" "<<full<<" "<<miss<<"\n";
    for(auto& a:best){for(int j:a)cout<<(j?'-':'+');cout<<"\n";}
}
