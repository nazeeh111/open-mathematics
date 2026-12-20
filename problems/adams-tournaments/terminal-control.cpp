#define main pinned_main
#include "terminal-cuts.cpp"
#undef main
#include <random>
#include <functional>
#include <tuple>
using namespace std;
using Graph=vector<vector<int>>;
int cycles(const Graph &T) {
    const int n=T.size(); int ans=0;
    for(int s=0;s<n;++s) {
        auto recur=[&](auto&& self,int v, int mask)->void{
            if(T[v][s] && pop(mask)>=3)++ans;
            for(int u=s+1;u<n;++u)
                if(!(mask>>u&1)&&T[v][u]) self(self,u,mask+(1<<u));
        };
        recur(recur,s,1<<s);
    }
    return ans;
}
int direct_change(const Core &C, const Graph &T){
    int old=cycles(T), ans=0;
    for(auto [u,v]:C.cut){
        Graph R=T;swap(R[u][v],R[v][u]);
        ans+=cycles(R)-old;
    }
    return ans;
}
// Two additional labels on each side. A path is determined by one or both exterior labels.
// Return the exterior label touching the open end of each slot, or the terminal itself when empty.
vector<vector<int>> assignments(const Graph &T,int start,int r,int left,int right,bool late){
    vector<int> empty(r);
    iota(empty.begin(),empty.end(),start);
    vector<vector<int>> out{empty};
    auto arc=[&](int u,int v){return late?T[v][u]:T[u][v];};
    for(int u:{left,right}){
        int v=left+right-u;
        for(int i=0;i<r;++i)if(arc(start+i,u)){
            auto a=empty; a[i]=u;
            out.push_back(a);
            if(arc(u,v)){auto b=empty;b[i]=v;out.push_back(b);}
            for(int j=i+1;j<r;++j)if(arc(start+j,v)){
                auto b=a; b[j]=v;out.push_back(b);
            }
        }
    }
    return out;
}
struct Table {
    vector<int> values;
    vector<pair<int,int>> links;
};
// Cyclic orders anchored at their minimum label, classified by missing fixed arcs.
// Every absent fixed link must be supplied by one of the single reversals under test.
Table cycle_table(Core &C,int active){
    int n=C.n;
    int kind[10][10]={}, edge[10][10]={};
    for(auto [u,v]:C.cut)edge[u][v]=1;
    Table out;
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(i!=j) {
        if((i<C.p && active>>i&1)||(j>=C.p && active>>j&1)){
            if((i<C.p)==(j<C.p)){
                kind[i][j]=1<<out.links.size();
                out.links.emplace_back(i,j);
            } else kind[i][j]=0;
        }else if(!(C.base[i]>>j&1)){
            kind[i][j]=edge[j][i]?-1:-2;
        }
    }
    assert(out.links.size()<=14);
    out.values.assign(1<<out.links.size(),0);
    for(int s=0;s<n;++s){
        auto visit=[&](auto&& self, int v, int mask, int missing, int losses, int literal)->void {
            for(int u=s;u<n;++u){
                if(u==v || (u!=s && (mask>>u&1)))continue;
                int x=kind[v][u];
                int deficits=missing-min(0,x);
                if(deficits>1)continue;
                int uses=losses+edge[v][u];
                int req=literal|max(0,x);
                if(u==s) {
                    if((mask&active)==active && (active || pop(mask)>=3)){
                        out.values[req]+=deficits?1:-uses;
                    }
                }else self(self,u,mask|(1<<u),deficits,uses,req);
            }
        };
        visit(visit,s,1<<s,0,0,0);
    }
    for(int i=0;i<int(out.links.size());++i)
        for(int t=0;t<int(out.values.size());++t)if(t>>i&1)
            out.values[t]+=out.values[t^(1<<i)];
    return out;
}
mt19937 rng(100096);
int nc=0,nt=0,nmax=0,npositive=0,nequal=0,nnegative=0;
void audit(Core &C,int maxActive){
    ++nc;
    vector<Table> tables(1<<C.n);
    for(int m=0;m<(1<<C.n);++m)if(pop(m)<=maxActive){
        tables[m]=cycle_table(C,m);
        auto &Z=tables[m].values;
        int hi=*max_element(Z.begin(),Z.end());
        int exact=C.calc(m,true),bound=C.calc(m,false);
        assert(exact==hi && bound>=hi && bound<=max(hi,0));
        ++nmax;
        if(hi>0)++npositive;else if(!hi)++nequal;else ++nnegative;
    }
    if(maxActive<C.n)return;
    for(int trial=0;trial<4;++trial){
        int n=C.n;
        Graph T(n+4,vector<int>(n+4));
        for(int i=0;i<n+4;++i)for(int j=i+1;j<n+4;++j) {
            int arc;
            if(j<n)arc=(C.base[i]>>j)&1;
            else if(j<n+2 && i>=C.p&&i<n)arc=0;
            else if(j>=n+2 && (i<C.p || (i>=n&&i<n+2)))arc=1;
            else arc=rng()&1;
            T[i][j]=arc;T[j][i]=1-arc;
        }
        auto A=assignments(T,0,C.p,n,n+1,false);
        auto B=assignments(T,C.p,C.q,n+2,n+3,true);
        int total=0;
        for(auto &a:A)for(auto &b:B){
            int m=0;
            for(int i=0;i<C.p;++i)if(a[i]!=i)m|=1<<i;
            for(int i=0;i<C.q;++i)if(b[i]!=i+C.p)m|=1<<(i+C.p);
            auto &Y=tables[m];
            int assignment=0;
            for(int i=0;i<int(Y.links.size());++i){
                auto [u,v]=Y.links[i];
                if(u<C.p?T[a[u]][v]:T[u][b[v-C.p]])assignment|=1<<i;
            }
            total+=Y.values[assignment];
        }
        int actual=direct_change(C,T);
        assert(actual==total);
        ++nt;
    }
}
int main(){
    int p,q;while(cin>>p>>q){
        assert(3<=q && q<=p && p+q<=9);
        Core C(p,q);
        for(int i=0;i<C.n;++i){
            cin>>C.base[i];
            assert(cin && !(C.base[i]&bit(i)) && !(C.base[i]&~C.full));
            for(int j=0;j<i;++j)assert(((C.base[i]>>j)^(C.base[j]>>i))&1);
        }
        assert(C.admissible());
        for(int i=p;i<C.n;++i)for(int j=0;j<p;++j)if(C.base[i]>>j&1)C.cut.emplace_back(i,j);
        assert(C.cut.size()>=5 && C.cut.size()<=7);
        audit(C,p==3?6:2);
        C.cut.erase(C.cut.begin()+1);
        audit(C,p==3?6:2);
        C.cut.resize(1);
        audit(C,p==3?6:2);
    }
    assert(cin.eof() && nc==72 && nt==216 && nmax==4128);
    cout<<"Objectives "<<nc<<", direct tests "<<nt<<", support maxima "<<nmax
        <<", positive "<<npositive<<", zero "<<nequal<<", negative "<<nnegative<<endl;
}
