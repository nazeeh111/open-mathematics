#include <iostream>
#include <array>
#include <algorithm>
#include <vector>
#include <cstring>
#include <ctime>
#include <cstdint>
#include <stdexcept>
using namespace std;
using U=uint64_t;
constexpr int maxn=260;
constexpr int V=5*maxn;
constexpr int K=2*maxn;
int mag(int i){ i=abs(i)%5;return min(i,5-i);}
struct Table{array<unsigned char,4> mask[4096];};
Table tab[5];
// Enumerate signed witnesses for each of the five local relations.
// At a 12-bit index, each consecutive three bits are an input domain.
// Each output domain keeps all values appearing in a compatible tuple.
void init(){
    for(int t=0;t<5;++t){
        for(int a=-2;a<=2;a++)for(int b=-2;b<=2;b++){
            int x,y,u,v;
            if(t==4){x=mag(a);y=mag(b);u=mag(a+2*b);v=mag(a-2*b);}
            else {
                x=mag(a+b);y=mag(a-b);u=mag(a);v=mag(b);
                if(x>1||y>1)continue;
                if(t&1)x=1-x;
                if(t&2)y=1-y;
            }
            int bits=(1<<x)+(8<<y)+(64<<u)+(512<<v);
            for(int z=bits;z<4096;z=(z+1)|bits){
                auto& m=tab[t].mask[z];
                m[0]|=1<<x;m[1]|=1<<y;m[2]|=1<<u;m[3]|=1<<v;
            }
        }
    }
}
struct Constraint{int a,b,c,d,t;};
struct Solver{
    // Variable 0 denotes magnitude zero. Sites 1..m store the first
    // half of the mirror mask. Other domains store |A|, |B| and |W|.
    int n,m,s,a,g,L,F;
    int count=0;
    Constraint clauses[K];
    int top=0;
    int stk[K];
    bool in[K]{};
    struct fan{int q[6];int size;};
    fan adj[V]{};
    unsigned char dom[V]{};
    pair<int,int> trail[4*V];int idx=0;
    U nodes=0,hits=0,limit=1000000;
    vector<string> out;
    void push(int i){if(!in[i]){stk[top++]=i;in[i]=true;}}
    void add(int x,int y,int u,int v,int t){
        int j=count++;
        clauses[j]={x,y,u,v,t};
        push(j);
        for(int b:{x,y,u,v}){
            if(b==0)continue;
            if(adj[b].size>=6)throw runtime_error("fan");
            adj[b].q[adj[b].size++]=j;
        }
    }
    bool restrict_to(int v,int q){
        int b=dom[v]&q;
        if(!b)return false;
        if(b!=dom[v]){
            trail[idx++]={v,dom[v]};
            dom[v]=b;
            for(int j=0;j<adj[v].size;j++)push(adj[v].q[j]);
        }
        return true;
    }
    bool propagate(){
        while(top){
            int j=stk[--top];in[j]=false;
            auto [x,y,u,v,t]=clauses[j];
            int ix=dom[x]+8*dom[y]+64*dom[u]+512*dom[v];
            auto &p=tab[t].mask[ix];
            if(!restrict_to(x,p[0])||!restrict_to(y,p[1])||
               !restrict_to(u,p[2])||!restrict_to(v,p[3]))return false;
        }
        return true;
    }
    void restore(int d){
        while(idx>d){auto [j,v]=trail[--idx];dom[j]=v;}
        while(top)in[stk[--top]]=false;
    }
    void dfs(){
        if(++nodes>limit||hits>1000||!propagate())return;
        int choose=-1;
        for(int i=1;i<=m;++i)if(dom[i]==3){choose=i;break;}
        if(choose==-1){
            // All mask bits are fixed. We deliberately keep this candidate
            // even if the other variables have no simultaneous extension.
            hits++;string t;
            for(int i=1;i<=m;++i)t+=(dom[i]==2?'1':'0');
            if(out.size()<1000)out.push_back(t);
            return;
        }
        int d=idx;
        for(int b:{1,2}){
            if(restrict_to(choose,b))dfs();
            restore(d);
        }
    }
    void solve(int width,int delay,int off,int step){
        n=width;m=n/2;s=delay;a=off;g=step;L=n-s;F=L-a-g;
        count=top=idx=0;nodes=hits=0;out.clear();
        for(int i=0;i<4*n;i++){adj[i].size=0;dom[i]=(i<=m?3:7);}
        dom[0]=1; // zero magnitude
        auto S=[&](int j){return j<m?1+j:n-j;};
        auto A=[&](int j){return j>=L-a?0:n+j;};
        auto B=[&](int j){return j<a?0:2*n+j;};
        auto W=[&](int j){return j<0||j>=F?0:3*n+j;};
        for(int i=0;i<s;i++)dom[S(i)]=2;
        for(int i=0;i<L;i++){
            int j=L-1-i;
            add(S(i),S(j),A(i),B(i),(i>=m)+2*(j>=m));
        }
        for(int i=0;i<L-a;i++)add(W(i),W(i-g),A(i),B(i+a),4);
        dfs();restore(0);
    }
};
int main(int argc,char **argv) {
    if(argc!=3)return 2;
    int n=stoi(argv[1]);
    if(n>maxn||n%2||n<6)return 2;
    init();
    Solver w;
    w.limit=stoull(argv[2]);
    auto dispatch=[&](int s,int a,int g) {
        if(min({s,a,g})<1||s+a+g>=n/2)throw invalid_argument("range");
        w.solve(n,s,a,g);
        if(w.nodes>w.limit||w.hits>1000) {
            // Defer the entire case, including any mask already seen.
            cout<<"defer "<<s<<' '<<a<<' '<<g<<' '<<w.nodes<<'\n';
        } else {
            for(auto& z:w.out)cout<<"hit "<<s<<' '<<a<<' '<<g<<' '<<z<<"\n";
            cout<<"done "<<s<<' '<<a<<' '<<g<<' '<<w.nodes<<'\n';
        }
    };
    int s,a,g;
    while(cin>>s>>a>>g) dispatch(s,a,g);
}
