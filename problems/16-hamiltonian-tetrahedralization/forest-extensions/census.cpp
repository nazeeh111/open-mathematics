// Enumerate plane graphs H[U+R] from a root side, with a pentagonal opening R.
// Every retained edge is old. No protected disk is geometrically modified.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <utility>
#include <vector>
using namespace std;

using Mask = uint64_t;
constexpr int cap=55;
constexpr Mask one(int i){return Mask(1)<<i;}
constexpr Mask outer=(1<<5)-1;
int pop(Mask x){return __builtin_popcountll(x);}
int first(Mask x){assert(x);return __builtin_ctzll(x);}
struct Graph {
    array<Mask,cap> adj{}, cyc{};
    Mask low=0;
    int n=5, hi=0, anchor=0;
    Graph(){
        for(int j=0;j<5;j++)adj[j]=one((j+1)%5)|one((j+4)%5);
    }
    bool add(int x,int y){
        assert(x!=y);
        if(adj[x]&one(y))return false;
        if(y<5&&x<5)return false;
        if(y<5)swap(x,y);
        if(x<5 && (adj[y]&outer&~adj[x]))return false;
        for(Mask w=adj[y];w;w&=w-1)
            if(pop(adj[first(w)]&adj[x])>=2)return false;
        for(Mask w=adj[x];w;w&=w-1)
            if(pop(adj[first(w)]&adj[y])>=2)return false;
        if(low&one(x) && low&one(y)){
            // A new cycle in the low subgraph cannot reuse a cyclic edge.
            int queue[cap],parent[cap],size=1;
            queue[0]=x;
            Mask seen=one(x);
            for(int i=0;i<size;++i){
                int v=queue[i];
                for(Mask w=adj[v]&low&~seen;w;w&=w-1){
                    int u=first(w);
                    parent[u]=v;
                    queue[size++]=u;
                    seen|=one(u);
                }
            }
            if(seen&one(y)){
                for(int v=y;v!=x;v=parent[v]){
                    int a=parent[v];
                    if(cyc[v]&one(a))return false;
                    cyc[v]|=one(a);
                    cyc[a]|=one(v);
                }
                cyc[x]|=one(y);
                cyc[y]|=one(x);
            }
        } else if(!(low&(one(x)|one(y))))++anchor;
        adj[x]|=one(y);
        adj[y]|=one(x);
        return true;
    }
    bool common(int v) const {
        if(pop(adj[v])!=4 || !(one(v)&low))return false;
        for(Mask s=adj[v];s;s&=s-1)
            if(pop(adj[first(s)]&adj[v])!=2)return false;
        return true;
    }
    bool chained() const {
        Mask seen=one(5);
        for(Mask q=seen;q;){
            int v=first(q);
            Mask fresh=adj[v]&~outer&~seen;
            q=(q^one(v))|fresh;
            seen|=fresh;
        }
        return (seen|outer)==one(n)-1;
    }
};

struct Partition {
    int head[cap];
    bool merge(int x,int y){
        while(head[x]!=x)x=head[x];
        while(head[y]!=y)y=head[y];
        if(x==y)return false;
        head[x]=y;
        return true;
    }
};
bool color(const Graph& G,Mask W,Mask used,Partition d){
    if(used==one(G.n)-1)return true;
    int v=-1,priority=-1;
    for(Mask s=(one(G.n)-1)&~used;s;s&=s-1){
        int i=first(s);
        int z=pop(used&G.adj[i])*64+pop(G.adj[i]);
        if(z>priority){priority=z;v=i;}
    }
    assert(v>=0);
    for(int c=0;c<=1;++c){
        Partition next=d;
        Mask close=G.adj[v]&used&(c?W:~W);
        bool ok=true;
        for(Mask u=close;u;u&=u-1)if(!next.merge(v,first(u))){ok=false;break;}
        if(ok && color(G,W|(c?one(v):0),used|one(v),next))return true;
    }
    return false;
}
bool solved(const Graph& G){
    for(int m=1;m<16;m++){
        int flip[5],r=0;
        Partition p{};
        for(int i=0;i<G.n;i++)p.head[i]=i;
        for(int i=0;i<5;i++){
            int j=(i+1)%5;
            if(((m>>i)^(m>>j))&1)flip[r++]=j;
            else if(!p.merge(i,j))abort();
        }
        assert(r==2||r==4);
        for(int j=0;j<r/2;j++){
            Partition q=p;
            if(r==4 && !q.merge(flip[j],flip[j+2]))abort();
            if(!color(G,m,outer,q))return false;
        }
    }
    return true;
}

struct Site{
    int id,deg;
};
using Rim=vector<Site>;
struct Query{
    int k,q,d;
    uint64_t calls=0,checked=0;
    map<int,int> orders;
    void final(const Graph& G){
        if(G.n<=5 || !G.chained())return;
        for(int i=5;i<G.n;++i){
            assert(pop(G.adj[i])>=4);
            if(G.common(i))return;
        }
        if(!solved(G)){
            cerr<<"Countercase k="<<k<<" q="<<q<<" d limit="<<d<<" n="<<G.n<<"\n";
            for(int v=0;v<G.n;v++){
                cerr<<v<<":";
                for(Mask w=G.adj[v];w;w&=w-1)cerr<<" "<<first(w);
                cerr<<"\n";
            }
            exit(2);
        }
        ++checked;++orders[G.n-5];
    }
    static int sum(const Rim& r){
        int a=0;for(Site s:r)a+=s.deg;return a;
    }
    static int zeros(const Rim& r,int& pos){
        int b=int(r.size()),best=-1;
        pos=0;
        for(int i=0;i<b;i++)if(r[i].deg){
            int z=0;
            while(z<b-1 && !r[(i+1+z)%b].deg)++z;
            if(z>best){best=z;pos=i;}
        }
        return best;
    }
    void go(const Graph& G,vector<Rim>& sub,int K,int D){
        ++calls;
        if(G.low && G.n-5>5*(G.hi+K)+k+q-3-2*G.anchor)return;
        if(sub.empty()){
            if(!K)final(G);
            return;
        }
        int selected=0,pos=0,best=-1,need=0,odd=0;
        for(size_t i=0;i<sub.size();i++){
            auto& r=sub[i];
            int b=int(r.size()),a=sum(r);
            assert(b>=3);
            if(a==1)return;
            if(!a)need+=max(0,b-4);
            else {
                odd+=a&1;
                need+=max(0,b-4-a-(a&1));
            }
            if(b<=4 && a){
                if(b<4 || a!=2 || r[0].deg!=r[2].deg || r[1].deg!=r[3].deg)return;
            }
            int p,z=zeros(r,p);
            int score=(z<0?100000:100*z)+100-b;
            if(score>best){best=score;selected=int(i);pos=p;}
        }
        if(odd>K || ((K-odd)&1) || need>K-odd+D)return;
        swap(sub[selected],sub.back());
        Rim r=std::move(sub.back());sub.pop_back();
        int b=int(r.size());
        if(!sum(r)){
            if(b<=4+D)go(G,sub,K,D-max(0,b-4));
        } else {
            rotate(r.begin(),r.begin()+pos,r.end());
            int end=1;while(end<b && !r[end].deg)++end;
            if(end<b && end+1<=4+D){
                vector<int> pat{end};
                grow(G,sub,r,K,D,pat,end,0);
            }
            rotate(r.begin(),r.end()-pos,r.end());
        }
        sub.push_back(std::move(r));swap(sub[selected],sub.back());
    }
    void grow(const Graph& g,vector<Rim>& sub,const Rim& r,int K,int D,
              vector<int>& pat,int last,int used){
        int b=int(r.size());
        // pat consists of consecutive old or new sites along the rest of this face.
        int len=pat[0]+int(pat.size());
        if(len>=3 && (b>4||len<=4)){
            pat.push_back(b);
            fill(g,sub,r,K,D-max(0,len-4),pat,used);
            pat.pop_back();
        }
        if(len>=4+D || b==4)return;
        for(int i=last+1;i<b;i++){
            pat.push_back(i);
            grow(g,sub,r,K,D,pat,i,used);
            pat.pop_back();
        }
        if(g.n+used<cap){
            pat.push_back(b+used+1);
            grow(g,sub,r,K,D,pat,last,used+1);
            pat.pop_back();
        }
    }
    void fill(const Graph& g,vector<Rim>& sub,const Rim& r,int K,int D,
              const vector<int>& pat,int used){
        int b=int(r.size());
        int left[cap]={},seen[cap]={},x[cap]={},y[cap]={};
        for(auto t:r)left[t.id]=t.deg;
        vector<Rim> parts;
        vector<pair<int,int>> edges;
        int start=0;
        for(int i=1;i<int(pat.size());i++)if(pat[i]<=b){
            int a=pat[start],z=pat[i];
            if(z>a+1 || i>start+1){
                int v=r[a].id,w=r[z%b].id;
                if(--left[v]<0||--left[w]<0)return;
                Rim part;
                for(int j=a;j<=z;j++)part.push_back(r[j%b]);
                for(int j=i-1;j>start;j--){
                    int t=g.n+pat[j]-b-1;
                    part.push_back({t,2});
                    edges.emplace_back(w,t);w=t;
                }
                edges.emplace_back(w,v);
                int idx=parts.size();
                for(int j=0;j<int(part.size());++j){
                    int t=part[j].id;
                    if(seen[t]==0)x[t]=idx*cap+j;
                    else y[t]=idx*cap+j;
                    ++seen[t];
                }
                parts.push_back(std::move(part));
            }
            start=i;
        }
        if(parts.empty())return;
        vector<int> split;
        for(auto t:r){
            int i=t.id;
            if(!seen[i] && left[i])return;
            if(seen[i] && left[i]){
                parts[x[i]/cap][x[i]%cap].deg=left[i];
                if(seen[i]>1)split.push_back(i);
            } else if(seen[i])parts[x[i]/cap][x[i]%cap].deg=0;
            if(seen[i]>1)parts[y[i]/cap][y[i]%cap].deg=0;
        }
        auto distribute=[&](auto& self, const Graph& G,int j,int kleft)->void{
            if(j<int(split.size())){
                int i=split[j];
                for(int a=0;a<=left[i];a++){
                    parts[x[i]/cap][x[i]%cap].deg=a;
                    parts[y[i]/cap][y[i]%cap].deg=left[i]-a;
                    self(self,G,j+1,kleft);
                }
                return;
            }
            for(auto& p:parts)sub.push_back(p);
            go(G,sub,kleft,D);
            sub.resize(sub.size()-parts.size());
        };
        auto allocate=[&](auto& self,Graph& G,int kleft)->void{
            if(G.n==g.n+used){
                Graph next=G;
                for(auto [v,w]:edges)
                    if(!next.add(v,w))return;
                for(auto [v,w]:edges)
                    if(next.common(v)||next.common(w))return;
                distribute(distribute,next,0,kleft);
                return;
            }
            int v=G.n++;
            for(int a=0;a<=kleft;a++){
                parts[x[v]/cap][x[v]%cap].deg=2+a;
                if(a)++G.hi;else G.low|=one(v);
                self(self,G,kleft-a);
                if(a)--G.hi;else G.low^=one(v);
            }
            --G.n;
        };
        Graph seed=g;
        allocate(allocate,seed,K);
    }
    void run(){
        auto start=chrono::steady_clock::now();
        array<int,5> a{};
        auto build=[&](auto& self,int j,int left)->void{
            if(j<5){
                for(int p=(d?0:1);p<=left;p++){
                    a[j]=p;
                    self(self,j+1,left-p);
                }
                return;
            }
            if(left)return;
            for(int i=0;i<5;i++)for(int sign:{1,4}){
                array<int,5>b{};
                for(int t=0;t<5;t++)b[t]=a[(i+sign*t)%5];
                if(b<a)return;
            }
            Rim r;
            for(int i=0;i<5;i++)r.push_back({i,a[i]});
            vector<Rim> st{r};
            go(Graph{},st,k,d);
        };
        build(build,0,q);
        cout<<k<<' '<<q<<' '<<d<<" calls "<<calls<<" checked "<<checked;
        for(auto [u,r]:orders)cout<<" "<<u<<"="<<r;
        cout<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
    Query(int a,int b,int c):k(a),q(b),d(c){
        assert(6*k+q+2<=cap);
    }
};
int main(int argc,char**argv){
    if(argc!=4)return 1;
    Query(atoi(argv[1]),atoi(argv[2]),atoi(argv[3])).run();
}
