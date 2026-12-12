// Seek a short proof for each order-17 graph. No filtering by girth or order
// of the automorphism group. Negative output witnesses a cut, never a failed search.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Set=uint32_t;
constexpr Set site(int i){return Set(1)<<i;}
constexpr Set total=site(17)-1;
int low(Set x){return __builtin_ctz(x);}
int pop(Set x){return __builtin_popcount(x);}
int odd(Set x){return __builtin_parity(x);}
void demand(bool ok){if(!ok)throw runtime_error("invalid graph or missed signing");}

struct Equations {
    Set piv[17]{};
    int rank=0;
    // Can a linear form take value one on all supplied kernel vectors?
    bool contradiction(Set w) {
        w|=site(17);
        while(w) {
            int j=low(w);
            if(j==17)return true;
            if(!piv[j]){piv[j]=w;++rank;return false;}
            w^=piv[j];
        }
        return false;
    }
};
struct Input {
    Set adj[17]{},interlace[17]{};
    explicit Input(const string& s) {
        demand(s.size()==24 && s[0]=='P');
        int p=0;
        for(int j=1;j<17;++j)for(int i=0;i<j;++i,++p)
            if((s[1+p/6]-63)&(32>>(p%6))) {
                adj[i]|=site(j);adj[j]|=site(i);
            }
        for(Set a:adj)demand(pop(a)==4);
    }
    Set tour() {
        Set a[17];copy(adj,adj+17,a);
        int stack[35]{},k=1;
        Set seen=0,current=0;
        while(k) {
            int u=stack[k-1];seen|=site(u);
            if(a[u]) {
                int v=low(a[u]);stack[k++]=v;
                a[u]^=site(v);a[v]^=site(u);
            } else if(--k) {
                interlace[u]^=current;
                current^=site(u);
            }
        }
        for(int i=0;i<17;i++)interlace[i]&=~site(i);
        return seen==total?0:seen;
    }
    Set cut()const {
        uint8_t size[1<<16];size[0]=0;
        for(Set x=1;x<site(16)-1;x++) {
            Set y=x&(x-1);size[x]=size[y]+4-2*pop(adj[low(x)]&y);
            if(y && size[x]<=4)return x;
        }
        return 0;
    }
    // On a seven-set, solve x[S]=0 and (A x)[S]=0. Each full-rank
    // two-row restriction outside S gives a line in this 3-space.
    Set lines(Set s,Set (&z)[3])const {
        Set piv[17]{},free=total^s;
        for(Set a=s;a;a&=a-1) {
            Set row=interlace[low(a)]&~s;
            while(row && piv[low(row)])row^=piv[low(row)];
            if(!row)return 0;
            piv[low(row)]=row;
            free^=row&-row;
        }
        for(Set& a:z){a=free&-free;free&=free-1;}
        for(Set a=total^s;a;) {
            int j=31-__builtin_clz(a);
            if(piv[j])for(Set& v:z)v|=Set(odd(v&piv[j]))<<j;
            a^=site(j);
        }
        Set hits=0;
        for(Set a=total^s;a;a&=a-1) {
            int j=low(a);
            Set x=0,y=0;
            for(int t=0;t<3;t++) {
                x|=((z[t]>>j)&1)<<t;
                y|=Set(odd(z[t]&interlace[j]))<<t;
            }
            if(x && y && x!=y) {
                int k=1;
                while(odd(x&k)||odd(y&k))++k;
                hits|=site(k);
            }
        }
        return hits;
    }
};
bool triple[256]{};
void initialize() {
    for(int h=0;h<256;h++)for(int a=1;a<8;a++)for(int b=1;b<a;b++)
        if((h&site(a)) && (h&site(b)) && (h&site(a^b)))triple[h]=true;
}
using Bits=uint64_t;
constexpr Bits b(int i){return Bits(1)<<i;}
constexpr Bits vertices=total;
constexpr Bits all=b(34)-1;
int first(Bits x){return __builtin_ctzll(x);}
int degree(Bits x){return __builtin_popcountll(x);}
int parity(Bits x){return __builtin_parityll(x);}
struct Graph {
    Bits edges[17]{};
    int u[34]{},v[34]{};
    explicit Graph(const Input& g) {
        int m=0;
        for(int j=1;j<17;j++)for(int i=0;i<j;i++)if(g.adj[j]&site(i)) {
            u[m]=i;v[m]=j;edges[i]|=b(m);edges[j]|=b(m);++m;
        }
    }
    int other(int x,int e)const{return x^u[e]^v[e];}
};
struct Fallback {
    const Graph& g;
    Bits rings[17]{},signature=0;
    Bits tree=0;
    int chord[18],count=0;
    bool search(Bits left,int index=0) {
        if(!left){count=index;return true;}
        Bits choices=left;
        for(Bits s:g.edges)if(degree(s&left)==2){choices=s&left;break;}
        int e=first(choices);
        return grow(left,index,g.u[e],g.v[e],b(g.u[e]),b(e));
    }
    bool grow(Bits left,int index,int start,int at,Bits seen,Bits path) {
        if(at==start) {
            if(parity(signature&path))return false;
            rings[index]=path;
            return search(left^path,index+1);
        }
        if(seen&b(at))return false;
        for(Bits t=(left^path)&g.edges[at];t;t&=t-1)
            if(grow(left,index,start,g.other(at,first(t)),seen|b(at),path|(t&-t)))return true;
        return false;
    }
    int encode()const {
        int ans=0;
        for(int i=16;i>=0;--i) {
            Bits s=g.edges[i],f=s&-s;
            int k=0;
            while(k<count && !(rings[k]&f))++k;
            demand(k<count);
            Bits other=(s^f)&rings[k];
            demand(degree(other)==1);
            ans=ans*3+degree(s&(other-1))-1;
        }
        return ans;
    }
    explicit Fallback(const Graph& h):g(h) {
        Bits marked=1;
        while(marked!=vertices) {
            bool added=false;
            for(int e=0;e<34;e++)if(parity(marked&(b(g.u[e])|b(g.v[e])))) {
                marked|=b(g.u[e])|b(g.v[e]);tree|=b(e);added=true;
            }
            demand(added);
        }
        int k=0;
        for(Bits t=all^tree;t;t&=t-1)chord[k++]=first(t);
        demand(k==18);
    }
    // For the first still uncovered signature construct just one
    // partition. Mark all further signatures that the partition certifies.
    vector<int> certificates() {
        vector<int> answer;
        vector<Bits> todo(131072);
        for(Bits x=0;x<131072;x++)todo[x]=x;
        while(!todo.empty()) {
            Bits x=todo.back();
            signature=parity(x)?b(chord[17]):0;
            for(Bits t=x;t;t&=t-1)signature|=b(chord[first(t)]);
            demand(search(all));
            answer.push_back(encode());
            Bits eq[17]{};
            for(int i=0;i<count;i++)
                for(int j=0;j<17;j++)
                    if(parity(rings[i]&(b(chord[j])|b(chord[17]))))eq[i]|=b(j);
            size_t n=0;
            for(Bits z:todo) {
                for(int i=0;i<count;i++)if(parity(z&eq[i])){todo[n++]=z;break;}
            }
            demand(n<todo.size());
            todo.resize(n);
        }
        return answer;
    }
};
int main() try {
    ios::sync_with_stdio(false);cin.tie(nullptr);initialize();
    vector<Set> sets;
    for(Set i=1;i<total;i++)if(pop(i)==7)sets.push_back(i);
    Set seed=0x656965;
    for(int i=int(sets.size())-1;i>0;--i) {
        seed=1664525u*seed+1013904223u;
        swap(sets[i],sets[seed%(i+1)]);
    }
    uint64_t rows=0,cuts=0,single=0,several=0,direct=0,words=0;
    string line;
    while(getline(cin,line)) {
        Input g(line);Set bad=g.tour();
        ++rows;
        Set saved[18]{};int count=0;
        bool combined=false;
        if(!bad) {
            Equations eq;
            for(int i=0;i<512;i++) {
                Set s=sets[i],z[3];
                Set h=g.lines(s,z);
                if(triple[h]) {count=1;saved[0]=s;combined=true;break;}
                int old=eq.rank;
                for(Set y=h;y;y&=y-1) {
                    Set w=0;
                    for(Set r=low(y);r;r&=r-1)w^=z[low(r)];
                    if(eq.contradiction(w)){combined=true;break;}
                }
                if(eq.rank>old || combined)saved[count++]=s;
                if(combined)break;
                if(i==63 && (bad=g.cut()))break;
            }
        }
        if(bad){cout<<-int(bad)<<'\n';++cuts;}
        else if(combined) {
            if(count==1){cout<<saved[0]<<'\n';++single;}
            else {
                cout<<1<<' '<<count;
                for(int i=0;i<count;++i)cout<<' '<<saved[i];
                cout<<'\n';++several;
            }
        } else {
            Graph f(g);
            vector<int> proof=Fallback(f).certificates();
            cout<<0<<' '<<proof.size();
            for(int word:proof)cout<<' '<<word;
            cout<<'\n';++direct;words+=proof.size();
        }
    }
    cout.flush();demand(cin.eof() && cout);
    cerr<<rows<<' '<<single<<' '<<several<<' '<<cuts<<' '<<direct<<' '<<words<<endl;
}catch(const exception& e){cerr<<"odd-search: "<<e.what()<<endl;return 1;}
