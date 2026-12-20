// Positive certificates for simple quartic graphs on sixteen vertices.
// Work per record is independent. A line either exhibits a full rank set,
// displays a nontrivial small cut, or gives a list of transition words.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Bits=uint32_t;
using Long=uint64_t;
constexpr Bits b(int v) {return Bits(1)<<v;}
int first(Bits x){return __builtin_ctz(x);}
int degree(Bits x){return __builtin_popcount(x);}
int parity(Bits x){return __builtin_parity(x);}
void demand(bool ok){if(!ok)throw runtime_error("unexpected graph or no balanced partition");}
constexpr Bits all=~Bits(0);
constexpr Bits vertices=65535u;
struct Graph {
    Bits edges[16]{},adj[16]{},interlace[16]{};
    int u[32],v[32],m=0;
    explicit Graph(const string& line) {
        demand(line.size()==21 && line[0]=='O');
        int p=0;
        for(int j=1;j<16;j++)for(int i=0;i<j;++i,++p)
            if((line[1+p/6]-63)&(32>>(p%6))) {
                demand(m<32);
                u[m]=i;v[m]=j;
                edges[i]|=b(m);edges[j]|=b(m);
                adj[i]|=b(j);adj[j]|=b(i);
                ++m;
            }
        demand(m==32);
        for(Bits s:edges)demand(degree(s)==4);
    }
    int other(int x,int e)const{return x^u[e]^v[e];}
    // Integrated changes at the two occurrences on an Euler tour give
    // the local coordinates (x[v], sum of x over interlacing vertices).
    Bits setup() {
        int stack[33]{},word[33],s=1,k=0;
        Bits left=all,seen=0;
        while(s) {
            int i=stack[s-1];seen|=b(i);
            Bits z=left&edges[i];
            if(z){stack[s++]=other(i,first(z));left^=z&-z;}
            else{word[k++]=i;--s;}
        }
        if(left)return seen;
        demand(k==33);
        Bits cur=0;
        for(int i=0;i<32;i++) {
            int x=word[i];
            interlace[x]^=cur;
            cur^=b(x);
        }
        return 0;
    }
    bool good(Bits S)const {
        Bits pivot[16]{};
        for(Bits t=S;t;t&=t-1) {
            Bits x=interlace[first(t)]&~S;
            while(x && pivot[first(x)])x^=pivot[first(x)];
            if(!x)return false;
            pivot[first(x)]=x;
        }
        return true;
    }
    // It is sufficient for this optional search to find one bad cut.
    Bits split()const {
        uint8_t size[1<<15];size[0]=0;
        for(Bits x=1;x<b(15);x++) {
            Bits y=x&(x-1);
            size[x]=size[y]+4-2*degree(adj[first(x)]&y);
            if(y && size[x]<=4 && x!=b(15)-1)return x;
        }
        return 0;
    }
};
struct Fallback {
    const Graph& g;
    Bits rings[16]{},signature=0;
    Bits tree=0;
    int chord[17],count=0;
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
        for(int i=15;i>=0;--i) {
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
            for(int e=0;e<32;e++)if(parity(marked&(b(g.u[e])|b(g.v[e])))) {
                marked|=b(g.u[e])|b(g.v[e]);tree|=b(e);added=true;
            }
            demand(added);
        }
        int k=0;
        for(Bits t=all^tree;t;t&=t-1)chord[k++]=first(t);
        demand(k==17);
    }
    // For the first still uncovered signature construct just one
    // partition. Mark all further signatures that the partition certifies.
    vector<int> certificates() {
        vector<int> answer;
        vector<Bits> todo(65536);
        for(Bits x=0;x<65536;x++)todo[x]=x;
        while(!todo.empty()) {
            Bits x=todo.back();
            signature=parity(x)?b(chord[16]):0;
            for(Bits t=x;t;t&=t-1)signature|=b(chord[first(t)]);
            demand(search(all));
            answer.push_back(encode());
            Bits eq[16]{};
            for(int i=0;i<count;i++)
                for(int j=0;j<16;j++)
                    if(parity(rings[i]&(b(chord[j])|b(chord[16]))))eq[i]|=b(j);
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
    ios::sync_with_stdio(false);cin.tie(nullptr);
    vector<Bits> masks;
    for(Bits j=1;j<b(15);j++)if(degree(j)==8)masks.push_back(j);
    uint32_t seed=173;
    for(int i=int(masks.size())-1;i>0;i--) {
        seed=1664525u*seed+1013904223u;
        swap(masks[i],masks[seed%(i+1)]);
    }
    int rows=0,cuts=0,direct=0,words=0;
    string line;
    while(getline(cin,line)) {
        ++rows;
        Graph g(line);
        Bits cut=g.setup(),basis=0;
        if(!cut)for(size_t i=0;i<masks.size();i++) {
            if(i==80 && (cut=g.split()))break;
            if(g.good(masks[i])){basis=masks[i];break;}
        }
        cout<<line<<' ';
        if(cut){cout<<-int(cut);++cuts;}
        else if(basis)cout<<basis;
        else {
            ++direct;
            vector<int> cert=Fallback(g).certificates();
            words+=int(cert.size());
            cout<<0<<' '<<cert.size();
            for(int w:cert)cout<<' '<<w;
        }
        cout<<'\n';
    }
    cout.flush();demand(cin.eof() && cout);
    cerr<<"records "<<rows<<" cuts "<<cuts<<" direct "<<direct<<" words "<<words<<endl;
    return 0;
} catch(const exception& ex){cerr<<"strong-search: "<<ex.what()<<endl;return 1;}
