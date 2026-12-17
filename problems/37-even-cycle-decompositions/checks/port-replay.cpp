// Check every six-bit witness by completing and tracing transition systems.
// Each of the three temporary edges must have its own simple cycle. The
// terminal assignment prescribes its weight. All permanent edges weigh one.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <stdexcept>
using namespace std;
using Mask=uint32_t;
Mask unit(int i){return Mask(1)<<i;}
int indexOf(Mask x){return 31-__builtin_clz(x);}
void check(bool ok,const char* reason){if(!ok)throw runtime_error(reason);}

struct Routes {
    int n,q=0,port[6],last[30]{},sign;
    Mask star[15]{},unpaired=0,marker=0;
    int next[15][30];
    int checked=0;
    explicit Routes(const string& key,int h):n(key.at(0)-63),sign(h) {
        check(n>=6 && n<=15,"order");
        check(h>=0 && h<=31 && __builtin_parity(h),"not an odd bit vector");
        int a=0,b=1;
        for(size_t k=1;k<key.size();++k)for(int j=32;j && b<n;j/=2) {
            if((key[k]-63)&j) {
                check(q<2*n-3,"excess edges");add(a,b);
            }
            if(++a==b){++b;a=0;}
        }
        check(b==n && q==2*n-3,"internal count");
        int ports=0;
        for(int i=0;i<n;++i) {
            if(__builtin_popcount(star[i])==4)continue;
            check(__builtin_popcount(star[i])==3 && ports<6,"degree");
            port[ports++]=i;
        }
        check(ports==6,"six terminals");
    }
    void add(int x,int y) {
        star[x]|=unit(q);star[y]|=unit(q);last[q]=x^y;++q;
    }
    void couple(int v,int e,int f) {
        next[v][e]=f;next[v][f]=e;
    }
    // Choose partners on both incidences of each actual edge as it is used.
    // In a closed portion its two transitions are final. Backtracking only
    // changes transitions in the open suffix.
    bool enter(Mask available) {
        if(!available)return true;
        int e=indexOf(available),x=0;
        while(!(star[x]&unit(e)))++x;
        return extend(available^unit(e),x,e,x^last[e],e,unit(x),
                      (marker>>e)&1);
    }
    bool extend(Mask available,int origin,int start,int v,int incoming,Mask visited,int bit) {
        if(v==origin) {
            if(bit)return false;
            couple(v,incoming,start);
            return enter(available);
        }
        if(visited&unit(v))return false;
        Mask choices=star[v]&available&~unpaired;
        while(choices) {
            int f=indexOf(choices); choices^=unit(f);
            int w=v^last[f];
            if((visited&unit(w)) && (w!=origin || !bit))continue;
            couple(v,incoming,f);
            if(extend(available^unit(f),origin,start,w,f,visited|unit(v),bit^1))
                return true;
        }
        return false;
    }
    void trace() const {
        Mask todo=unit(q)-1;
        while(todo) {
            int start=__builtin_ctz(todo),e=start,x=n-1;
            while(!(star[x]&unit(e)))--x;
            int v=x,parity=0,shortcuts=0;Mask seen=0;
            do {
                check((todo&unit(e)) && !(seen&unit(v)),"repetition");
                seen|=unit(v);todo^=unit(e);
                parity^=(marker>>e)&1;
                shortcuts+=(unpaired>>e)&1;
                v^=last[e];
                int f=next[v][e];
                check(f>=0 && f<q && (star[v]&unit(f)) && next[v][f]==e,"transition");
                e=f;
            } while(e!=start);
            check(v==x && !parity && shortcuts<=1,"invalid orbit");
        }
    }
    void verify() {
        int perm[6]={0,1,2,3,4,5};
        // Use the unique ordering with each pair increasing and the
        // first members increasing. This is independent of the search order.
        do {
            if(perm[0]!=0 || perm[2]>perm[3] || perm[4]>perm[5] || perm[2]>perm[4])
                continue;
            unpaired=0;marker=unit(q)-1;
            for(int j=0;j<6;j+=2) {
                int i=perm[j],k=perm[j+1];
                if(((sign>>i)^(sign>>k))&1)marker|=unit(q);
                unpaired|=unit(q);
                add(port[i],port[k]);
            }
            check(enter(unit(q)-1),"no transition system");
            trace();
            ++checked;
            q-=3;
            for(int v:port)star[v]&=~unpaired;
        } while(next_permutation(perm,perm+6));
        check(checked==15,"pairing count");
    }
};
int main(int argc,char**argv) try {
    check(argc==3,"usage: port-replay selected-input bit-vectors");
    ifstream in(argv[1]),labels(argv[2]);check(in&&labels,"inputs");
    string s;int rows[16]{},coverage[16]{};
    while(getline(in,s)) {
        try {
            int h;check(bool(labels>>h),"missing bit vector");
            Routes r(s,h);r.verify();
            ++rows[r.n];coverage[r.n]+=r.checked;
        }catch(...){cerr<<"at "<<s<<'\n';throw;}
    }
    string extra;check(in.eof() && !(labels>>extra) && labels.eof(),"input lengths");
    cout<<"order witnesses pairings\n";
    for(int n=6;n<=15;++n)if(rows[n])
        cout<<n<<' '<<rows[n]<<' '<<coverage[n]<<endl;
    return 0;
}catch(const exception& e) {cerr<<"port-replay: "<<e.what()<<endl;return 1;}
