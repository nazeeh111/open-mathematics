// Necessary sign parities for D and its inverse both fixed by H_*.
// Each bit of a compact word is an opposite pair j,-j with 1<=j<=18.
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <numeric>
using namespace std;
using M=uint64_t;
using U=uint32_t;
constexpr U L=(1u<<18)-1;
constexpr M J=(M(1)<<37)-1,I=J-1;
#define need(v) do{if(!(v)){cerr<<"error "<<__LINE__<<" "<<#v<<endl;exit(1);}}while(false)
static inline M rot(M x,unsigned d){return ((x<<d)&J)|(x>>(37-d));}
static inline int wt(M x){return __builtin_popcountll(x);}
static inline int low(M x){return __builtin_ctzll(x);}
static inline U bits(M a){return (a>>1)&L;}
static inline int ell(M x){return wt(bits(x));}
static M expand(U d){
    M s=0;
    for(U w=d;w;w&=w-1){int j=low(w)+1;s|=(M(1)<<j)|(M(1)<<(37-j));}
    return s;
}
static M mul(M x,M y){
    M z=0;
    for(;x;x&=x-1)z^=rot(y,low(x));
    return z;
}
static M power(M x,U k){
    M z=I;
    for(;k;k>>=1,x=mul(x,x))if(k&1)z=mul(z,x);
    return z;
}
struct Quad {
    M c[4];
    void set(M a,M b){
        c[0]=J^(a|b);c[1]=a&~b;c[2]=b&~a;c[3]=a&b;
    }
    M apply(M x)const{
        M z=mul(x,x);
        for(M f:c)z^=mul(x&f,f);
        return z;
    }
};
static M elt[L+1];
static U sq[18];
struct Rep{U i,w;};
static vector<Rep> reps;
void init(){
    for(int i=0;i<18;i++)sq[i]=1u<<(min((2*i+2),37-(2*i+2))-1);
    M g;
    for(int n=1;;n++){
        g=expand(n);bool ok=true;
        for(int h:{3,7,19,73})if(power(g,L/h)==I)ok=false;
        if(ok)break;
    }
    elt[0]=I;
    vector<bool> seen(1+L);
    for(unsigned i=1;i<=L;i++){
        elt[i]=mul(g,elt[i-1]);
        need(!seen[bits(elt[i])]);seen[bits(elt[i])]=true;
    }
    need(elt[L]==I&&!seen[0]);
    fill(seen.begin(),seen.end(),false);
    for(unsigned i=0;i<L;i++)if(!seen[i]){
        U k=i,w=0;
        do{
            for(U j:{k,(L-k)%L})if(!seen[j]){
                seen[j]=true;w++;
            }
            k=k*2%L;
        }while(k!=i);
        need(w&&36%w==0);reps.push_back({i,w});
    }
    cerr<<"gen "<<g<<" reps "<<reps.size()<<endl;
}
struct Base{
    U i;
    M a,b;
    Quad ac;
    U piv[19]{},lowpart[1024],highpart[512];
    int dim=0;U goal;
    U reduce(U x)const{
        U r=0;
        for(int h=0;h<19;h++)if(x>>h&1){
            if(piv[h])x^=piv[h];
            else r|=1u<<h;
        }
        return r;
    }
    void insert(U x){
        while(x){
            int k=low(x);
            if(piv[k])x^=piv[k];
            else {piv[k]=x;return;}
        }
    }
    U direct(U v)const{
        U w=reduce(v),s=0;
        for(int j=0,k=0;j<19;j++)if(!piv[j])s|=((w>>j)&1)<<(k++);
        return s;
    }
    U project(U v)const{return lowpart[v&1023]^highpart[v>>10];}
    void prepare(U exponent){
        i=exponent;a=elt[i];b=elt[L-i];ac.set(a,b);
        for(int j=0;j<18;j++){
            auto e=expand(1u<<j);
            insert((bits(ac.apply(e))<<1)|(ell(e&ac.c[0])&1));
        }
        dim=count(piv,piv+19,0u);
        for(unsigned j=0;j<1024;j++)lowpart[j]=direct(j);
        for(unsigned j=0;j<512;j++)highpart[j]=direct(j<<10);
        int half=ell(ac.c[0]);M y=((a^b)&(L<<1))|(half&1);
        M rhs=(half&1)?J:0;
        for(int j=0;j<37;j++)rhs^=M((wt(a&rot(b,j))>>1)&1)<<j;
        auto z=ac.apply(y)^rhs;
        need(expand(bits(z))==z);
        goal=project((bits(z)<<1)|((half>>1)&1));
    }
    M shift(M x,int h)const{return rot(x,h+1)^rot(x,36-h);}
    U adjust(U v,const Quad& c)const{
        M z=0;int h=__builtin_parity(v&bits(c.c[0]));
        for(int k=0;k<4;k++)for(U t=v&bits(c.c[k]);t;t&=t-1)z^=shift(c.c[k],low(t));
        return project((bits(z)<<1)|h);
    }
    bool fiber(U j,vector<U>& out)const{
        M x=elt[j],xi=elt[L-j],p=J^a^x,q=J^b^xi;
        Quad c;c.set(p,q);
        M f[4];
        for(int k=0;k<4;k++)f[k]=ac.c[k]^c.c[k];
        M basis[19]{};
        U z[18];int n=0;
        for(int k=0;k<18;k++){
            int color=int(((p>>(k+1))&1)|((q>>k)&2));
            M col=M(bits(shift(f[color],k))^sq[k])|M((color==1||color==2))<<18|M(1)<<(19+k);
            while(U t=U(col)&((1u<<19)-1)){
                int r=low(t);
                if(basis[r])col^=basis[r];
                else {basis[r]=col;col=0;break;}
            }
            if(col)z[n++]=U(col>>19);
        }
        if(!basis[18])return false;
        int k=int(i)-int(j);if(k<0)k+=L;
        M vv=elt[k]^elt[L-k];
        U val=project((bits(vv)<<1)|(ell(c.c[0])&1));
        out.clear();
        out.push_back(val^adjust(U(basis[18]>>19),c));
        for(int h=0;h<n;h++){
            U delta=adjust(z[h],c);
            if(find(out.begin(),out.end(),out[0]^delta)!=out.end())continue;
            for(int a=int(out.size());a;a--)out.push_back(out[a-1]^delta);
        }
        sort(out.begin(),out.end());
        return true;
    }
};
struct Counts{
    M single=0,pairs=0,fs=0,ft=0;
};
void run(int lo,int hi,U cycle){
    need(lo>=0&&lo<hi&&hi<=int(reps.size())&&L%cycle==0);
    auto start=clock();
    M pass=0,total=0,pairs=0,fs=0,ft=0;
    for(int a=lo;a<hi;a++){
        auto [i,w]=reps[a];
        if(i%(L/cycle))continue;
        Base calc{};calc.prepare(i);
        map<vector<U>,M> freq;
        Counts z;
        vector<U> t;
        for(U j=0;j<L;j+=L/cycle)if(calc.fiber(j,t)){
            z.single++;freq[t]++;
            M sig=elt[j];for(auto x:t)sig=sig*100003+x;
            z.fs+=sig;z.ft+=sig*sig;
        }
        for(auto& x:freq)for(auto& y:freq){
            bool ok=false;
            for(auto h:x.first)if(binary_search(y.first.begin(),y.first.end(),h^calc.goal)){ok=true;break;}
            if(ok)z.pairs+=x.second*y.second;
        }
        total+=M(w)*cycle*cycle;pass+=M(w)*z.single; pairs+=M(w)*z.pairs;
        fs+=z.fs;ft+=z.ft;
        if(hi==lo+1)cerr<<"case "<<i<<" "<<bits(elt[i])<<" "<<w<<" "<<calc.dim<<" "<<calc.goal<<" "<<freq.size()<<" "<<z.single<<" "<<z.pairs<<endl;
    }
    cout<<"range "<<lo<<" "<<hi<<" "<<cycle<<" "<<total<<" "<<pass<<" "<<pairs<<" "<<fs<<" "<<ft<<endl;
    cerr<<"cpu "<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
}
int main(){
    ios::sync_with_stdio(false);
    init();cout<<"catalogue "<<reps.size()<<endl;
    int lo,hi;U sub;
    while(cin>>lo>>hi>>sub)run(lo,hi,sub);
    need(cin.eof());
}
