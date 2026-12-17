// Filter a mirror support by successive powers of 1+z^h over F_2.
// At h=6, use size three without an odd-mass restriction. Size four
// stops at exponent eight and writes a packed record for the signed
// test. Records contain four aligned pairs of eight-bit parity words.
// For the theorem, h=7 with four allowed classes uses the condition
// that just one class has odd mass. Also run h=7 with three allowed
// classes without that condition. The 8,85 cases are spacing two.
// All other h in 8..16 use four allowed classes. Unused classes are legal.
// A hit reports the two entire supports in hexadecimal.
#include <array>
#include <fstream>
#include <algorithm>
#include <cstdint>
#include <cassert>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <vector>
#include <map>
#include <set>
#include <limits>
#include <numeric>
#ifdef NDEBUG
#error Enable assertions for the finite traversal.
#endif
using namespace std;
using Bits=uint64_t;
using Count=uint64_t;
using Key=__uint128_t;
inline int pop(Bits x){return __builtin_popcountll(x);}
inline int index1(Bits x){assert(x);return __builtin_ctzll(x);}
struct Word{
   Bits u[3]{};
   bool at(int k)const{return u[k/64]>>(k%64)&1;}
   void toggle(int k){u[k/64]^=Bits(1)<<(k%64);}
   Word operator^(const Word& y) const {return {u[0]^y.u[0],u[1]^y.u[1],u[2]^y.u[2]};}
   inline void right(){u[0]=(u[0]>>1)|(u[1]<<63);u[1]=(u[1]>>1)|(u[2]<<63);u[2]>>=1;}
   inline Bits dot(const Word& y)const{return (u[0]&y.u[0])^(u[1]&y.u[1])^(u[2]&y.u[2]);}
   inline int weight()const{return pop(u[0])+pop(u[1])+pop(u[2]);}
   int top()const{
       for(int j=2;j>=0;j--)if(u[j])return j*64+63-__builtin_clzll(u[j]);
       return -1;
   }
};
struct Pair{
   Word a,b;
   Pair operator^(const Pair& y) const {return {a^y.a,b^y.b};}
   int top()const{int i=b.top();return i<0?a.top():192+i;}
   inline void rotate(int n){
       bool x=a.at(0),y=b.at(0);
       a.right();b.right();
       if(x)a.toggle(n-1);
       if(y)b.toggle(n-1);
   }
   inline int dot(const Pair& y)const{return pop(a.dot(y.a)^b.dot(y.b))&1;}
   Pair fold(int h,int a) const{
       Pair p=*this;
       for(int i=169;i>=h*a;--i){
          bool l=p.a.at(i),r=p.b.at(i);if(!l&&!r)continue;
          for(int u=a;u>=0;u=(u-1)&a){
             if(l)p.a.toggle(i-h*(a-u));if(r)p.b.toggle(i-h*(a-u));
             if(!u)break;
          }
       }
       return p;
   }
};

struct Projection{
    int power=0,bits=0;
    array<Bits,170> col{};
};
struct Vec{
    Bits v[6]{};
    bool at(int i)const{return v[i/64]>>(i%64)&1;}
    void flip(int i){v[i/64]^=Bits(1)<<(i%64);}
};
struct Residues{
    int H,N;
    vector<Projection> layers;
    Word piv[170]{};
    int rk=0;
    // Find a basis of the coefficient tests as a function of the 169
    // ordinary lag sums. Extend that basis at each lift.
    void add(int a){
        int n=a*H;
        vector<Word> rows(n);
        for(int i=1;i<N;i++){
            Vec f{};f.flip(N-1-i);f.flip(N-1+i);
            for(int j=N-1+i;j>=n;--j)if(f.at(j))
                for(int u=a;;u=(u-1)&a){
                    f.flip(j-H*(a-u));if(!u)break;
                }
            for(int j=0;j<n;j++)if(f.at(j))rows[j].toggle(i);
        }
        Projection p;p.power=a;
        for(auto t:rows){
            int u;
            while((u=t.top())>=0&&piv[u].top()>=0)t=t^piv[u];
            if(u<0)continue;
            assert(p.bits<63);int b=p.bits++;
            piv[u]=t;rk++;
            for(int i=1;i<N;i++)if(t.at(i))p.col[i]|=Bits(1)<<b;
        }
        layers.push_back(p);
    }
    Residues(int h,int n,int mid):H(h),N(n){
        vector<int> a;
        for(int r=mid;r>1;r=(r+1)/2)a.push_back(r);
        a.push_back(1);reverse(a.begin(),a.end());
        a.push_back(2*mid);
        for(auto i:a)add(i);
        assert(2*mid*h>=n);
        cerr<<"basis "<<H;
        for(auto &p:layers)cerr<<" "<<p.power<<","<<p.bits;
        cerr<<" total "<<rk<<endl;
    }
};
vector<int> at(Word x){
    vector<int>a;
    for(int j=0;j<3;j++){
        Bits y=x.u[j];while(y){a.push_back(j*64+index1(y));y&=y-1;}
    }
    return a;
}
struct Layer{
    int inc=0,base=0;
    Count nodes=0,consistent=0,outputs=0;
    Bits init=0;
    vector<Bits> lookup,quadr;
    int previous=0;
    vector<Bits> table;
    void prepare(){
        // Tabulate evaluation of the quadratic part on blocks of four bits.
        int w=(base+3)/4;
        table.assign(256*w*(w+1)/2,0);
        int at=0;
        for(int i=0;i<w;i++)for(int j=0;j<=i;j++,at+=256){
            for(int a=0;a<16;a++)for(int b=0;b<16;b++){
                Bits q=0;
                for(int r=0;r<4;r++)if((a>>r&1)&&4*i+r<base){
                    int row=(4*i+r)*(base+1);
                    if(i==j)q^=quadr[row+base];
                    for(int s=0;s<4;s++)if((b>>s&1)&&4*j+s<4*i+r)
                        q^=quadr[row+4*j+s];
                }
                table[at+16*a+b]=q;
            }
        }
    }
    Bits rhs(Key x)const{
        Bits v=init;unsigned at=0;
        for(int i=0;i<base;i+=4){
            unsigned a=unsigned((x>>i)&15);
            Key z=x;
            for(int j=0;j<=i;j+=4,z>>=4,at+=256)
                v^=table[at+16*a+unsigned(z&15)];
        }
        return v;
    }
    // The current variables have zero mutual products at this precision.
    // The constant and all cross terms with previous variables are exact.
    void matrix(const Projection& p,const Pair &first,const vector<Pair>& gs){
        int b=base,t=b+inc;
        vector<vector<int>> xs,ys;
        for(int i=0;i<=t;i++){
            const auto& g=i==t?first:gs[i];
            xs.push_back(at(g.a));ys.push_back(at(g.b));
        }
        auto eval=[&](int i,int j){
            Bits v=0;
            if(i==j){
               for(int x:xs[i])for(int y:xs[i])if(y<x)v^=p.col[x-y];
               for(int x:ys[i])for(int y:ys[i])if(y<x)v^=p.col[x-y];
            }else{
               for(int x:xs[i])for(int y:xs[j])v^=p.col[abs(x-y)];
               for(int x:ys[i])for(int y:ys[j])v^=p.col[abs(x-y)];
            }
            return v;
        };
        init=eval(t,t);
        quadr.resize(b*(b+1));
        for(int i=0;i<b;i++){
            for(int j=0;j<i;j++)quadr[i*(b+1)+j]=eval(i,j);
            quadr[i*(b+1)+b]=eval(i,i)^eval(i,t);
        }
        previous=(b+7)/8;
        lookup.assign((1+256*previous)*inc,0);
        for(int j=0;j<inc;j++){
            int v=b+j;
            assert(!eval(v,v));
            for(int k=0;k<j;k++)assert(!eval(v,b+k));
            lookup[j]=eval(t,v);
            for(int i=0;i<b;i++)
               lookup[(1+256*(i/8)+(1<<(i%8)))*inc+j]=eval(i,v);
        }
        if(inc)for(int t=0;t<previous;t++)for(int s=1;s<256;s++)if(s&(s-1)){
            Bits *q=lookup.data()+(1+256*t)*inc;
            for(int j=0;j<inc;j++)q[s*inc+j]=q[(s&(s-1))*inc+j]^q[(s&-s)*inc+j];
        }
    }
};
int N,H;
ofstream compressed;
Residues *polys;
bool ordinary(Pair p){
    if(p.a.weight()+p.b.weight()!=N/2)return false;
    Pair f=p;
    for(int i=1;i<N;i++){
        f.a.right();f.b.right();
        if(p.dot(f))return false;
    }
    return true;
}
void hexword(Word a){
    int d=max(0,a.top()/4);
    for(int i=d;i>=0;i--)cout<<"0123456789abcdef"[(a.u[i/16]>>(4*(i%16)))&15];
}
struct Task{
    int h,mask,delta;
    vector<Pair> basis;
    vector<Layer> layers;
    Pair init;
    Count found=0;
    static void bump(Count& q){assert(q!=numeric_limits<Count>::max());++q;}
    bool allowed(int i,int which)const{
        if(i==0||i==N-1)return !i&&!which;
        int first=delta?delta:h;
        if(which&&i<first)return false;
        return mask>>((i-which*delta+h)%h)&1;
    }
    // First form the affine relaxation with odd parity on each mirror
    // pair. Then eliminate by projection, retaining a full-width basis.
    bool start(){
        for(int i=0;i<N/2;i++){
            vector<Pair> opts;
            for(int j:{i,N-1-i})for(int b:{0,1})if(allowed(j,b)){
                Pair p{};(b?p.b:p.a).toggle(j);opts.push_back(p);
            }
            if(opts.empty())return false;
            init=init^opts[0];
            for(size_t j=1;j<opts.size();j++)basis.push_back(opts[j]^opts[0]);
        }
        int b=0;
        for(auto& proj:polys->layers){
            Layer L;
            L.base=b;
            vector<Pair> piv(384),slots(384);
            for(int i=b;i<(int)basis.size();i++){
                Pair t=basis[i],x=t.fold(h,proj.power);
                int j;
                while((j=x.top())>=0&&piv[j].top()>=0){
                    x=x^piv[j];t=t^slots[j];
                }
                basis[i]=t;
                if(j<0)continue;

                piv[j]=x;slots[j]=t;
                swap(basis[b],basis[i]);b++;
            }
            L.inc=b-L.base;

            assert(b<=127&&L.inc<63);
            if(!layers.empty()){
                L.matrix(proj,init,basis);L.prepare();
            }
            layers.push_back(std::move(L));
            if(h==6&&pop(mask)==4&&proj.power==8)return true;
            if(b==(int)basis.size())break;
        }
        assert(b==(int)basis.size());
        return true;
    }
    // At h=6 and four classes, use a second test in signs.cpp.
    void save(Pair p){
        auto f=p.fold(6,8);
        Bits u=f.a.u[0],v=f.b.u[0];
        v=(v>>delta)|((v&((Bits(1)<<delta)-1))<<(48-delta));
        if((pop(u)+pop(v))%4!=1)return;
        Bits a=0;
        int k=0;
        for(int j=0;j<6;j++)if(mask>>j&1){
           int w=0;
           for(int i=0;i<8;i++)w|=(u>>(i*6+j)&1)<<i | (v>>(i*6+j)&1)<<(8+i);
           a|=Bits(w)<<(16*k++);
        }
        for(int j=0;j<8;j++)compressed.put(char((a>>(8*j))&255));
        bump(found);
    }
    // All powers have been tested, or the remaining projection is
    // injective. This final test uses every ordinary positive lag.
    void terminal(Pair p){
        if(h==6&&pop(mask)==4){save(p);return;}
        if(!ordinary(p))return;
        bump(found);
        cout<<"hit "<<h<<' '<<mask<<' '<<delta<<' ';hexword(p.a);cout<<' ';hexword(p.b);cout<<'\n';
    }
    void walk(int i,Key label,Pair p){
        if(i==int(layers.size())){terminal(p);return;}
        Layer& l=layers[i];
        bump(l.nodes);
        Bits cols[64],piv[64]{},ids[64],ker[64];int deg=0;
        int size=l.inc;
        Bits target=l.rhs(label);
        for(int j=0;j<size;j++)cols[j]=l.lookup[j];
        Key z=label;
        if(size)for(int t=0;t<l.previous;t++,z>>=8){
            const Bits *f=l.lookup.data()+(1+256*t+(z&255))*size;
            for(int j=0;j<size;j++)cols[j]^=f[j];
        }
        for(int j=0;j<size;j++){
            Bits x=cols[j],v=Bits(1)<<j;
            while(x){
                int u=index1(x);
                if(!piv[u]){piv[u]=x;ids[u]=v;break;}
                x^=piv[u];v^=ids[u];
            }
            if(!x)ker[deg++]=v;
        }
        Bits seed=0;
        while(target){
            int u=index1(target);
            if(!piv[u])return;
            target^=piv[u];seed^=ids[u];
        }
        bump(l.consistent);
        for(Bits j=0;j<(Bits(1)<<deg);j++){
            Bits add=j?ker[index1(j)]:seed;
            label^=Key(add)<<l.base;
            while(add){p=p^basis[l.base+index1(add)];add&=add-1;}
            bump(l.outputs);
            walk(i+1,label,p);
        }
    }
    void run(){
        if(!start()){cout<<"gap "<<h<<' '<<mask<<' '<<delta<<'\n';return;}
        Layer& l=layers[0];
        assert(l.inc<28);
        Pair p=init;
        for(unsigned i=0;i<(1u<<l.inc);i++){
            if(i)p=p^basis[index1(i)];
            bump(l.nodes);
            Pair z=p.fold(h,1),x=z;bool ok=true;
            for(int j=1;j<=h/2;j++){
                x.rotate(h);
                if(z.dot(x)){ok=false;break;}
            }
            if(!ok)continue;
            if(N==170&&h<=7&&pop(mask)==4){
                Bits u=z.a.u[0],v=z.b.u[0];
                v=(v>>delta)|((v&((Bits(1)<<delta)-1))<<(h-delta));
                if(pop(u^v)!=1)continue;
            }
            bump(l.outputs);bump(l.consistent);
            walk(1,Key(i^(i>>1)),p);
        }
        cout<<(h==6&&pop(mask)==4?"write ":"end ")<<h<<' '<<mask<<' '<<delta<<' '<<found;
        for(auto &d:layers)cout<<' '<<d.inc<<','<<d.nodes<<','<<d.consistent<<','<<d.outputs;
        cout<<'\n'<<flush;
    }
};
int main(int argc,char**argv){
    if(argc!=4&&argc!=5)return 2;
    N=atoi(argv[1]);H=atoi(argv[2]);int r=atoi(argv[3]);
    bool proof=N==170;
    if(proof){
        assert(6<=H&&H<=16&&(r==4||(H<=7&&r==3)));
    }else assert(N==10&&H==3&&r==1);
    assert(N>2&&N<=170&&N%4==2&&H<=16);
    if(proof&&H==6&&r==4){
        if(argc!=5)return 2;
        compressed.open(argv[4],ios::binary);
        assert(compressed);
    }else if(argc!=4)return 2;
    int mid=proof?(H==7?(r==3?13:14):(85+H-1)/H+1):2;
    Residues rss(H,N,mid);polys=&rss;
    for(int mask=1;mask<(1<<H);mask+=2)if(pop(mask)==r){
        for(int k=0;k<H;k++){
           if(proof&&gcd(H,k)>2)continue;
           if(proof&&H==8&&mask==85)continue;
           if(proof&&H==6&&((((mask>>3)|mask)&7)!=7||mask==21))continue;
           Task t;t.h=H;t.mask=mask;t.delta=k;t.run();
        }
        cerr<<"mask "<<mask<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    if(compressed.is_open()){compressed.close();assert(compressed);}
    return !cout.flush();
}
