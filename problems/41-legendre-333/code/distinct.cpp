// Distinct order-three actions. Conditional projection sieve modulo 3.
// Rows have 13 representative columns in the cosets 2^i<10> and zero.
// Input a sequence of pairs of margins as given by thirtyseven.cpp.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using F=uint32_t;
using U=uint64_t;
using T=array<int,3>;
using Margin=array<int,13>;
using Row=array<int,111>;
static constexpr int P=255297337,H=138294183;
static void need(bool b){if(!b){cerr<<"distinct: failed check\n";exit(2);}}
static int cls[37],rep[12],pw[111];
static int mod(int a){return (a%3+3)%3;}
// A ternary word of length at most 16 is two disjoint sets of coordinates.
static inline F neg(F a){return (a>>16)|(a<<16);}
static inline F plus3(F a,F b){F d=a^b;return (d&~neg(d))|neg(a&b);}
static inline F trit(int i,int d){return d?1u<<(i+16*(d-1)):0;}
static inline int get(F a,int i){return int(a>>i&1)+2*int(a>>(i+16)&1);}
static inline int wt(F a){return __builtin_popcount(a);}

// Row reduction with 12 unknowns and at most 7 equations. Store
// the operation on right sides as well as a complete kernel list.
struct Reducer {
 int rank=0;
 F row[8]{},move[8]{};
 int piv[8]{};
 vector<F> kernel;
 void init(F *mat,int l){
    for(int i=0;i<l;i++){row[i]=mat[i];move[i]=1u<<i;}
    kernel.push_back(0);F skip=0;
    for(int j=0;j<12;j++){
        int r=rank;
        while(r<l&&!get(row[r],j))r++;
        if(r==l)continue;
        swap(row[rank],row[r]);swap(move[rank],move[r]);
        r=rank++;
        if(get(row[r],j)==2){row[r]=neg(row[r]);move[r]=neg(move[r]);}
        for(int i=0;i<l;i++)if(i!=r){
           int c=get(row[i],j);if(!c)continue;
           row[i]=plus3(row[i],c==2?row[r]:neg(row[r]));
           move[i]=plus3(move[i],c==2?move[r]:neg(move[r]));
        }
        skip|=1u<<j;piv[r]=j;
    }
    for(int i=0;i<12;i++)if(!(skip>>i&1)){
        F a=1u<<i;
        for(int j=0;j<rank;j++)a|=trit(piv[j],get(neg(row[j]),i));
        int n=int(kernel.size());kernel.resize(n*3);
        for(int j=0;j<n;j++){
           kernel[n+j]=plus3(kernel[j],a);
           kernel[2*n+j]=plus3(kernel[j],neg(a));
        }
    }
 }
 bool solve(F b,int l,F& ans)const{
    ans=0;F nb=neg(b);
    for(int i=0;i<l;i++){
       int u=mod(wt(move[i]&b)-wt(move[i]&nb));
       if(i<rank)ans|=trit(piv[i],u);
       else if(u)return false;
    }
    return true;
 }
};
// Six noncentral opposite pairs of orbits in r r*.
static F sq(F r){
 U lo=0,hi=0;
 for(int j=1;j<37;j++){
   int d=get(r,cls[j]);
   lo|=U(d==1)<<j;hi|=U(d==2)<<j;
 }
 F q=0;
 for(int i=0;i<6;i++){
    int b=rep[i];
    U s=(lo>>b)|(lo<<(37-b)),t=(hi>>b)|(hi<<(37-b));
    int v=__builtin_popcountll((lo&s)|(hi&t))-__builtin_popcountll((lo&t)|(hi&s));
    q|=trit(i,mod(v));
 }
 return q;
}
static void matrices(const Margin& m,Reducer& R,Reducer& Z,int& target){
 int v[37],t=0;
 for(int i=0;i<37;i++)v[i]=mod(m[cls[i]]);
 need(v[0]==1);
 for(int i=0;i<12;i++)t+=mod(m[i]);
 F a[6]{},b[7]{};
 for(int i=0;i<6;i++){
    int x[12]={},y[12]={};
    for(int k=1;k<37;k++){
        x[cls[k]]+=v[(k+rep[i])%37];
        y[cls[k]]+=v[(k+37-rep[i])%37];
    }
    for(int j=0;j<12;j++){
        a[i]|=trit(j,mod(x[j]-y[j]));
        b[i]|=trit(j,mod(x[j]+y[j]));
    }
 }
 b[6]=4095;target=mod(1-t);
 R.init(a,6);Z.init(b,7);
}
static inline F residue(const Margin& m){
 F w=0;for(int i=0;i<12;i++)w|=trit(i,mod(m[i]));
 return w;
}
struct Block { F r;F z; };
// The mod-3 equations give a linear system for r and, for each
// admissible r, an affine system for z. Negating r swaps t=1 and t=2.
struct Masks {
 F M;
 vector<Block> list;
 vector<F> kernel;
 explicit Masks(const Margin& m):M(residue(m)){
    Reducer R,Z;int goal;
    matrices(m,R,Z,goal);kernel=Z.kernel;
    for(F r:R.kernel)if(r<=neg(r)){
       F z=0;
       if(Z.solve(sq(r)|trit(6,goal),7,z))list.push_back({r,z});
    }
 }
};
static constexpr T S[4]={{-5,3,3},{13,-15,3},{-5,-3,9},{-5,-9,15}};
// A Word now uses two binary digits per site, including 11 (= +3).
// All mask computations before conversion use ordinary ternary digits.
struct Word {F a,b,c;};
struct Eval {F x,y;};
// If a position has two bits l,h then its sign sum is 2(l+2h)-3.
// The geometric sum at a nonprincipal character is zero.
static Eval sums[3][8192];
static inline Eval operator+(Eval s,Eval t){return {s.x+t.x,s.y+t.y};}
// Each sum has three terms less than P, so a factor is below 9P
// and its product with the opposite factor fits in an unsigned 64-bit word.
static inline F key(Word w){
    Eval lo=sums[0][w.a&8191]+sums[1][w.b&8191]+sums[2][w.c&8191];
    Eval hi=sums[0][w.a>>16]+sums[1][w.b>>16]+sums[2][w.c>>16];
    return F(U(lo.x+2*hi.x)*(lo.y+2*hi.y)%P);
}
static Row restore(Word w){
    F rows[]={w.a,w.b,w.c};
    Row v;
    for(int j=0;j<111;j++)v[j]=2*get(rows[j%3],cls[j%37])-3;
    return v;
}
struct Entry{F k;int next;Word w;int tag;};
static constexpr F BITS=(1u<<16);
struct Lookup{
 vector<Entry> lines;
 vector<int> first;
 vector<F> used;
 Lookup():first(BITS,-1){}
 void clear(){for(F k:used)first[k]=-1;used.clear();lines.clear();}
 void add(F k,Word w,int tag){
    F b=k&(BITS-1);
    if(first[b]<0)used.push_back(b);
    lines.push_back({k,first[b],w,tag});
    first[b]=int(lines.size())-1;
 }
};
static Lookup table;
static U hits,found,volume[2];
struct End{int h;F u,v;};
struct Ends{int cnt=0;End x[4];};
static Ends endset[3][2][7];
static void init(){
 cls[0]=12;
 for(int i=0,j=1;i<36;i++,j=2*j%37){
    if(i<12)rep[i]=j;
    cls[j]=i%12;
 }
 U x=1;
 for(int i=0;i<111;i++){pw[i]=int(x);x=x*H%P;}
 need(x==1&&pw[3]!=1&&pw[37]!=1);
 for(int i=0;i<111;i++){
    Eval& w=sums[i%3][1u<<cls[i%37]];
    w.x=(w.x+2*pw[i])%P;
    w.y=(w.y+2*pw[(111-i)%111])%P;
 }
 for(int i=0;i<3;i++)for(int a=1;a<8192;a++)if(a&(a-1)){
    Eval b=sums[i][a&-a]+sums[i][a&(a-1)];
    sums[i][a]={b.x%P,b.y%P};
 }
 for(int i=0;i<3;i++)for(int t:{-3,3}){
       int u=6*(i-1)-t;
       if(abs(u)!=3)continue;
       for(int h=0;h<4;h++)for(int s=0;s<=(h==0?0:1);s++){
          int b=(S[h][s+1]-t)/3;
          need(b%2==0&&abs(b)<=6);
          auto& g=endset[i][h==1][3+b/2];
          constexpr F high=(1u<<12)|(1u<<28);
          need(g.cnt<4);
          g.x[g.cnt++]={h,t==3?high:0,u==3?high:0};
       }
 }
}
static int corr(const Row& w,int h){
 int s=0;for(int i=0;i<111;i++)s+=w[i]*w[(i+h)%111];
 return s;
}
static int modular(const Row& w){
 int64_t x=0,y=0;
 for(int i=0;i<111;i++){x+=int64_t(w[i])*pw[i];y+=int64_t(w[i])*pw[(111-i)%111];}
 return int(((x%P+P)%P)*((y%P+P)%P)%P);
}
static int serial;
static void check(const Row& a,const Row& b,int id){
 ++hits;need((modular(a)+modular(b))%P==668);
 for(int i=0;i<111;i++)if(corr(a,i)+corr(b,i)!=(i?-6:662))return;
 ++found;
 cout<<"pair "<<id;
 for(auto& r:{a,b}){
    cout<<" ";for(int j:r)cout<<(j+3)/2;
 }
 cout<<"\n";
}
static inline F hashkey(F k,int h,int n){
 return k^(0x9e3779b9u*F(h*18+n));
}

// For each possible r_j (zero or not), for the three translated
// origins of z_j, store a byte per homogeneous solution. 18 marks a
// forbidden sum. With 12 columns the sums fit into individual bytes.
struct Plan {
 Margin margin;
 Masks x;
 int origin;
 int nres;
 F pos=0,possible=0;
 vector<U> bytes;
 int width;
 vector<U> choices;
 int count;
 Plan(const Margin& m):margin(m),x(m){
    int mass=m[12]*m[12];origin=(m[12]+5)/6;
    need(origin>=0&&origin<3&&m[12]==6*origin-5);
    for(int i=0;i<12;i++){
       mass+=3*m[i]*m[i];
       if(m[i]>0)pos|=1u<<i;
       if(abs(m[i])<=3)possible|=1u<<i;
    }
    need((mass-37)%24==0);nres=mod((mass-37)/24+1);
    count=int(x.kernel.size());
    width=(count+7)/8;
    bytes.assign(width*x.list.size(),0);
    choices.assign(width*72,0);
    make();
 }
 void make(){
    for(int i=0;i<12;i++){
       auto u=mod(margin[i]);
       int a=abs(margin[i]),d=mod(margin[i]>0?1:-1);
       for(int b=0;b<2;b++)for(int v=0;v<3;v++){
          U* t=&choices[((i*2+b)*3+v)*width];
          int table[3];
          for(int k=0;k<3;k++){
             int z=mod(k+v);
             int n=(mod(u+z)==0)+(mod(z-b)==0)+(mod(z+b)==0);
             bool bad=(a==9&&n!=3)||(a==7&&n!=2)||(a==5&&n==0)||(a==3&&!n&&z!=d);
             table[k]=bad?18:n;
          }
          for(int k=0;k<count;k++)t[k>>3]|=U(table[get(x.kernel[k],i)])<<(8*(k%8));
       }
    }
    for(int j=0;j<int(x.list.size());j++){
        auto v=x.list[j];
        const U* row[12];
        for(int i=0;i<12;i++){
           int code=3*(2*i+int(get(v.r,i)!=0))+get(v.z,i);
           row[i]=&choices[code*width];
        }
        U* dst=&bytes[j*width];
        for(int l=0;l<width;l++)
           dst[l]=(row[0][l]+row[1][l])+(row[2][l]+row[3][l])+
                  (row[4][l]+row[5][l])+(row[6][l]+row[7][l])+
                  (row[8][l]+row[9][l])+(row[10][l]+row[11][l]);
        if(count%8)dst[width-1]|=(~U(0))<<(8*(count%8));
    }
 }
};

struct Run {
 F active[18]{};
 const Plan& q;
 Run(const Plan& q0):q(q0){}
 template<bool second>
 inline void finish(const Word& v,int t,int n) {
    volume[second]++;
    F y=key(v);
    if constexpr(second) {
        F l=hashkey(y,t^1,17-n);
        for(int i=table.first[l&(BITS-1)];i!=-1;i=table.lines[i].next){
          const auto& e=table.lines[i];
          if(e.k!=l||e.tag!=(t^1)*18+17-n)continue;
          check(restore(e.w),restore(v),serial);
        }
    }else{
       active[17-n]|=1u<<(t^1);
       table.add(hashkey((P+668-y)%P,t,n),v,18*t+n);
    }
 }
 static inline F dup(F a){return a|(a<<16);}
 static inline int mass(F word){return wt(word>>16)*4+wt(word&4095)*2-36;}
 template<bool second>
 inline void emit(int n,F a,F b,F c,F ok,bool mirror){
    F pos=q.pos;
    F sa=(~(a|(a>>16)))&4095,sb=(~(b|(b>>16)))&4095,sc=(~(c|(c>>16)))&4095;
    F movable=((sa&sb)|(sc&(sa|sb)))&q.possible;
    a=neg(a)|dup(sa&pos);
    b=neg(b)|dup(sb&pos);
    c=neg(c)|dup(sc&pos);
    // Zero residues mean +/-3. Start with the sign of the column
    // sum. In each movable column exactly one of these signs flips.
    // x assigns flips in t=0. f and rest^f assign those in t=1,2.
    int z0=mass(a),z1=mass(b);
    F sel=sa&movable;
    for(F x=sel;;x=(x-1)&sel){
        int d=z0-6*(wt(x&pos)-wt(x&~pos));
        if(d==-2||d==4){
           F rest=movable^x;
           F must=rest&~sc,both=rest&sc&sb;
           for(F y=both;;y=(y-1)&both){
             F f=y|must;
             int u=z1-6*(wt(f&pos)-wt(f&~pos));
             if(abs(u)<=6){
                auto& g=endset[q.origin][d==4][3+u/2];
                for(int i=0;i<g.cnt;i++){
                    auto t=g.x[i];
                    if(!(ok>>t.h&1))continue;
                    Word w{a^dup(x)^(1u<<28),b^dup(f)^t.u,c^dup(rest^f)^t.v};
                    finish<second>(w,t.h,n);
                    if constexpr(!second)if(mirror)finish<false>({w.a,w.c,w.b},t.h,n);
                }
             }
             if(!y)break;
           }
        }
        if(!x)break;
    }
 }
 template<bool second>
 void process(Run* first){
    F ok[18];
    bool any=false;
    for(int i=0;i<18;i++){
      ok[i]=(second&&i>=9?first->active[i]:(!second&&i<=8?15:0));
      any|=ok[i]!=0;
    }
    if(!any)return;
    // Sum of the 12 byte contributions is at most 216. A single
    // forbidden value (18) precludes the entire compatible range 0..17.
    const U unit=0x0101010101010101ULL,high=unit*128;
    for(int i=0;i<int(q.x.list.size());i++){
        F r=q.x.list[i].r,z0=q.x.list[i].z;
        for(int j=0;j<q.width;j++){
           U v=q.bytes[i*q.width+j];
           // Clear each top bit before adding a byte-wise threshold.
           // Thus no carry can enter the next byte. A set top bit in v
           // itself always rejects the lane, including padded bytes.
           U low=v&~high;
           U a=(low+unit*119);
           U mask=second?((a&high)&~(v|(low+unit*110))):(high&~(v|a));
           while(mask){
              int shift=__builtin_ctzll(mask)-7;
              mask&=mask-1;
              int n=int((v>>shift)&255);
              if(!ok[n])continue;
              F z=plus3(z0,q.x.kernel[8*j+(shift>>3)]);
              emit<second>(n,plus3(z,q.x.M),plus3(z,neg(r)),plus3(z,r),ok[n],!second&&r);
           }
        }
    }
 }
};
static void pairtest(const Margin& a,const Margin& b) {
 Plan pa(a),pb(b);
 Run x(pa),y(pb);
 need((pa.nres+pb.nres)%3==2);
 table.clear();x.process<false>(nullptr);
 y.process<true>(&x);
 table.clear();y.process<false>(nullptr);
 x.process<true>(&y);
}
int main(int argc,char** argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 init();
 int start=argc>=2?atoi(argv[1]):0,stop=argc>=3?atoi(argv[2]):10000000;
 Margin a,b;
 for(serial=0;serial<stop&&cin>>a[12];serial++){
    for(int i=0;i<12;i++)need(bool(cin>>a[i]));
    char c;need(bool(cin>>c)&&c=='|'&&bool(cin>>b[12]));
    for(int i=0;i<12;i++)need(bool(cin>>b[i]));
    if(serial<start)continue;
    pairtest(a,b);
 }
 cout<<"done "<<serial<<" "<<volume[0]<<" "<<volume[1]<<" "<<hits<<" "<<found<<"\n";
}
