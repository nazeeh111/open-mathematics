// Search skew A and all order-three projected partners with given margins.
// The control mode accepts a supplied A, allowing non-skew positive tests.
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
static void need(bool b){if(!b){cerr<<"partner: failed check\n";exit(2);}}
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

static int lag(int t,int j){return (37*t+297*j)%111;}
static int corr(const Row& v,int k){
 int c=0;for(int i=0;i<111;i++)c+=v[i]*v[(i+k)%111];return c;
}
static int eval(const Row& v){
 int64_t x=0,y=0;
 for(int i=0;i<111;i++){x+=int64_t(v[i])*pw[i];y+=int64_t(v[i])*pw[(111-i)%111];}
 return int(((x%P+P)%P)*((y%P+P)%P)%P);
}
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
struct Option{T letter;U x,y;};
static vector<Option> types[12][10][3][3];
static void initMixed(){
  cls[0]=12;
  for(int i=0,j=1;i<36;i++,j=2*j%37){if(i<12)rep[i]=j;cls[j]=i%12;}
  U v=1;
  for(int i=0;i<111;i++){pw[i]=int(v);v=v*H%P;}
  need(v==1&&pw[3]!=1&&pw[37]!=1);
 for(int i=0;i<111;i++){
    Eval& w=sums[i%3][1u<<cls[i%37]];
    w.x=(w.x+2*pw[i])%P;
    w.y=(w.y+2*pw[(111-i)%111])%P;
 }
 for(int i=0;i<3;i++)for(int a=1;a<8192;a++)if(a&(a-1)){
    Eval b=sums[i][a&-a]+sums[i][a&(a-1)];
    sums[i][a]={b.x%P,b.y%P};
 }
  for(int j=0;j<12;j++)for(int a=-3;a<=3;a+=2)
  for(int b=-3;b<=3;b+=2)for(int c=-3;c<=3;c+=2){
     T l={a,b,c};int64_t x=0,y=0;
     for(int i=0;i<111;i++)if(cls[i%37]==j){
         x+=int64_t(l[i%3])*pw[i];y+=int64_t(l[i%3])*pw[(111-i)%111];
     }
     int h=a+b+c;
     types[j][(h+9)/2][mod(b-c)][mod(a-h)].push_back({l,U((x%P+P)%P),U((y%P+P)%P)});
  }
}

static int cosine[333];
using C=T;
struct Term{C w;int n;int amp[12];};
static vector<Term> opts[6][10];
static int basic[12];
static void initAngle(){
 int n;need(bool(cin>>n)&&n==25846028);for(int& x:cosine)need(bool(cin>>x));
 cls[0]=12;
 for(int i=0,j=1;i<36;i++,j=j*2%37){cls[j]=i%12;if(i<12)rep[i]=j;}
 for(int j=0;j<6;j++){
    for(int a=-3;a<=3;a+=2)for(int b=-3;b<=3;b+=2)for(int c=-3;c<=3;c+=2){
        Term e{};e.w={a,b,c};e.n=(abs(a)==3)+(abs(b)==3)+(abs(c)==3);
        for(int h=0;h<12;h++){
            for(int l=0;l<3;l++){
                for(int t=1;t<37;t++)if(cls[t]==j){
                    int phase=(111*l+9*rep[h]*t)%333;
                    e.amp[h]+=e.w[l]*(cosine[(111+phase)%333]-cosine[(444-phase)%333]);
                }
            }
        }
        opts[j][(a+b+c+9)/2].push_back(e);
    }
 }
 for(int h=0;h<12;h++)basic[h]=cosine[111]-cosine[222]+cosine[0];
}

struct Plans{
    Margin m;
    Reducer V,Z;
    int zsum=0,w=0,nz=0;
    vector<U> tab;
    int c0;F pos=0,can=0,margin=0;
    void full(const Margin& a){
       m=a;
       need(a[12]==1||a[12]==-5);
       c0=m[12]+2;
       for(int i=0;i<12;i++){
           if(m[i]>0)pos|=1u<<i;
           if(abs(m[i])<=3)can|=1u<<i;
           margin|=trit(i,mod(m[i]));
       }
       matrices(m,V,Z,zsum);
       nz=int(Z.kernel.size());w=(nz+7)/8;tab.resize(w*72,0);
       for(int i=0;i<12;i++)for(int b=0;b<2;b++)for(int d=0;d<3;d++){
          U* out=&tab[(6*i+3*b+d)*w];
          for(int j=0;j<nz;j++){
              int z=mod(d+get(Z.kernel[j],i)),coef=-1;
              for(int r:{b,mod(-b)}){
                 auto& vals=types[i][(m[i]+9)/2][r][z];int c=19;
                 for(auto& v:vals){
                    int h=0;for(int t:v.letter)h+=abs(t)==3;
                    need(h==c||c==19);c=h;
                 }
                 need(coef<0||coef==c);coef=c;
              }
              out[j/8]|=U(coef)<<(8*(j%8));
          }
       }
    }
};
struct Other{
    const Plans& p;
    int power,n,goal,serial;
    Row A;
    U cnt[6]{};
    explicit Other(const Plans& ref):p(ref){}
    void finish(Word w){
       ++cnt[3];if(key(w)!=F(goal))return;
       ++cnt[4];
       Row q=restore(w);
       need(eval(q)==goal);
       for(int i=0;i<111;i++)if(corr(A,i)+corr(q,i)!=(i?-6:662))return;
       ++cnt[5];
       cout<<"pair "<<serial<<" "<<power<<" ";
       for(auto& v:{A,q}){for(int h:v)cout<<(h+3)/2;cout<<" ";}
       cout<<"\n";
    }
 static inline F dup(F a){return a|(a<<16);}
 static inline int mass(F word){return wt(word>>16)*4+wt(word&4095)*2-36;}
    void parts(F r,F z){
       ++cnt[2];
       F a=plus3(z,p.margin),b=plus3(z,neg(r)),c=plus3(z,r);
       F pos=p.pos;
    F sa=(~(a|(a>>16)))&4095,sb=(~(b|(b>>16)))&4095,sc=(~(c|(c>>16)))&4095;
    F movable=((sa&sb)|(sc&(sa|sb)))&p.can;
    a=neg(a)|dup(sa&pos);
    b=neg(b)|dup(sb&pos);
    c=neg(c)|dup(sc&pos);
    // Zero residues mean +/-3. Start with the sign of the column
    // sum. In each movable column exactly one of these signs flips.
    // x assigns flips in t=0. f and rest^f assign those in t=1,2.
    int z0=mass(a),z1=mass(b);

       int want=((power==0?15:-9)-p.c0)/3;
       F sel=sa&movable;
       for(F x=sel;;x=(x-1)&sel){
           int v=z0-6*(wt(x&pos)-wt(x&~pos));
           if(v==want){
              F rest=movable^x;
              F must=rest&~sc,both=rest&sc&sb;
              for(F y=both;;y=(y-1)&both){
                 F f=y|must;
                 int u=z1-6*(wt(f&pos)-wt(f&~pos));
                 if(u==0||u==(power==0?-4:4)){
                    finish({a^dup(x)^(p.c0==3?dup(4096):0),b^dup(f)^4096,c^dup(rest^f)^4096});
                 }
                 if(!y)break;
              }
           }
           if(!x)break;
       }
    }
    void enumerate(){
        F targetV=0,targetZ=0;
        for(int j=0;j<6;j++){
           int a=-6-corr(A,lag(1,rep[j])),b=-6-corr(A,lag(1,37-rep[j]));
           targetV|=trit(j,mod(2*(a-b)));
           targetZ|=trit(j,mod(2*(a+b)+p.m[j]+p.m[j+6]));
        }
        int extra=mod(p.zsum-1+((power==0?15:-9)-p.c0)/3);
        F v0;
        if(!p.V.solve(targetV,6,v0))return;
        const U unit=0x0101010101010101ULL,high=unit*128;
        for(F f:p.V.kernel){
           F r=plus3(f,v0);
           F rhs=plus3(sq(r),targetZ)|trit(6,extra);
           F z=0;if(!p.Z.solve(rhs,7,z))continue;
           ++cnt[1];
           const U* row[12];
           for(int i=0;i<12;i++)row[i]=&p.tab[(6*i+3*(get(r,i)!=0)+get(z,i))*p.w];
           for(int j=0;j<p.w;j++){
              U y=row[0][j]+row[1][j]+row[2][j]+row[3][j]+row[4][j]+row[5][j]+
                  row[6][j]+row[7][j]+row[8][j]+row[9][j]+row[10][j]+row[11][j];
              y^=U(n)*unit;
              U match=~(y|((y&~high)+unit*127))&high;
              while(match){
                int k=8*j+(__builtin_ctzll(match)/8);
                if(k<p.nz)parts(r,plus3(z,p.Z.kernel[k]));
                match&=match-1;
              }
           }
        }
    }
    void run(int job,int t,int k,const T w[6]){
       power=t;serial=job;n=18-2*k;
       ++cnt[0];
       for(int i=0;i<111;i++){
           int j=cls[i%37],z=i%3;
           A[i]=j==12?(z==1?-1:1):j<6?w[j][z]:-w[j-6][(3-z)%3];
       }
       goal=(668+P-eval(A))%P;
       enumerate();
    }
};
struct Input{
 int ord;
 Plans p;
 Other next{p};
 Margin x,y;
 int gap[7][2]{};
 C w[6];
 U tried[2][10]{},pass[2][10]{};
 bool read(int i){
    ord=i;if(!(cin>>x[0]))return false;
    for(int j=1;j<13;j++)need(bool(cin>>x[j]));
    for(int& v:y)need(bool(cin>>v));
    need(x[12]==1&&(y[12]==1||y[12]==-5));p.full(y);
    for(int h=5;h>=0;h--){
       need(x[h]==-x[h+6]);
       int a=10,b=-10;
       for(auto& t:opts[h][(x[h]+9)/2]){
          a=min(a,t.w[1]-t.w[2]);b=max(b,t.w[1]-t.w[2]);
       }
       gap[h][0]=gap[h+1][0]+a;gap[h][1]=gap[h+1][1]+b;
    }
    return true;
 }
 void visit(int j,int s,int n,const int* old){
    if(n>9||s+gap[j][0]>4||s+gap[j][1]<2)return;
    if(j==6){
       need(s==2||s==4);int t=s/2-1;
       ++tried[t][n];
       for(int i=0;i<12;i++)if(abs(2*old[i]+1000000)>44733500)return;
       ++pass[t][n];next.run(ord,t,n,w);return;
    }
    for(auto& l:opts[j][(x[j]+9)/2]){
       w[j]=l.w;
       int z[12];for(int k=0;k<12;k++)z[k]=old[k]+l.amp[k];
       visit(j+1,s+l.w[1]-l.w[2],n+l.n,z);
    }
 }
 void run(){
    visit(0,0,0,basic);
    for(int i=0;i<2;i++)for(int k=0;k<=9;k++)if(tried[i][k])
        cout<<"A "<<ord<<" "<<i<<" "<<k<<" "<<tried[i][k]<<" "<<pass[i][k]<<"\n";
    cout<<"row "<<ord<<" "<<p.V.rank<<" "<<p.Z.rank;for(U x:next.cnt)cout<<" "<<x;cout<<endl;
 }
};

int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 initMixed();
 if(argc==2&&string(argv[1])=="control"){
    int j=0,t,n;
    while(cin>>t>>n){
       Margin y; for(int& v:y)need(bool(cin>>v));
       Plans p;p.full(y);Other test(p);
       test.serial=j++;test.power=t;test.n=n;
       for(int& v:test.A)need(bool(cin>>v));
       test.goal=(668+P-eval(test.A))%P;
       test.enumerate();
       cout<<"test "<<test.serial;for(U e:test.cnt)cout<<" "<<e;cout<<endl;
    }
    return 0;
 }
 initAngle();
 need(argc==2);int start=atoi(argv[1]);
 for(int i=start;;i++){
    Input v;
    if(!v.read(i))break;
    v.run();
 }
}
