// B is an unrestricted sign row, given B[111], B[9] and the symmetry
// required of its autocorrelation by an order-six action on the partner.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
using I=int64_t;
using V=vector<int>;
using Mat=vector<V>;
static void check0(bool v){if(!v){cerr<<"phase consistency failure\n";exit(2);}}
static int tr(int x){int y=x%3;return y<0?y+3:y;}
static int bits(U n){return __builtin_popcountll(n);}
static int three[20];
static int p[37],q[37];
static V col0,col1;
static int n,m;
static int X[3]={-11,-7,13};
static int P(int t,int j){return t==0?p[j]:q[j];}
static int alpha(const V& a,const V& d,int t,int j){
 return t==0?a[37+j]:a[j]+t*d[j];
}
// First derivative at each lag in the three-point fibers, and the
// second-order antisymmetric part. Compare the column shifts s and -s.
static int weight(const V& a,const V& d,int h,int s,int term){
 int z=0;
 for(int t=-1;t<=1;t++){
   int carry=h+t>1;
   int y=t+h-3*carry;
   for(int j=0;j<37;j++){
     int k=(j+s)%37;
     int u=P(t,j),v=P(y,k);
     int b=alpha(a,d,y,k)-alpha(a,d,t,j)-carry;
     if(term==0)z+=u*v;
     else if(term==1)z+=u*v*b;
     else z-=u*v*b*b;
   }
 }
 return tr(z);
}
static V eqA(const V& a){
 V d(37),out;
 for(int i=1;i<=18;i++){
   out.push_back(weight(a,d,0,i,1));
   out.push_back(tr(weight(a,d,1,i,1)-weight(a,d,1,37-i,1)));
 }
 int x=0,y=0;
 for(int j:col0)x+=p[j]*a[37+j];
 for(int j:col1)y+=q[j]*a[j];
 out.push_back(tr(x));out.push_back(tr(y));
 return out;
}
static V eqD(const V& d){
 V a(74),out;
 for(int i=1;i<=18;i++)
   out.push_back(tr(weight(a,d,1,10*i%37,1)-weight(a,d,1,i,1)));
 int y=0;
 for(int j:col1)y+=q[j]*d[j];
 out.push_back(tr(y));out.push_back(d[col1[0]]);
 return out;
}
static V targetD(){
 V a(74),d(37),out;
 for(int i=1;i<=18;i++)out.push_back(weight(a,d,1,i,0));
 out.push_back(0);out.push_back(0);return out;
}
static V quadratic(const V& a,const V& d){
 V z;
 for(int i=1;i<=18;i++)z.push_back(tr(weight(a,d,1,i,2)-weight(a,d,1,37-i,2)));
 int e=0;for(int j:col1)e+=q[j]*a[j]*d[j];
 z.push_back(tr(e));return z;
}
static int reduce(Mat& rows,V& pivots){
 int n=int(rows[0].size())-1,h=0;
 for(int j=0;j<n;j++){
    int r=h;while(r<int(rows.size())&&!rows[r][j])r++;
    if(r==int(rows.size()))continue;
    swap(rows[h],rows[r]);
    if(rows[h][j]==2)for(int& z:rows[h])z=tr(2*z);
    for(int k=0;k<int(rows.size());k++)if(k!=h&&rows[k][j]){
       int d=rows[k][j];
       for(int l=0;l<=n;l++)rows[k][l]=tr(rows[k][l]-d*rows[h][l]);
    }
    pivots.push_back(j);h++;
 }
 for(int j=h;j<int(rows.size());j++)check0(!rows[j][n]);
 rows.resize(h);
 return h;
}
static Mat equations(int dimension,int width,const V& columns,V target,V (*f)(const V&)){
 Mat z(dimension,V(columns.size()+1));
 auto zeros=f(V(width));
 for(unsigned i=0;i<columns.size();++i){
    V x(width);x[columns[i]]=1;
    auto v=f(x);
    for(int j=0;j<dimension;j++)z[j][i]=tr(v[j]-zeros[j]);
 }
 for(int j=0;j<dimension;j++)z[j].back()=tr(target[j]-zeros[j]);
 return z;
}
static Mat cond,amap,dmap;
static V freedom;
static void solve_initial(){
 V var=col1;for(int i:col0)var.push_back(37+i);
 V goal(38);goal[36]=tr(X[1]-X[2]);
 auto t=equations(38,74,var,goal,eqA);
 V pv;
 reduce(t,pv);
 for(int i=0;i<m;i++)if(find(pv.begin(),pv.end(),i)==pv.end())freedom.push_back(i);
 for(auto r:t){
    if(all_of(r.begin(),r.begin()+m,[](int v){return v==0;}))
        cond.emplace_back(r.begin()+m,r.end());
 }
 for(int j=-1;j<n+int(freedom.size());j++){
   V x(74);
   if(j>=0)x[j<n?37+col0[j]:col1[freedom[j-n]]]=1;
   for(int h=0;h<int(pv.size())&&pv[h]<m;h++){
      int idx=j<0?-1:j<n?m+j:freedom[j-n];
      x[col1[pv[h]]]=j<0?t[h].back():tr(-t[h][idx]);
   }
   amap.push_back(x);
 }
 auto b=equations(20,37,col1,targetD(),eqD);
 V piv;reduce(b,piv);
 for(int i=-1;i<m;i++){
    if(i>=0&&find(piv.begin(),piv.end(),i)!=piv.end())continue;
    V z(37);
    if(i>=0)z[col1[i]]=1;
    for(int j=0;j<int(piv.size());j++)
       z[col1[piv[j]]]=i<0?b[j].back():tr(-b[j][i]);
    dmap.push_back(z);
 }
 check0(eqD(dmap[0])==targetD());
}
// A vector over F3 is stored as two bit planes.
constexpr U LO=0xffffffffULL;
static inline U neg(U a){return (a<<32)|(a>>32);}
static inline U sum(U a,U b){
 U same=a&b, diff=a^b;
 U pure=diff&~neg(diff);
 return pure|neg(same);
}
static inline U scale(U a,int s){return !s?0:s==1?a:neg(a);}
static inline int get(U a,int i){return ((a>>i)&1)+2*((a>>(32+i))&1);}
static inline U bit(int i){return U(1)<<i;}
static U packed(V v){
 check0(v.size()<=32);
 U a=0;for(int i=0;i<int(v.size());i++)a|=scale(bit(i),v[i]);return a;
}
struct Long {U a=0,b=0;};
static inline Long add(Long a,Long b){return {sum(a.a,b.a),sum(a.b,b.b)};}
static inline Long times(Long a,int s){return {scale(a.a,s),scale(a.b,s)};}
static Long pack37(const V& v){
 return {packed(V(v.begin(),v.begin()+32)),packed(V(v.begin()+32,v.begin()+37))};
}
static int at(Long a,int j){return j<32?get(a.a,j):get(a.b,j-32);}
static U mask(Long a,int v){
 if(!v)return (~(mask(a,1)|mask(a,2)))&((1ULL<<37)-1);
 if(v==2)a=times(a,2);
 return (a.a&LO)|(a.b<<32);
}
static int dim;
struct Linear {
 U v[23]{};
 Long mu;
};
static vector<Linear> coefficient;
static Linear plus0(Linear a,const Linear& b,int h){
 for(int i=0;i<dim+2;i++)a.v[i]=sum(a.v[i],scale(b.v[i],h));
 a.mu=add(a.mu,times(b.mu,h));return a;
}
static void coeff(){
 dim=int(dmap.size())-1;
 check0(dim<=21);
 for(auto& a:amap){
    Linear z;
    z.mu=pack37(a);
    U base=packed(quadratic(a,V(37)));
    U e=packed(quadratic(a,dmap[0]));
    z.v[dim]=neg(e);
    z.v[dim+1]=sum(base,e);
    // F(a,0)=b and F(a,d0)=e give -F(a,-d0)=e-2b=e+b.
    for(int i=0;i<dim;i++)z.v[i]=sum(packed(quadratic(a,dmap[i+1])),neg(base));
    coefficient.push_back(z);
 }
}
static U posmask,negmask;
static int target[3];
static U rawhits,normhits,linearhits,tests,signedmargins,symhits;
static U ranks[23];
static string name;
static vector<Long> dcomb[5];
static void combinations(){
 for(int j=0;j<dim;j+=5){
   int k=min(5,dim-j);
   auto& a=dcomb[j/5];a.resize(three[k]);
   for(int i=1;i<three[k];i++){
      int t=i;Long z{};
      for(int b=0;b<k;b++,t/=3)z=add(z,times(pack37(dmap[j+b+1]),t%3));
      a[i]=z;
   }
 }
 for(int j:col1)(q[j]>0?posmask:negmask)|=bit(j);
 int f=0;for(int z:q)if(abs(z)==3)f+=z/3;
 int b=f+bits(posmask)-bits(negmask)-1;
 check0(b%2==0);
 for(int& z:target)z=b/2;
}
static Long dpoint[3];
static Long vectorD(U k,int g){
 Long d=dpoint[g];
 for(int j=0;j<dim;j+=5){
    int w=0;
    for(int i=min(dim,j+5)-1;i>=j;--i)w=3*w+get(k,i);
    d=add(d,dcomb[j/5][w]);
 }
 return d;
}
static inline bool row_ok(Long a){
 for(int k=1;k<3;k++){
    U z=mask(a,k);
    if(bits(z&posmask)-bits(z&negmask)!=target[k])return false;
 }
 return true;
}
static bool positive(const array<U,6>& w,int r){
 return (w[r/64]>>(r%64))&1;
}
static int count0(const array<U,6>& w,int s){
 int n=0;
 for(int i=0;i<333;i++)n+=positive(w,i)&&positive(w,(i+s)%333);
 return n;
}
static void full(const Linear& l,Long d,int g,int low,int high,int split){
 ++signedmargins;
 int list[37]={},c0[9]={},count=0;
 int code=low;
 for(int i=0;i<n;i++){
    if(i==split)code=high;
    list[col0[i]]=code%3;code/=3;
 }
 V a(74),b(37);
 for(int j=0;j<37;j++){
    a[j]=at(l.mu,j);a[j+37]=list[j];b[j]=at(d,j);
 }
 if((signedmargins&(signedmargins-1))==0){
    V need(38);need[36]=tr(X[1]-X[2]);check0(eqA(a)==need);
    auto t=targetD();for(int& u:t)u=tr(u*g);check0(eqD(b)==t);
    check0(quadratic(a,b)==V(19));
 }
 array<U,6> word{};
 for(int i=0;i<333;i++){
    int j=i%37,t=i%3==2?-1:i%3;
    int k=((i+9-t)/3)%3,r=P(t,j);
    int y=abs(r)==3?r/3:r*(tr(alpha(a,b,t,j))==k?-1:1);
    c0[i%9]+=y;
    if(y<0){word[i/64]|=bit(i%64);count++;}
 }
 check0(count==166);
 for(int i=0;i<9;i++)check0(c0[i]==(i%3?1:X[i/3]));
 int u=g==1?175:85;
 for(int s=1;s<=166;s++)if(count0(word,s)!=count0(word,u*s%333))return;
 ++symhits;
 cout<<"survivor "<<g<<" ";
 for(int i=0;i<333;i++)cout<<(positive(word,i)?'-':'+');
 cout<<endl;
}
static void test(const Linear& l,U sol,int g,int low,int high,int split){
 ++tests;
 Long d=vectorD(sol,g);
 if(!row_ok(add(l.mu,d))||!row_ok(add(l.mu,times(d,2))))return;
 full(l,d,g,low,high,split);
}
static void output(const Linear& l,U z,int g,const U* nulls,int f,int low,int high,int split){
 if(f==0){test(l,z,g,low,high,split);return;}
 U d=nulls[f-1];
 output(l,z,g,nulls,f-1,low,high,split);
 output(l,sum(z,d),g,nulls,f-1,low,high,split);
 output(l,sum(z,neg(d)),g,nulls,f-1,low,high,split);
}
static void eliminate(const Linear& l,int low,int high,int split){
 U basis[19]{},ans[19],nulls[21];
 int free=0;
 for(int i=0;i<dim+2;i++){
    U v=l.v[i],z=i<dim?bit(i):0;
    while(v){
        int k=__builtin_ctz(unsigned(v|(v>>32)));
        int s=get(v,k);
        if(!basis[k]){
           if(i<dim){
              basis[k]=scale(v,s);
              ans[k]=scale(z,s);
           }
           break;
        }
        v=sum(v,scale(basis[k],3-s));z=sum(z,scale(ans[k],3-s));
    }
    if(i<dim){if(!v)nulls[free++]=z;}
    else if(!v){
        ++linearhits;
        output(l,neg(z),i-dim+1,nulls,free,low,high,split);
    }
 }
 ++ranks[dim-free];
}
struct Partial {int code;U key;int next;};
static vector<int> heads;
static vector<Partial> table;
static int split;
static int wants[3];
static U checkcols[37],rhs;
static U hash0(U k){return ((k^(k>>29))*0x9e3779b97f4a7c15ULL)>>37;}
static Linear section[6][729];
static vector<Linear> extras;
static void prepare(){
 int j=0;
 for(auto& c:cond){
    for(int i=0;i<n;i++)checkcols[i]|=scale(bit(j),c[i]);
    rhs|=scale(bit(j),c.back());j++;
 }
 check0(j<=27);
 int u=0;
 for(int k=0;k<37;k++)u+=abs(p[k])==3?p[k]/3:p[k];
 for(int i=0;i<3;i++)wants[i]=(u-X[i])/2;
 for(int h=0;h<2;h++){
   int base=h?split:0;
   int end=h?n:split;
   for(int k=base;k<end;k+=6){
      int m=min(6,end-k);
      auto& rows=section[3*h+(k-base)/6];
      for(int q=0;q<three[m];q++){
         int w=q;
         for(int j=0;j<m;j++,w/=3)
             rows[q]=plus0(rows[q],coefficient[1+k+j],w%3);
      }
   }
 }
 for(int i=0;i<three[freedom.size()];i++){
    Linear a=coefficient[0];int w=i;
    for(int j=0;j<int(freedom.size());j++,w/=3)a=plus0(a,coefficient[n+1+j],w%3);
    extras.push_back(a);
 }
}
static inline bool canonical(int a,int){
 // The first r=0 orbit may be rotated by a common j-decimation.
 for(int i=0;i+2<split;i+=3){
   int x=a%3,y=a/3%3,z=a/9%3;
   if(x!=y||y!=z)return x<=y && x<z;
   a/=27;
 }
 return true;
}
static void join(int,int lo,int hi){
 ++rawhits;
 if(!canonical(lo,hi))return;
 ++normhits;
 const auto *a=&section[0][lo%729],*b=&section[1][lo/729%729],*c=&section[2][lo/531441];
 const auto *d=&section[3][hi%729],*e=&section[4][hi/729%729],*f=&section[5][hi/531441];
 Linear h;
 h.mu=add(add(add(a->mu,b->mu),add(c->mu,d->mu)),add(e->mu,f->mu));
 for(int j=0;j<dim+2;j++)h.v[j]=sum(sum(sum(a->v[j],b->v[j]),sum(c->v[j],d->v[j])),sum(e->v[j],f->v[j]));
 for(auto& k:extras)eliminate(plus0(h,k,1),lo,hi,split);
}
static int suffix[2][38][2];
static void build(int side,int i,int code,U w,int a,int b,int c){
 int stop=side?n:split;
 if(a<suffix[side][i][0]||a>suffix[side][i][1]||b<suffix[side][i][0]||b>suffix[side][i][1]||c<suffix[side][i][0]||c>suffix[side][i][1])return;
 if(i==stop){
    U eq=side?sum(rhs,neg(w)):w;
    int x=side?a:wants[0]-a;
    int y=side?b:wants[1]-b;
    // Store an exact key in one 64-bit word, 26 trits and two small sums.
    int ar=int(cond.size());
    U key=(eq&LO)|((eq>>32)<<ar);
    key=(key<<12)|((U(32+x)<<6)+U(32+y));
    unsigned loc=hash0(key)&(heads.size()-1);
    if(side){
       for(int j=heads[loc];j>=0;j=table[j].next)if(table[j].key==key)join(j,table[j].code,code);
    }else{
       table.push_back({code,key,heads[loc]});heads[loc]=int(table.size())-1;
    }
    return;
 }
 int v=p[col0[i]],t=three[i-(side?split:0)];
 build(side,i+1,code,w,a-v,b,c);
 build(side,i+1,code+t,sum(w,checkcols[i]),a,b-v,c);
 build(side,i+1,code+2*t,sum(w,neg(checkcols[i])),a,b,c-v);
}
static void run(){
 n=int(col0.size());m=int(col1.size());
 solve_initial();coeff();combinations();
 dpoint[1]=pack37(dmap[0]);dpoint[2]=times(dpoint[1],2);
 split=n/2;
 check0(split<=18&&n-split<=18&&split>=3&&cond.size()<=26);
 prepare();
 for(int i=0;i<=split;i++)for(int j=i;j<n;j++)suffix[0][i][p[col0[j]]>0]+=p[col0[j]];
 for(int i=split;i<=n;i++)for(int j=0;j<n;j++)if(j<split||j>=i)suffix[1][i][p[col0[j]]>0]+=p[col0[j]];
 int cap=1;while(cap<three[split])cap*=2;
 heads.assign(cap,-1);table.reserve(three[split]);
 cout<<"size "<<n<<" "<<m<<" "<<cond.size()<<" "<<freedom.size()<<" "<<dim<<endl;
 for(int s:{0,1})build(s,s?split:0,0,0,wants[0],wants[1],wants[2]);
 cout<<"result "<<table.size()<<" "<<rawhits<<" "<<normhits<<" "<<linearhits<<" "<<tests<<" "<<signedmargins<<" "<<symhits<<endl;
 cout<<"ranks";for(int i=0;i<=dim;i++)cout<<" "<<ranks[i];cout<<endl;
}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 int idx=atoi(argv[1]);three[0]=1;for(int i=1;i<=19;++i)three[i]=3*three[i-1];
 for(int i=0;i<=idx;i++){string a;check0(bool(cin>>a>>name));}
 check0(name.size()==39);
 for(int k=0;k<=12;k++){
    int j=k==12?0:(1<<k)%37;
    for(int r=0;r<(k==12?1:3);++r,j=j*10%37){
        p[j]=2*int(name[3*k]-'0')-3;
        q[j]=2*int(name[3*k+1]-'0')-3;
        check0(name[3*k+1]==name[3*k+2]);
        if(abs(p[j])==1)col0.push_back(j);
        if(abs(q[j])==1)col1.push_back(j);
    }
 }
 run();
}
