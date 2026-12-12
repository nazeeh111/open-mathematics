// H2 x H3 at 111. List H3 words with correlation even in j.
// M is the 37 projection, R=(3*x0-M)/2, S=(x1-x2)/2.
// A first word even in j forces R*S^* to be real on the second.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using T=array<int,3>;
using W=array<T,13>;
using U=uint64_t;
using K=array<int,7>;
using V=array<int,6>;
using S=array<int,13>;
#define demand(x) do{if(!(x)){cerr<<"invariant failure at line "<<__LINE__<<endl;abort();}}while(0)
static int mod(int x){int y=x%3;return y<0?y+3:y;}
static int dot(T a,T b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
static int R(T x){return (2*x[0]-x[1]-x[2])/2;}
static int Q(T x){return (x[1]-x[2])/2;}
static vector<T> letters[10];
static int pos[37],wedge[6][13][13];
static string m0,m1;static int task;
static T totals[18]={
 {-1,-1,3},
 {-11,-5,17},
 {-5,3,3},
 {-15,3,13},
 {-5,1,5},
 {-13,-1,15},
 {-5,-1,7},
 {-15,5,11},
 {-5,-3,9},
 {-9,-5,15},
 {-5,-5,11},
 {-13,5,9},
 {-7,-3,11},
 {-13,7,7},
 {-9,-1,11},
 {-11,1,11},
 {-9,-1,11},
 {-7,-5,13}
};
static W rightword;
static U trivial,pinned,phases,halve,filtered,checks,real,total;
static K sig(const W& z){
 K t{};
 for(int i=0;i<7;i++){
   int d=i==6?0:1<<i;
   for(int j=0;j<37;j++)t[i]+=dot(z[pos[j]],z[pos[(j+d)%37]]);
 }
 return t;
}
static string output(const W& v){
 string s;
 for(auto& c:v)for(int k:c)s+=char('0'+(k+3)/2);
 return s;
}
using Z=__int128_t;
static vector<int> primes;
static int orbit[37],rep[7],structure[6][6][6],cm[7],cosine[6];
struct Fact {
    vector<U> factors;
    int action;
};
static map<U,Fact> cache;
static void process(U p,int e,Fact& rec){
    rec.factors.insert(rec.factors.end(),e,p);
    if(p==37)return; // The action is in inertia at 37.
    int d=1,t=p%37;
    while(t!=1){t=t*int(p%37)%37;d++;}
    int f=d/gcd(d,6);
    demand(e%f==0);
    // For z real (i.e. in the real 37-field), w is inert if
    // p=-1 mod 3 and the real residue degree is odd.
    if(p%3==2&&d%4!=0){
        if((e/f)%2)rec.action=-1;
    }else if(rec.action==0&&d%3!=0)rec.action=1;
}
static const Fact& factor(U n){
    auto it=cache.find(n);
    if(it!=cache.end())return it->second;
    Fact& rec=cache[n];rec.action=0;
    for(U p:primes){
        if(p*p>n)break;
        if(n%p)continue;
        int e=0;
        do{n/=p;e++;}while(n%p==0);
        process(p,e,rec);
    }
    if(n>1)process(n,1,rec);
    return rec;
}
static U norm(const K& row){
    // Use -1=sum eta_i. At the end all six coefficients must agree.
    Z u[6];
    for(int i=0;i<6;i++)u[i]=row[i]-row[6];
    for(int k=1;k<6;k++){
        Z v[6]={};
        for(int i=0;i<6;i++)for(int j=0;j<6;j++){
            Z a=u[i]*(row[(j+k)%6]-row[6]);
            for(int h=0;h<6;h++)v[h]+=a*structure[i][j][h];
        }
        for(int i=0;i<6;i++)u[i]=v[i];
    }
    for(int i=1;i<6;i++)demand(u[i]==u[0]);
    if(u[0]>=0)return 0;
    demand(-u[0]<=Z(5000000)*5000000);
    return U(-u[0]);
}
static void finish(){
  ++checks;
  for(int i=0;i<6;i++){
    int r=0;
    for(int j=0;j<37;j++){
       T a=rightword[pos[j]],b=rightword[pos[(j+(1<<i))%37]];
       r+=R(a)*Q(b)-Q(a)*R(b);
    }
    if(r)return;
  }
  ++real;
  bool even=true;
  for(int i=0;i<6;i++)if(rightword[i]!=rightword[i+6])even=false;
  if(even){++trivial;return;}
  K h=sig(rightword),row{};
  for(int i=0;i<7;++i){
     demand((3*h[i]-cm[i])%8==0);
     row[i]=(i==6?167:0)-(3*h[i]-cm[i])/8;
  }
  for(int i=0;i<6;i++){
     int64_t r=int64_t(row[6])*1000000;
     for(int j=0;j<6;j++)r+=int64_t(cosine[(i+j)%6])*row[j];
     if(r< -50000||r>167050000)return;
  }
  U q=norm(row);if(!q)return;
  const auto& t=factor(q);
  if(t.action<0)return;
  if(!t.action){++pinned;return;}
  cout<<"test "<<m0<<" "<<output(rightword)<<" "<<q;
  for(int i:row)cout<<" "<<i;
  for(U p:t.factors)cout<<" "<<p;
  cout<<"\n";++total;
}
static int pack(V a){
 int k=0;
 for(int t:a)k=k*3+mod(t);
 return k;
}
static int pack3(V a,int t){return 3*pack(a)+mod(t);}
static V neg(V a){for(int& x:a)x=-x;return a;}
static V add(V a,V b){for(int i=0;i<6;i++)a[i]+=b[i];return a;}
static V mul(V a,int n){for(int& x:a)x*=n;return a;}
struct P{T x;V v;};
struct Entry{int i,j;V v;unsigned code;};
static vector<P> row[12];
static int head[4096],linker[50000],rx,ry;
static vector<Entry> prepared;
static V need;
static S M,u;
static V tcoef[13];
static void half(int i,int x,int y,V a,unsigned z,int side){
 if(i==6+6*side){
    ++halve;
    if(!side){prepared.push_back({x,y,a,z});return;}
    int f=rx-x,g=ry-y;
    V b=add(need,neg(a));
    int r=pack(b);
    int t=(((r*41+f)*41+g)*1229)&4095;
    for(int w=head[t];w>=0;w=linker[w]){
       auto& v=prepared[w];
       if(v.i!=f||v.j!=g||pack(v.v)!=r)continue;
       unsigned z0=v.code,z1=z;
       for(int l=0;l<6;++l){
         rightword[l]=row[l][z0%8].x;z0/=8;
         rightword[l+6]=row[l+6][z1%8].x;z1/=8;
       }
       finish();
    }
    return;
 }
 for(unsigned w=0;w<row[i].size();++w){
    auto& f=row[i][w];
    half(i+1,x+f.x[0],y+f.x[1],add(a,f.v),z|(w<<(3*(i%6))),side);
 }
}
static void phase(){
 ++phases;
 V h[13]{};
 for(int i=0;i<13;i++)for(int j=0;j<13;j++)for(int k=0;k<6;k++)
   h[i][k]+=wedge[k][i][j]*u[j];
 V e{};
 for(int j=0;j<13;++j)e=add(e,mul(h[j],M[j]));
 for(int i=0;i<6;i++){demand(e[i]%3==0);e[i]/=3;}
 e=add(e,mul(h[12],(R(rightword[12])-M[12])/3));
 need=neg(e);
 for(int i=0;i<12;++i){
   row[i].clear();
   for(auto t:letters[(M[i]+9)/2]){
     if(mod(Q(t)-u[i]))continue;
     int a=(R(t)-M[i])/3,b=(Q(t)-u[i])/3;
     V v=add(mul(h[i],a),mul(tcoef[i],b));
     row[i].push_back({t,v});
   }
   if(row[i].empty())return;
   demand(row[i].size()<=8);
 }
 ++filtered;
 prepared.clear();
 half(0,0,0,V{},0,0);
 demand(prepared.size()<50000);
 for(unsigned i=0;i<prepared.size();++i){
    auto& v=prepared[i];
    int t=(((pack(v.v)*41+v.i)*41+v.j)*1229)&4095;
    linker[i]=head[t];head[t]=int(i);
 }
 half(6,0,0,V{},0,1);
 for(auto& v:prepared){
    int t=(((pack(v.v)*41+v.i)*41+v.j)*1229)&4095;
    head[t]=-1;
 }
}
static void search(T c,T sums){
    rightword[12]=c;
    rx=(sums[0]-c[0])/3;ry=(sums[1]-c[1])/3;
    int du=(Q(sums)-Q(c))/3;
    u[12]=Q(c);
    vector<int> low[2187];
    for(int a=0;a<729;++a){
       int z=a,r=0;V l{};
       for(int i=0;i<6;++i){int q=z%3;z/=3;r+=q;l=add(l,mul(tcoef[i],q));}
       low[pack3(l,r)].push_back(a);
    }
    for(int b=0;b<729;++b){
       int z=b,r=du;V l=mul(tcoef[12],-u[12]);
       for(int i=6;i<12;++i){u[i]=z%3;z/=3;r-=u[i];l=add(l,mul(tcoef[i],-u[i]));}
       for(int a:low[pack3(l,r)]){
         int t=a;for(int i=0;i<6;i++){u[i]=t%3;t/=3;}
         phase();
       }
    }
}
static void solve(){
    T y=totals[task];
    for(int i=0;i<13;i++){
       M[i]=2*(m1[(i+1)%13]-'0')-9;
       tcoef[i].fill(0);
    }
    for(int i=0;i<13;i++)for(int j=0;j<13;j++)for(int k=0;k<6;k++)
       tcoef[i][k]+=wedge[k][j][i]*M[j];
    for(int i=0;i<7;i++){
       cm[i]=0;
       for(int j=0;j<37;j++)cm[i]+=M[pos[j]]*M[pos[(j+rep[i])%37]];
    }
    for(auto t:letters[m1[0]-'0']){
       bool ok=true;
       for(int i=0;i<3;++i)if((y[i]-t[i])%6)ok=false;
       if(ok)search(t,y);
    }
}
int main(int argc,char** argv){
 if(argc!=2)return 1;
 task=atoi(argv[1]);
 demand(task>=0&&task<18);
 fill(head,head+4096,-1);
    ios::sync_with_stdio(false);cin.tie(nullptr);
    vector<bool> composite(5000001);
    for(int i=2;i<=5000000;i++)if(!composite[i]){
        primes.push_back(i);
        for(int j=i+i;j<=5000000;j+=i)composite[j]=true;
    }
    int cut,cs[333];demand(bool(cin>>cut)&&cut==25846028);
    for(int& x:cs)demand(bool(cin>>x)&&abs(x)<=1000000);
    orbit[0]=6;
    for(int i=0,y=1;i<36;i++,y=2*y%37){
        orbit[y]=i%6;cosine[i%6]+=cs[9*y];
        if(i<6)rep[i]=y;
    }
    for(int i=1;i<37;i++)for(int j=1;j<37;j++){
        int k=(i+j)%37;
        if(!k)for(int t=0;t<6;t++)--structure[orbit[i]][orbit[j]][t];
        else if(rep[orbit[k]]==k)++structure[orbit[i]][orbit[j]][orbit[k]];
    }

 for(int a=-3;a<=3;a+=2)for(int b=-3;b<=3;b+=2)for(int c=-3;c<=3;c+=2)
    letters[(a+b+c+9)/2].push_back({a,b,c});
 pos[0]=12;
 for(int j=0,k=1;j<36;j++,k=2*k%37)pos[k]=j%12;
 for(int d=0;d<6;d++)for(int j=0;j<37;j++){
    int a=pos[j],b=pos[(j+(1<<d))%37];
    wedge[d][a][b]++;wedge[d][b][a]--;
 }
 while(cin>>m0>>m1){
    demand(m0.size()==6&&m1.size()==13);
    trivial=pinned=phases=halve=filtered=checks=real=total=0;
    solve();
    cout<<"row "<<m0<<" "<<m1<<" "<<trivial<<" "<<pinned<<" "<<phases<<" "<<filtered<<" "<<halve<<" "<<checks<<" "<<real<<" "<<total<<endl;
 }
}
