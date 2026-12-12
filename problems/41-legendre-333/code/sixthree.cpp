// H6 x H3 projected census at length 111. CRT t mod 3, j mod 37.
// M is the 37 projection, R=(3*x0-M)/2, S=(x1-x2)/2.
// An H6-invariant first word forces R*S^* to be real on the second.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using T=array<int,3>;
using W=array<T,13>;
using U=uint64_t;
using K=array<int,7>;
using V=array<int,6>;
using S=array<int,13>;
static void demand(bool x){if(!x){cerr<<"invariant failure\n";abort();}}
static int mod(int x){int y=x%3;return y<0?y+3:y;}
static int dot(T a,T b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
static int R(T x){return (2*x[0]-x[1]-x[2])/2;}
static int Q(T x){return (x[1]-x[2])/2;}
static vector<T> letters[10];
static int pos[37],wedge[6][13][13];
static string m0,m1;static int task;
static T totals[6][2]={
 {{13,-15,3},{-5,3,3}},{{-9,-1,11},{-11,1,11}},{{-9,-1,11},{-7,-5,13}},
 {{-11,1,11},{-9,-1,11}},{{-13,-1,15},{-5,1,5}},{{-1,-1,3},{-11,-5,17}}};
static W leftword,rightword;
static map<K,vector<W>> objects;
static U first,phases,halve,filtered,checks,real,total;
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
  auto h=sig(rightword);
  for(int i=0;i<7;++i)h[i]=(i==6?662:-6)-h[i];
  auto it=objects.find(h);
  if(it==objects.end())return;
  for(auto& a:it->second){
     for(int k=0;k<3;k++)for(int s=0;s<37;s++){
        int d=0;
        for(auto z:{&a,&rightword})for(int t=0;t<3;t++)for(int j=0;j<37;++j)
            d+=(*z)[pos[j]][t]*(*z)[pos[(j+s)%37]][(t+k)%3];
        demand(d==((k||s)?-6:662));
     }
     cout<<"pair "<<output(a)<<" "<<output(rightword)<<"\n";++total;
  }
}
static void generate(int i,int x,int y){
 if(max(abs(x),abs(y))>3*(6-i))return;
 if(i==6){
    ++first;objects[sig(leftword)].push_back(leftword);return;
 }
 for(T a:letters[m0[i]-'0']){
    leftword[i]=leftword[i+6]=a;
    generate(i+1,x-a[0],y-a[1]);
 }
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
// The first six and last six noncentral orbits are joined twice.
// Each list in the second join has at most eight options, packed in 3 bits.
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
    T x=totals[task][0],y=totals[task][1];
    objects.clear();
    for(int i=0;i<3;i++){
        int w=x[i];
        while(w>6)w-=12;
        while(w<-6)w+=12;
        demand(abs(w)<=3);
        leftword[12][i]=w;
    }
    generate(0,(x[0]-leftword[12][0])/6,(x[1]-leftword[12][1])/6);
    if(objects.empty())return;
    for(int i=0;i<13;i++){
       M[i]=2*(m1[(i+1)%13]-'0')-9;
       tcoef[i].fill(0);
    }
    for(int i=0;i<13;i++)for(int j=0;j<13;j++)for(int k=0;k<6;k++)
       tcoef[i][k]+=wedge[k][j][i]*M[j];
    for(auto t:letters[m1[0]-'0']){
       bool ok=true;
       for(int i=0;i<3;++i)if((y[i]-t[i])%6)ok=false;
       if(ok)search(t,y);
    }
}
int main(int argc,char** argv){
 if(argc!=2)return 1;
 task=atoi(argv[1]);
 demand(task>=0&&task<=5);
 fill(head,head+4096,-1);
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
    first=phases=halve=filtered=checks=real=total=0;
    solve();
    cout<<"row "<<m0<<" "<<m1<<" "<<first<<" "<<phases<<" "<<filtered<<" "<<halve<<" "<<checks<<" "<<real<<" "<<total<<endl;
 }
}
