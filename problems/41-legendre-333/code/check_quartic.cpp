// Independently join blocks of four and five columns. Recover the ten
// integer coefficients by cyclic lags at 111. Check the norm at three
// different split rational primes, using order 37 elements in each.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
using U=uint64_t;
using Big=__int128_t;
using T=array<int,3>;
using Key=array<int,3>;
using K=array<int,10>;
static void test(bool x){if(!x){cerr<<"quartic cross-check failed\n";exit(2);}}
static int c[333],rho[37],orbits[37],anchor[10],freq[9],g;
static T center,goal;
static int margin[10];
static U admissible,raw,reps,kept;
struct Piece {
    U id=0;
    T sums{};
    int weight=0;
    int a[9]{},b[9]{};
    int orientation=0;
};
static vector<Piece> list0[2];
static void combine(int side,int j,int stop,Piece u){
    if(j==stop){list0[side].push_back(u);return;}
    for(int m=0;m<64;m++){
        int a=(m>>4),b=(m>>2)&3,d=m&3;
        if(a+b+d!=(margin[j]+9)/2)continue;
        T v={2*a-3,2*b-3,2*d-3};
        Piece t=u;t.id=(t.id<<6)+m;
        if(!t.orientation&&g)t.orientation=b-d;
        for(int h=1;h<37;h++)if(orbits[h]==j){
            auto w=v;
            if(g&&rho[h])swap(w[1],w[2]);
            for(int l=0;l<3;l++){t.sums[l]+=w[l];t.weight+=abs(w[l])==3;}
            for(int f=0;f<9;f++){
                int q=c[9*(h*freq[f]%37)];
                t.a[f]+=q*(2*w[0]-w[1]-w[2]);
                t.b[f]+=q*(w[1]-w[2]);
            }
        }
        combine(side,j+1,stop,t);
    }
}
static vector<U> expected;
static void join(){
   Piece start;
   start.sums=center;
   for(int u:center)start.weight+=abs(u)==3;
   for(int i=0;i<9;i++){
      start.a[i]=(2*center[0]-center[1]-center[2])*1000000;
      start.b[i]=(center[1]-center[2])*1000000;
   }
   combine(0,1,5,start);combine(1,5,10,Piece{});
   map<T,map<int,vector<const Piece*>>> bins;
   for(auto& t:list0[0])bins[t.sums][t.weight].push_back(&t);
   for(auto& v:list0[1]){
        T h;for(int i=0;i<3;i++)h[i]=goal[i]-v.sums[i];
        auto it=bins.find(h);if(it==bins.end())continue;
        for(auto& l:it->second){
            int delta=55-l.first-v.weight;
            if(delta<0||!(admissible>>delta&1))continue;
            raw+=l.second.size();
            for(auto p:l.second){
                if((p->orientation?p->orientation:v.orientation)>0)continue;
                ++reps;
                bool win=true;
                for(int i=8;i>=0;i--){
                    int64_t x=v.a[i]+p->a[i],y=v.b[i]+p->b[i];
                    if(x*x+3*y*y>51693000LL*51693000){win=false;break;}
                }
                if(win)expected.push_back((p->id<<30)|v.id);
            }
        }
   }
   sort(expected.begin(),expected.end());
   test(adjacent_find(expected.begin(),expected.end())==expected.end());
}
static constexpr int prime[]={14800001,14800223,14800519};
static constexpr int root[]={6929419,8960772,2502128};
static int64_t values[3][9][10];
static void fields(){
   for(int h=0;h<3;h++){
       int p=prime[h],v=root[h];
       for(int i=2;i*i<=p;i++)test(p%i!=0);
       int powers[37]={1};
       for(int i=1;i<37;i++)powers[i]=int64_t(powers[i-1])*v%p;
       test(int64_t(powers[36])*v%p==1&&v!=1);
       for(int j=0;j<9;j++)for(int i=0;i<37;i++)
           values[h][j][orbits[i]]+=powers[freq[j]*i%37];
   }
   Big bound=1;
   for(int i=0;i<9;i++)bound*=167;
   test(Big(prime[0])*prime[1]*prime[2]>2*bound);
}
static void cross(const K& a,const string& name,const string& value){
   test(name.size()==27);
   T b[10];b[0]=center;
   U u=0;
   for(int i=0;i<27;i++){
      int t=name[i]-'0';test(t>=0&&t<4);
      b[i/3+1][i%3]=2*t-3;u=(u<<2)|t;
   }
   test(kept<expected.size()&&expected[kept++]==u);
   int w[222];
   for(int i=0;i<111;i++){
       int t=i%3,j=i%37;
       if(j&&g&&rho[j])t=(3-t)%3;
       w[i]=w[i+111]=b[orbits[j]][t];
   }
   for(int k=0;k<10;k++){
       int h=75*anchor[k]%111;
       int r=h+37;if(r>=111)r-=111;
       int t=0;
       for(int i=0;i<111;i++)t+=w[i]*(w[i+h]-w[i+r]);
       test(t==4*(167*(k==0)-a[k]));
   }
   test(value.size()>0&&value.size()<=23);
   Big n=0;
   for(char t:value)if(t!='-'){test(t>='0'&&t<='9');n=10*n+(t-'0');}
   if(value.front()=='-')n=-n;
   Big limit=1;
   for(int i=0;i<9;i++)limit*=167;
   test(-limit<=n&&n<=limit);
   for(int h=0;h<3;h++){
       int p=prime[h];int64_t d=1;
       for(int j=0;j<9;j++){
           int64_t v=0;
           for(int i=0;i<10;i++)v+=values[h][j][i]*a[i];
           d=d*(v%p)%p;
       }
       test((n-d)%p==0);
   }
}
int main(int argc,char** argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int k;test(argc==3&&bool(cin>>k)&&k==25846028);
    for(int& x:c)cin>>x;
    cin>>k>>g;
    for(int& x:goal)cin>>x;
    for(int& x:center)cin>>x;
    cin>>admissible;
    for(int& x:margin)cin>>x;
    test(bool(cin));
    for(int i=1,v=1;i<=9;i++,v=v*2%37){
        anchor[i]=v;
        int r=37;
        for(int j:{1,6,31,36}){
            int h=v*j%37;
            test(!orbits[h]);
            orbits[h]=i;rho[h]=j==6||j==31;r=min(r,h);
        }
        freq[i-1]=r;
    }
    fields();join();
    ifstream a(argv[1]),b(argv[2]);
    test(bool(a)&&bool(b));
    K t;string w,n;
    while(a>>t[0]){
        for(int i=1;i<10;i++)test(bool(a>>t[i]));
        test(bool(a>>w)&&bool(b>>n));
        cross(t,w,n);
    }
    test(a.eof()&&!(b>>w)&&b.eof()&&kept==expected.size());
    cout<<"checked "<<raw<<" "<<reps<<" "<<kept<<"\n";
}
