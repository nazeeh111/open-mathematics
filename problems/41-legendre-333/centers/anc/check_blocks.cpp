// Independent census of 37^4 block translations per centered input.
// Use negative supports, cyclic bit rotations and a vector table of misses.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <iostream>
using namespace std;
using U=uint64_t;
constexpr int n=1369;
struct Map{
   unsigned char cnt[111][n];
   void prepare(){
      U z[9]{};
      int c=0;
      for(auto& w:z){
         int t;cin>>t;assert(cin);
         if(!(t&4096))w=1;
         int v=1;
         for(int k=0;k<36;++k){
            if(!(t>>(k%12)&1))w|=U(1)<<v;
            v=v*2%37;
         }
         c+=__builtin_popcountll(w);
      }
      assert(c==166);
      const U full=(U(1)<<37)-1;
      int h=0;
      for(int r:{1,2,4}){
         int total[3][37]{};
         for(int x=0;x<9;++x){
            U a=z[x]&full,b=z[(x+r)%9]&full;
            for(int d=0;d<37;++d){
                total[x%3][d]+=__builtin_popcountll(a&b);
                b=(b>>1)|((b&1)<<36);
            }
         }
         for(int i=0;i<n;++i){
            int p[3]={0,i%37,i/37};
            for(int d=0;d<37;++d){
               int s=0;
               for(int j=0;j<3;++j)s+=total[j][(d+37+p[j]-p[(j+r)%3])%37];
               assert(0<=s&&s<=166);
               cnt[h+d][i]=s;
            }
         }
         h+=37;
      }
   }
};
Map a,b;
int main(){
 int id;
 while(cin>>id){
    a.prepare();b.prepare();
    int best=333,mult=0,ax=0,small=333,proper=0,m=0;
    int h[112]{};
    for(int i=0;i<n;++i){
       unsigned char diff[n]{};
       for(int d=0;d<111;++d){
           int v=165-a.cnt[d][i];
           for(int j=0;j<n;++j)diff[j]+=b.cnt[d][j]!=v;
       }
       for(int j=0;j<n;++j){
           int z=2*diff[j];++h[diff[j]];
           if(z<best){best=z;m=i*n+j;mult=1;}
           else if(z==best)++mult;
           auto ok=[&](int d){return a.cnt[d][i]+b.cnt[d][j]==165;};
           if(!ok(0)||!ok(37)||!ok(74))continue;
           ++ax;small=min(small,z);
           bool g=true;
           for(int d=1;d<37;++d){
              int x=0;
              for(int s:{d,74-d,74+d})x+=a.cnt[s][i]+b.cnt[s][j];
              if(x!=495){g=false;break;}
           }
           proper+=g;
       }
    }
    cout<<"block "<<id<<' '<<best<<' '<<m/n<<' '<<m%n<<' '<<mult<<' '<<ax<<' '<<small<<' '<<proper<<' '<<h[0];
    for(int j=111;j>=best/2;--j)cout<<' '<<h[j];
    cout<<endl;
 }
 assert(cin.eof());cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
