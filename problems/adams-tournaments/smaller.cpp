// Independent verification of the marked bound below order 12.
// Group by X and enumerate possible Y at each X. Uses no skip rules.
#include "extension-fragments.hpp"
#include <iostream>
#include <limits>
int main(){
 for(int n=9;n<=11;++n){
    const int h=n-2;
    const unsigned full=(1u<<h)-1;
    auto bases=allBases(h,false);
    std::cout<<"order "<<n<<" base types "<<bases.size()<<"\n";
    for(int d=4;d*2<n;++d){
      int hi=n-1-d, peak=std::numeric_limits<int>::min();
      std::int64_t tests=0;
      for(const auto& g:bases){
        bool ok=true;
        Rows a{};
        for(int i=0;i<h;++i){a[i]=g[i]; if(pop(g[i])<d-2 || pop(g[i])>hi)ok=false;}
        if(!ok)continue;
        auto p=pathMatrix(a,h);
        int rowsum[10]{};
        for(int i=0;i<h;++i)for(int j=0;j<h;++j)rowsum[i]+=p[i][j]+(i==j);
        for(unsigned x=0;x<=full;++x)if(pop(x)==d-1){
          unsigned must=0, optional=0;
          int add=0;
          ok=true;
          for(int i=0;i<h;++i){
             int s=pop(g[i])+2-((x>>i)&1);
             if(s<d||s>hi+1){ok=false;break;}
             if(s>hi)must|=1u<<i;
             else if(s>d)optional|=1u<<i;
             if((x>>i)&1)add+=rowsum[i];
          }
          if(!ok||pop(must)>hi||pop(must|optional)<d||pop((must|optional)&x)<2)continue;
          int w[10]{};
          for(int j=0;j<h;++j){
             w[j]=-rowsum[j];
             for(unsigned s=x;s;s&=s-1){
               int i=__builtin_ctz(s);
               w[j]+=p[j][i]-p[i][j];
             }
          }
          for(unsigned f=optional;;f=(f-1)&optional){
             unsigned y=must|f;
             if(pop(y)>=d && pop(y)<=hi && pop(x&y)>=2){
               ++tests;
               int delta=add;
               for(unsigned s=y;s;s&=s-1)delta+=w[__builtin_ctz(s)];
               peak=std::max(peak,delta);
             }
             if(!f)break;
          }
        }
      }
      std::cout<<"d "<<d<<" marked extensions "<<tests<<" peak "<<peak<<std::endl;
      if(!tests||peak>=0)return 1;
    }
 }
}
