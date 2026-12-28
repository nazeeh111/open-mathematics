// Direct lift of a rotating-column projection in the original CRT coordinates.
// All slopes and all central sign words, no assumption on the second signs.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using I=int64_t;
using Word=array<signed char,333>;
using Freq=array<int,108>;
struct Part{Word x;Freq u,v;};
using List=vector<Part>;
List L[5];
int co[333],p[111],d[108];
void gen(int k){
 set<Word> seen;
 for(int r=0;r<(k?9:1);r++)for(int mask=0;mask<512;mask++){
    Word a{};
    int c=k?1<<(k-1):0;
    for(int h=0;h<(k?9:1);h++){
       for(int j=c;j<333;j+=37){
          int bit=(j+90-h*r)%9;
          a[j]=(mask>>bit&1)?1:-1;
       }
       c=c*16%37;
    }
    bool ok=true;
    for(int j=0;j<111&&ok;j++)if(a[j]&&a[j]+a[j+111]+a[j+222]!=p[j])ok=false;
    if(!ok||!seen.insert(a).second)continue;
    Part w{};w.x=a;
    for(int f=0;f<108;f++)for(int i=0;i<333;i++)if(a[i]){
       w.u[f]+=a[i]*co[d[f]*i%333];w.v[f]+=a[i]*co[(d[f]*i+111)%333];
    }
    L[k].push_back(w);
 }
 assert(!L[k].empty());
}
bool possible(I x,I y){
 return 4*(x*x+x*y+y*y)<=3*I(25846400)*25846400;
}
int main(){
 int v;cin>>v;assert(v==25846028);
 for(int& x:co)cin>>x;
 int n=0;
 for(int j=1;j<=166;j++)if(j%3&&j%37)d[n++]=j;
 assert(n==108);
 string s;int ix=0;
 while(cin>>s){
   assert(s.size()==111);
   for(int i=0;i<111;i++)p[i]=2*(s[i]-'0')-3;
   I all=1,checked=0,kept=0;
   cout<<"parts "<<ix;
   for(int k=0;k<5;k++){
      L[k].clear();gen(k);all*=L[k].size();
      cout<<' '<<L[k].size();
   }
   cout<<" total "<<all<<endl;
   int i=0;
   for(auto& a:L[0])for(auto& b:L[1])for(auto& c:L[2]){
     Freq u,v;
     for(int j=0;j<n;j++){u[j]=a.u[j]+b.u[j]+c.u[j];v[j]=a.v[j]+b.v[j]+c.v[j];}
     for(auto& e:L[3])for(auto& f:L[4]){
       checked++;int j=0;
       while(j<n&&possible(u[j]+e.u[j]+f.u[j],v[j]+e.v[j]+f.v[j]))++j;
       if(j<n)continue;
       ++kept;Word w{};
       for(int l=0;l<333;++l){w[l]=a.x[l]+b.x[l]+c.x[l]+e.x[l]+f.x[l];assert(w[l]*w[l]==1);}
       for(int l=0;l<111;++l)assert(w[l]+w[l+111]+w[l+222]==p[l]);
       cout<<"candidate "<<ix<<' ';for(auto t:w)cout<<(t>0?'+':'-');cout<<"\n";
     }
     ++i;
   }
   assert(all==checked&&i);
   cout<<"done "<<ix++<<' '<<checked<<' '<<kept<<' '<<double(clock())/CLOCKS_PER_SEC<<endl;
 }
 assert(ix>0);
}
