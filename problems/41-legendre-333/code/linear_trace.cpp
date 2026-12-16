#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
struct Col{ int x,y; };
struct Spec{U v;Col a[56];};
static int c[333],freq[56],id[3][37];
static void must(bool ok){if(!ok)exit(7);}
static void prepare(){
  int n;must(bool(cin>>n)&&n==25846028);
  for(int &x:c)must(bool(cin>>x));
  for(int i=0;i<3;i++)for(int j=0;j<36+(i!=0);j++){
     int v;must(bool(cin>>v)&&v%3==i&&v%111&&v>0&&v<333);
     id[i][j]=v;
  }
  int k=0;
  bool used[333]{};
  for(int i=1;i<333;i++){
      int d=i*29%333;if(used[d])continue;
      must(k<56);freq[k++]=d;
      for(int j=0;j<3;j++,d=d*121%333)used[d]=used[333-d]=true;
  }
  must(k==56);
  stable_sort(freq,freq+56,[](int i,int j){return gcd(i,333)%9==0 && gcd(j,333)%9!=0;});
}
static Spec from(int l,U v){
   Spec a{};a.v=v;
   for(int k=0;k<56;k++){
      int x=l?0:-2*c[0],y=l?0:-2*c[111];
      for(U b=v;b;b&=b-1){
         int j=__builtin_ctzll(b);
         for(int i=0,d=id[l][j]*freq[k]%333;i<3;i++,d=d*121%333){x-=2*c[d];y-=2*c[(d+111)%333];}
      }
      a.a[k]={x,y};
   }
   return a;
}
int main(int argc,char**argv){
   ios::sync_with_stdio(false);cin.tie(nullptr);
   must(argc==2);
   prepare();
   int m,idx=atoi(argv[1]);
   must(bool(cin>>m)&&idx>=0&&idx<m);
   vector<Spec> rows[3];
   for(int j=0;j<=idx;j++)for(int l=0;l<3;l++){
       int n;must(bool(cin>>n));
       while(n--){
          U v;must(bool(cin>>v));
          if(j==idx)rows[l].push_back(from(l,v));
       }
   }
   U cnt[5]{};
   for(const Spec& a:rows[0])for(const Spec& b:rows[1]){
       Col z[56];for(int k=0;k<56;k++)z[k]={a.a[k].x+b.a[k].x,a.a[k].y+b.a[k].y};
       for(const Spec& h:rows[2]){
          int k=0;
          for(;k<56;k++){
             int64_t x=z[k].x+h.a[k].x,y=z[k].y+h.a[k].y;
             if(4*(x*x+x*y+y*y)>3LL*25846400*25846400)break;
          }
          cnt[0]++;cnt[1]+=k>=6;cnt[2]+=k>=18;cnt[3]+=k>=36;
          if(k==56){
             cnt[4]++;
             array<int,333> negative{};negative[0]=1;
             U vec[3]={a.v,b.v,h.v};
             for(int l=0;l<3;l++)for(U t=vec[l];t;t&=t-1)
                 for(int j=0,r=id[l][__builtin_ctzll(t)];j<3;j++,r=r*121%333)negative[r]=1;
             must(accumulate(negative.begin(),negative.end(),0)==166);
             for(int x:negative)cout<<(x?'-':'+');
             cout<<'\n';
          }
       }
   }
   for(U v:cnt)cerr<<v<<' ';
   cerr<<'\n';
}
