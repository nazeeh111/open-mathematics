// Zero sums (with repetition) of the 72 nonzero order-three defect vectors.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using T=array<int,18>;
using V=vector<int>;
T f[72];int n;int typ[72],cnt[72],r[72][18];
U key[72];
int at(int d){d%=37;return min(d,37-d)-1;}
U code(T t){
 U h=0;
 for(int j=0,q=1;j<6;++j,q=q*2%37)for(int d:{q,10*q}){
    int a=t[at(d)];assert(abs(a)<=1);h=16*h+a;
 }
 return h;
}
void init(){
 string s;map<T,int> d;
 while(cin>>s){
   string v;
   if(s!="partial"){getline(cin,v);continue;}
   U id;cin>>id;int w=37-2*__builtin_popcountll(id);T t{},b{};
   for(int& x:t)cin>>x;
   for(int i=0;i<18;++i)b[i]=(t[i]-t[at(10*(i+1))])/4;
   if(!d.count(b)){assert(n<72);f[n]=b;key[n]=code(b);typ[n]=w;d[b]=n++;}
   int i=d[b];assert(w==typ[i]);++cnt[i];
 }
 assert(n==72);
 for(int i=0;i<72;++i)for(int t=0,q=1;t<18;++t,q=q*2%37){
    T z;
    for(int j=0;j<18;++j)z[j]=f[i][at(q*(j+1))];
    r[i][t]=d.at(z);
    assert((r[i][t]==i)==(t==0));
 }
}
struct Part{U h;int id;};
vector<Part> table[5];
void grow(int depth,int j,int y,U h){
 table[depth].push_back({h,y});
 if(depth<4)for(int i=j;i<n;++i)grow(depth+1,i,y*72+i,h+key[i]);
}
void append(V& a,int z,int depth){
 if(depth){append(a,z/72,depth-1);a.push_back(z%72);}
}
int factorial(int k){int r=1;for(int i=2;i<=k;++i)r*=i;return r;}
int main(){
 init();grow(0,0,0,0);
 for(auto& a:table)sort(a.begin(),a.end(),[](const Part& p,const Part& q){return p.h<q.h;});
 for(int size=1;size<=9;++size){
    int l=size/2,h=size-1-l;
    set<V> data;
    for(int i=0;i<72;++i){
       if(*min_element(r[i],r[i]+18)!=i)continue;
       auto& b=table[h];int k=b.size();
       for(auto x:table[l]){
          U t=0-key[i]-x.h;
          auto ptr=lower_bound(b.begin(),b.begin()+k,t,[](Part v,U u){return v.h<u;});
          for(;ptr!=b.end()&&ptr->h==t;++ptr){
             V a;
             append(a,x.id,l);append(a,ptr->id,h);
             if(!is_sorted(a.begin(),a.end()))continue;
             a.push_back(i);V smallest;
             for(int t=0;t<18;++t){
                V b;for(int j:a)b.push_back(r[j][t]);sort(b.begin(),b.end());
                if(!t||b<smallest)smallest=b;
             }
             data.insert(smallest);
          }
       }
    }
    map<int,array<U,3>> stats;
    for(auto a:data){
       int b=0;U choices=1;
       T y{};map<int,int> mult;int rot=0;
       for(int i:a){
          b+=typ[i]==9;choices*=cnt[i];++mult[i];
          for(int j=0;j<18;++j)y[j]+=f[i][j];
       }
       for(int t=0;t<18;++t){
          V p;for(int i:a)p.push_back(r[i][t]);sort(p.begin(),p.end());rot+=a==p;
       }
       int v=factorial(b)*factorial(size-b);
       for(auto [k,z]:mult)v/=factorial(z);
       assert(y==T{}&&v%rot==0);
       {
          cout<<"shape "<<size<<' '<<b<<' '<<rot;
          for(int j:a)cout<<' '<<j;
          cout<<"\n";
       }
       auto& q=stats[b];q[0]++;q[1]+=v/rot;q[2]+=v/rot*choices;
    }
    for(auto [b,q]:stats)cout<<"order "<<size<<" nine "<<b<<" orbits "<<q[0]<<" labeled "<<q[1]<<" words "<<q[2]<<endl;
 }
}
