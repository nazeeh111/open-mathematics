// Reflection in the nine coordinate. The partner has no prescribed symmetry.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using T=array<int,3>;
using X=array<int,9>;
using Key=array<int,5>;
static int norm(T t){return t[0]*t[0]+t[1]*t[1]+t[2]*t[2];}
static vector<T> list(int s){
   vector<T> v;
   for(int a=-21;a<=21;a+=2)for(int b=-21;b<=21;b+=2){
       T t{a,b,s-a-b};
       if(abs(t[2])<=21&&norm(t)<=585)v.push_back(t);
   }
   sort(v.begin(),v.end(),[](T a,T b){return norm(a)<norm(b);});
   return v;
}
static Key key(X x){
   Key k{};
   for(int t=0;t<5;t++)for(int i=0;i<9;i++)k[t]+=x[i]*x[(i+t)%9];
   return k;
}
int main(){
  T data[]={{-11,-5,17},{-15,3,13},{-13,5,9},{-7,-3,11}};
  int sums[]={3,-5,11,-13};
  for(int q=0;q<4;q++){
    int s=sums[q];
    map<Key,vector<X>> first;
    for(T t:list((1-s)/2)){
        int u=t[0],v=t[1],w=t[2];
        if(!(u*v*w%3)||t>min(T{v,w,u},T{w,u,v}))continue;
        for(int m=-21;m<=21;m+=2){
            X x={s-2*m,u,v,m,w,w,m,v,u};
            if(!(m*x[0]%3)||abs(x[0])>21)continue;
            Key k=key(x);if(k[0]>585)continue;
            for(int i=0;i<5;i++)k[i]=(i?0:668)-74-k[i];
            first[k].push_back(x);
        }
    }
    auto p=list(data[q][0]),r=list(data[q][1]),t=list(data[q][2]);
    map<X,int> cnt;
    map<X,X> sample;
    for(auto a:p)for(auto b:r)for(auto c:t){
       if(norm(a)+norm(b)+norm(c)>585)break;
       X y={a[0],b[0],c[0],a[1],b[1],c[1],a[2],b[2],c[2]};
       auto it=first.find(key(y));
       if(it!=first.end())for(X x:it->second){cnt[x]++;
            if(!sample.count(x)||sample.at(x)>y)sample[x]=y;
        }
    }
    for(auto& [x,n]:cnt){
        int h=0;
        for(int i:x)h+=((i-1)%6==0?1:-1);
        if(h!=1&&h!=-5&&h!=7)continue;
        cout<<q<<" "<<h<<" "<<n;
        for(int a:x)cout<<" "<<a;
        for(int a:sample.at(x))cout<<" "<<a;
        cout<<"\n";
    }
  }
}
