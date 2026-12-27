// Recheck one and two varying triples using moments in the prime field.
// Input consists of the centered minority masks computed from rows.py.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
constexpr int p=37;
using V=array<int,p>;
using T=array<int,3>;
using I=uint64_t;
constexpr int A[2][6][3]={
 {{7,7,1},{7,-1,-7},{-11,-1,-1},{7,-1,-1},{7,-13,1},{1,1,-1}},
 {{7,-1,-1},{7,-7,1},{-11,7,-1},{7,7,1},{1,-1,-13},{1,-1,-1}}
};
int c(int j){int u=j%p;return u<0?u+p:u;}
V words[148];
map<int,vector<int>> masks;
using Moments=array<unsigned char,8>;
Moments G[148][148][p];
void setup(){
 string s;int n=0;
 while(cin>>s){
    if(s=="total"){string other;getline(cin,other);continue;}
    int w;I x;cin>>w>>x;assert(cin&&s=="row"&&__builtin_popcountll(x)==w);
    for(int a:{1,-1}){
       V y;
       for(int j=0;j<p;++j)y[j]=a*(1-2*int(x>>j&1));
       int t=0;for(int j=0;j<p;++j)t+=j*y[j];
       assert(n<148&&t%p==0);
       masks[a*(37-2*w)].push_back(n);words[n++]=y;
    }
 }
 assert(n==148);
 int u[37][8]{};
 for(int j=0;j<37;++j){
    int a=1,m=0;
    for(int h=1;h<=14;++h){a=a*j%37;if(h>3&&h%3)u[j][m++]=a;}
    assert(m==8);
 }
 for(int a=0;a<n;a++)for(int b=0;b<n;b++){
    V r{};
    for(int x=0;x<37;++x)for(int y=0;y<37;++y)r[c(y-x)]+=words[a][x]*words[b][y];
    for(int h=0;h<37;++h){
       int v[8]={};
       for(int l=0;l<37;++l)for(int j=0;j<8;++j)v[j]+=u[c(h+l)][j]*r[l];
       for(int j=0;j<8;++j)G[a][b][h][j]=c(v[j]);
    }
 }
}
vector<T> offsets;
using Pair=array<int,2>;
Pair initial(int k,int i,T x){
 auto z=A[k][i];int a=0,b=0;
 for(int j=0;j<3;++j){
    int n=z[j]*z[(j+1)%3];a+=n*x[j];b+=n*x[j]*x[j];
 }
 return {c(a),c(b)};
}
vector<I> signatures(int k,int i,T x,int s){
 auto q=A[k][i];
 vector<I> ans;
 for(int a:masks[q[0]])for(int b:masks[q[1]])for(int d:masks[q[2]]){
    I key=0;
    for(int j=0;j<8;++j){
       int v=G[a][b][x[0]][j]+G[b][d][x[1]][j]+G[d][a][x[2]][j];
       key=key*p+c(v*s);
    }
    ans.push_back(key);
 }
 sort(ans.begin(),ans.end());return ans;
}
int main(){
 setup();
 for(int a=0;a<p;++a)for(int b=0;b<p;++b)if(a||b)offsets.push_back({a,b,c(-a-b)});
 I total=0,other=0;
 for(int k=0;k<2;++k)for(int i=0;i<6;++i){
    for(auto a:offsets)assert((initial(k,i,a)!=Pair{}));
    for(int j=i+1;j<6;++j){
       int n=0;I count=0;
       for(auto a:offsets)if((a[0]?a[0]:a[1])==1)for(auto b:offsets){
          auto x=initial(k,i,a),y=initial(k,j,b);
          if(c(x[0]+y[0])||c(x[1]+y[1]))continue;
          ++n;
          auto first=signatures(k,i,a,1),second=signatures(k,j,b,-1);
          I hits=0;
          for(auto v:first){
             auto r=equal_range(second.begin(),second.end(),v);hits+=r.second-r.first;
          }
          count+=hits;
          if(hits){
             for(int z:{a[0],a[1],a[2],b[0],b[1],b[2]})if(z!=0&&z!=1&&z!=36){other+=hits;break;}
          }
       }
       assert(n==38);
       if(count)cout<<k<<' '<<i<<' '<<j<<' '<<count<<"\n";
       total+=count;
    }
 }
 cout<<"total "<<total<<' '<<other<<"\n";
 cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
