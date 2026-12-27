// Use the eight coordinates subject to c[8]=0. Eliminate linear equations
// directly, then check all projective points of the kernel by polarization.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
using namespace std;
using Word=array<int,9>;
using V=array<int,4>;
int md(int v){return (v%37+37)%37;}
int inv(int v){for(int i=1;i<37;++i)if(md(v*i)==1)return i;abort();}
int rank_hist[5];
struct Space{
 Word s,basis[5]{},m[4]{};
 int h,n=0;
 int key[5]{},freecol[8]{},pivot[4]{};
 int q[4][5][5]{};
 uint64_t points=0,hits=0;
 void insert(){
    for(int r=0;r<4;++r){
        int v=0;
        for(int j=0;j<n;++j){
           int u=0;
           for(int t=0;t<n;++t)u+=q[r][j][t]*key[t];
           v+=key[j]*u;
        }
        if(v%37)return;
    }
    Word c{};
    for(int i=0;i<9;++i)for(int j=0;j<n;++j)c[i]+=key[j]*basis[j][i];
    int k=0;
    for(int i=8;i>=0;--i)c[i]=md(c[i]-c[0]);
    for(int t:c)if(t){k=inv(t);break;}
    assert(k);
    cout<<"case "<<h;
    for(int v:s)cout<<' '<<v;
    for(int v:c)cout<<' '<<v*k%37;
    cout<<"\n";++hits;
 }
 void generate(int t,bool nz){
    if(t==n){if(nz){++points;insert();}return;}
    for(int j=0;j<=(nz?36:1);++j){
        key[t]=j;generate(t+1,nz||j);
    }
 }
 void solve(){
    // Sum each oriented edge once with opposite incidence signs.
    for(int r=0;r<4;++r)for(int i=0;i<9;++i){
       int j=(i+1+r)%9;
       int v=s[i]*s[j];
       m[r][i]=md(m[r][i]-v);m[r][j]=md(m[r][j]+v);
    }
    int rank=0;
    for(int i=0;i<8;++i){
       int p=rank;
       while(p<4&&!m[p][i])++p;
       if(p==4){freecol[n++]=i;continue;}
       swap(m[p],m[rank]);
       int d=inv(m[rank][i]);
       for(int& t:m[rank])t=md(t*d);
       for(int j=0;j<4;++j)if(j!=rank){
          int a=m[j][i];
          for(int k=0;k<9;++k)m[j][k]=md(m[j][k]-a*m[rank][k]);
       }
       pivot[rank++]=i;
    }
    assert(n+rank==8&&n<=5);++rank_hist[rank];
    for(int i=0;i<n;++i){
       basis[i][freecol[i]]=1;
       for(int j=0;j<rank;++j)basis[i][pivot[j]]=md(-m[j][freecol[i]]);
    }
    for(int r=0;r<4;++r)for(int u=0;u<n;++u)for(int v=0;v<n;++v){
       int t=0;
       for(int i=0;i<9;++i){
          int j=(i+1+r)%9;
          t+=s[i]*s[j]*(basis[u][i]-basis[u][j])*(basis[v][i]-basis[v][j]);
       }
       q[r][u][v]=md(t);
    }
    generate(0,false);
    assert(points==(n==4?52060:1926221));
 }
};
int main(){
 string w;uint64_t points=0,passed=0;
 while(cin>>w){
    assert(w=="word");Space a{};
    cin>>a.h;for(int& v:a.s)cin>>v;assert(cin);
    a.solve();points+=a.points;passed+=a.hits;
 }
 cout<<"summary "<<points<<' '<<passed;
 for(int h:rank_hist)cout<<' '<<h;
 cout<<"\n";
}
