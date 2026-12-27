#pragma once
// Template input, common center normalization and length-nine sums.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <fstream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using T=array<int,3>;
using R=array<int,6>;
using W=array<int,9>;
using Z=array<int,12>;
using P=array<int,5>;
struct Pair {int f;W x,y;};
int m(int t){return (t%3+3)%3;}
int at[37],depth[37],eps37[37];
void init(){
    at[0]=6;
    for(int e=0;e<6;++e)for(int d=0,j=1<<e;d<3;++d,j=j*10%37){
        at[j]=at[37-j]=e;
        depth[j]=depth[37-j]=d;
        eps37[j]=1;eps37[37-j]=-1;
    }
}
int center(int t,int h,int f){
    if(!t)return 1;
    int c=t==4?f/3:t==5?f%3:0;
    return (t==1||t==2||t==5?-1:1)*(c==h?-1:1);
}
struct Short{
    vector<Pair> pairs;
    map<P,vector<W>> index;
    void grow(int f){
       T totals[2]={{-9,-1,11},{-11,1,11}};
       int side=f<0?0:1;
       vector<T> v[3];
       for(int i=0;i<3;++i)for(int a=-21;a<=21;a+=2)for(int b=-21;b<=21;b+=2){
          T p{a,b,totals[side][i]-a-b};
          if(abs(p[2])>21)continue;
          bool ok=true;
          for(int j=1;j<=2;++j)if(m(p[j]-center(i+3*side,j,f))!=m(p[0]-center(i+3*side,0,f)))ok=false;
          if(ok)v[i].push_back(p);
       }
       for(auto a:v[0])for(auto b:v[1])for(auto c:v[2]){
          W w={a[0],b[0],c[0],a[1],b[1],c[1],a[2],b[2],c[2]};
          P p{};
          for(int h=0;h<=4;++h){
             for(int i=0;i<9;++i)p[h]+=w[i]*w[(i+h)%9];
             if(side)p[h]=(h?-74:594)-p[h];
          }
          if(p[0]<9||p[0]>585)continue;
          if(!side)index[p].push_back(w);
          else{
             auto it=index.find(p);if(it==index.end())continue;
             for(auto x:it->second)pairs.push_back({f,x,w});
          }
       }
    }
    void make(){
       for(int i=-1;i<9;++i)grow(i);
       index.clear();
    }
};
struct Base{
    int k,w[6][7];
    int ix[6][7],n=0;
    void read(int goal){
       cin>>k;assert(goal==k);
       for(int t=0;t<6;++t)for(int j=0;j<7;++j){
          int a;cin>>a;assert(cin&&abs(a)<=3&&a%2!=0);w[t][j]=a;
          ix[t][j]=j<6&&abs(a)==1?n++:27;
       }
       assert(n==27);
    }
    void info(int t,R v,int& base,int& a,int& b)const{
       a=b=base=0;
       for(int j=0;j<6;++j){
          int z=w[t][j];
          if(v[j]||abs(z)==3)base+=2*z;
          else {
             base+=6*z;
             if(z>0)++a;else ++b;
          }
       }
    }
    bool fit(int t,const Pair& p,int base,int a,int b,T& r)const{
       int x=0,y=0;
       for(int i=0;i<3;++i){
           int z=base+center(t,i,p.f)-(t<3?p.x:p.y)[t%3+i*3];
           if(z%6)return false;
           r[i]=z/6;
           x+=max(r[i],0);y+=max(-r[i],0);
       }
       assert(x-y==2*(a-b));
       return x<=2*a&&y<=2*b;
    }
};
