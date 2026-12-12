#pragma once
// Coordinates i=t*37+j, t in {0,1,2}. Label k of exceptional sign.
#include <algorithm>
#include <array>
#include <vector>
#include <numeric>
#include <iostream>
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <cstdint>
#include <map>
#include <set>
#include <string>
using namespace std;
using V=vector<int>;
using Mat=vector<V>;
using S=array<int,111>;
using U=uint64_t;
using T=array<int,3>;
using Y=array<int,9>;
static S R;
static V ev,od;
// Coordinate index of each variable of even / odd parts.

static void need(bool x){if(!x){cerr<<"bad data"<<endl;abort();}}
static inline int mod(int x){int u=x%3;return u<0?u+3:u;}
static inline U negative(U a){return (a<<32)|(a>>32);}
static inline U plus3(U a,U b){U d=a^b;return (d&~negative(d))|negative(a&b);}
static inline U sc(U a,int b){return !b?0:b==1?a:negative(a);}
static inline U lane(int i,int t=1){return sc(1ULL<<i,t);}
static inline int digit(U a,int i){return int((a>>i)&1)+2*int((a>>(32+i))&1);}
static int pow3[20];
static inline int first(U a){return __builtin_ctz(unsigned(a|(a>>32)));}
static U pack(V x){
 need(x.size()<=32);U u=0;
 for(int i=0;i<(int)x.size();++i)u|=lane(i,mod(x[i]));
 return u;
}
static int reflect(int i){return 37*(i/37)+(37-i%37)%37;}
static S add(S a,const S& b,int k=1){
 for(int i=0;i<111;i++)a[i]=mod(a[i]+k*b[i]);
 return a;
}
static S rot(const S& a,int k){
 S b{};
 for(int i=0;i<111;i++)b[i]=a[(i/37)*37+i*k%37];
 return b;
}
struct Sys {
 Mat x;V piv,free;
 Mat trans;
 explicit Sys(const Mat& a):x(a){
    int rows=int(x.size()),n=int(x[0].size());
    trans.assign(rows,V(rows));
    for(int i=0;i<rows;++i)trans[i][i]=1;
    for(int j=0;j<n;j++){
        int z=int(piv.size()),k=z;
        while(k<rows&&!x[k][j])k++;
        if(k==rows){free.push_back(j);continue;}
        piv.push_back(j);swap(x[k],x[z]);swap(trans[k],trans[z]);
        if(x[z][j]==2){
           for(int& u:x[z])u=mod(-u);
           for(int& u:trans[z])u=mod(-u);
        }
        for(k=0;k<rows;k++)if(k!=z&&x[k][j]){
           int m=x[k][j];
           for(int t=j;t<n;t++)x[k][t]=mod(x[k][t]-m*x[z][t]);
           for(int t=0;t<rows;t++)trans[k][t]=mod(trans[k][t]-m*trans[z][t]);
        }
    }
 }
 V solve(const V& b)const{
   V ans(x[0].size());
   for(unsigned i=0;i<x.size();i++){
      int t=mod(inner_product(b.begin(),b.end(),trans[i].begin(),0));
      if(i>=piv.size()){if(t)return {};}
      else ans[piv[i]]=t;
   }
   return ans;
 }
 Mat nullspace()const{
    Mat q;
    for(int i:free){
       V a(x[0].size());a[i]=1;
       for(unsigned k=0;k<piv.size();k++)a[piv[k]]=mod(-x[k][i]);
       q.push_back(a);
    }
    return q;
 }
};
static Mat transpose(const Mat& a){
 Mat b(a[0].size(),V(a.size()));
 for(unsigned i=0;i<a.size();i++)for(unsigned j=0;j<a[i].size();j++)b[j][i]=a[i][j];
 return b;
}
static vector<S> basis(bool odd){
 vector<S> out;
 for(int i:odd?od:ev){
    S a{};a[i]=1;a[reflect(i)]=odd?2:1;out.push_back(a);
 }
 return out;
}
static S lin(const vector<S>& base,const V& c){
 S r{};
 for(unsigned i=0;i<base.size();++i)if(c[i])r=add(r,base[i],c[i]);
 return r;
}
static int nxt(int i,int h,int d){return ((i/37+h)%3)*37+(i+d)%37;}
static int moment(const S& a,int h,int d,bool terms=false){
 int t=0;
 for(int i=0;i<111;i++){
    int j=nxt(i,h,d);
    t+=R[i]*R[j]*(a[j]-a[i]-(terms&&i/37+h>=3));
 }
 return mod(t);
}
static V moments(const S& a,bool odd){
 V x;
 if(odd){
    for(int h=0;h<2;h++)for(int j=1;j<=18;j++)x.push_back(moment(a,h,j));
 }else{
    for(int j=0;j<=18;j++)x.push_back(moment(a,1,j));
    for(int t=0;t<3;t++){
        int u=0;
        for(int j=0;j<37;j++)u+=R[37*t+j]*a[37*t+j];
        x.push_back(mod(u));
    }
 }
 return x;
}
[[maybe_unused]] static U polar(const S& o,const S& e,int c){
 U z=0;
 for(int d=1;d<=18;d++){
    int k=0;
    for(int i=0;i<111;i++){
        int j=nxt(i,1,d);
        k+=R[i]*R[j]*(o[j]-o[i])*(e[j]-e[i]-c*(i/37==2));
    }
    z|=lane(d-1,mod(k));
 }
 return z;
}
static int id;
static string codes[18];
[[maybe_unused]] static void init(int j){
 need(j>=0&&j<18);id=j;
 for(int i=0;i<18;i++){
    int k;need(bool(cin>>k>>codes[i])&&k==i&&codes[i].size()==39);
 }
 pow3[0]=1;for(int i=1;i<=19;i++)pow3[i]=3*pow3[i-1];
 string s=codes[id^1];need(s.substr(0,18)==s.substr(18,18));
 int ind[37]={};ind[0]=12;
 for(int i=0,w=1;i<36;i++,w=2*w%37)ind[w]=i%12;
 for(int i=0;i<111;i++){
    int j=i%37;
    R[i]=2*(s[3*ind[j]+i/37]-'0')-3;
    if(j<=18&&abs(R[i])==1){ev.push_back(i);if(j)od.push_back(i);}
 }
}
[[maybe_unused]] static vector<S> ker(bool odd){
 auto b=basis(odd); Mat columns;
 for(auto& x:b)columns.push_back(moments(x,odd));
 Sys g(transpose(columns));vector<S> out;
 for(auto& q:g.nullspace())out.push_back(lin(b,q));
 return out;
}
[[maybe_unused]] static bool canonical(const S& v){
 for(int k:{10,26,36,27,11})if(rot(v,k)<v)return false;
 return true;
}
