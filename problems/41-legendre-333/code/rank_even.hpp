#pragma once
// Short vectors in an Eisenstein congruence class. The affine term is
// deliberately rounded independently of the Gram-Schmidt coefficients.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using I=int64_t;
using V=array<int,36>;
using D=array<int,6>;
constexpr int S=65536;
static void need(bool ok){if(!ok){cerr<<"lattice check failed\n";exit(2);}}
static I floorDiv(I a){return a<0?-1-((-1-a)/S):a/S;}
using P=array<int,2>;
using T=array<P,3>;
static int md(int x){return (x%3+3)%3;}
static int norm(int x,int y){return x*x-x*y+y*y;}
[[maybe_unused]] static int first(I x){return int(floorDiv(-x+S/2));}
static P add(P a,P b){return {a[0]+b[0],a[1]+b[1]};}
static P by(P a,P b){int x=a[0],y=a[1],u=b[0],v=b[1];return {x*u-y*v,x*v+y*u-y*v};}
static P conjg(P a){return {a[0]-a[1],-a[1]};}
static P phase(P a,int k){return k==0?a:k==1?P{-a[1],a[0]-a[1]}:P{a[1]-a[0],-a[0]};}
static int code(int x,int y){return 7*(x+3)+y+3;}
static int absorb(int i,int a,int b){return 49*i+code(a,b);}
[[maybe_unused]] static int letter(int i){return md(i/7+i%7-6);}
static P decode(int j){return {j/7-3,j%7-3};}
static uint8_t possible[49*49*49];
static vector<T> Vplus;
static void columns(){
   vector<P> items;
   for(int i=0;i<49;i++){
      P u=decode(i);
      if(norm(u[0],u[1])<=1)items.push_back(u);
   }
   for(P a:items)for(P b:items)for(P c:items){
       int w=0;
       for(auto& d:{a,b,c})w+=md(d[0]+d[1]);
       if(w==3||!w)Vplus.push_back({a,b,c});
   }
   need(Vplus.size()==82);
   for(auto a:Vplus)for(auto b:Vplus)for(auto c:Vplus){
      int k=0;
      for(int h=0;h<3;h++){
          P p=add(add(a[h],b[h]),c[h]);
          k=absorb(k,p[0],p[1]);
      }
      possible[k]=1;
   }
}
static int nineKey(P a,P b,P c){
   int n=norm(a[0],a[1])+norm(b[0],b[1])+norm(c[0],c[1]);
   P j=add(add(by(conjg(a),b),by(conjg(b),c)),phase(by(conjg(c),a),2));
   need(abs(j[0])<=192&&abs(j[1])<=192);
   return (n*385+j[0]+192)*385+j[1]+192;
}
static uint8_t match[168*385*385];
static void nine(){
    vector<P> w;
    for(int i=-15;i<=15;i++)for(int j=-15;j<=15;j++)if(norm(i,j)<=166)w.push_back({i,j});
    for(P a:w)for(P b:w){
       int k=166-norm(a[0],a[1])-norm(b[0],b[1]);
       if(k<0)continue;
       for(P c:w)if(norm(c[0],c[1])<=k&&md(a[0]+b[0]+c[0]+a[1]+b[1]+c[1])==1)
           match[168*385*385-1-nineKey(a,b,c)]=1;
    }
}
static bool short9(const D& c,const int* v){
   T u{};int l=0;
   for(int t=0;t<3;t++){
      int a=c[2*t],b=c[2*t+1];
      for(int j=0;j<6;j++){a+=2*v[6*t+j];b+=2*v[6*t+j+18];}
      l+=norm(a,b);u[t]={a,b};
   }
   if(l<1||l>166)return false;
   return match[nineKey(u[0],u[1],u[2])];
}
