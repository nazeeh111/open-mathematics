#pragma once
// Reconstruct the slope test from integer correlations by interpolation.
// Input: nine lists of 42 fiber sums. The variable order is the order
// of the noncentral mixed positions in each list.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <iomanip>
#include <map>
#include <vector>
#include <cstdlib>
using namespace std;
using U=uint64_t;
using M=uint32_t;
int mod(int x){x%=3;return x<0?x+3:x;}
int lead(U x){return __builtin_ctzll(x);}
struct Vec {
   U p=0,n=0;
   void assign(int i,int x){assert(!at(i));if(mod(x)==1)p|=1ULL<<i; if(mod(x)==2)n|=1ULL<<i;}
   U mask()const{return p|n;}
   Vec keep(U m)const{return {p&m,n&m};}
   Vec down(int s)const{return {p>>s,n>>s};}
   int at(int i)const{return (int(p>>i)&1)-(int(n>>i)&1);}
   Vec operator-()const{return {n,p};}
   Vec operator+(Vec b)const{
       U a=~mask(),c=~b.mask();
       return {(p&c)|(a&b.p)|(n&b.n),(n&c)|(a&b.n)|(p&b.p)};
   }
   Vec operator-(Vec b)const{return *this+(-b);}
   Vec operator*(int a)const{return a==1?*this:a==-1?-*this:Vec{};}
};
[[maybe_unused]] constexpr U six=63,first=(1ULL<<18)-1,V=(1ULL<<27)-1;
Vec unit(int i){return {1ULL<<i,0};}
struct Model {
   int id,raw[6][37]{},slot[6][37]{},sgn[37]{},cut=0;
   Vec linear[54],poly[54][54],offset{};
   void input(int t){
     cin>>id;assert(t==id&&cin);
     int n=0;
     for(int h=0;h<6;++h){
        for(int i=0;i<7;++i){
           int v;cin>>v;assert(cin&&(abs(v)==1||abs(v)==3));
           int a=i<6&&abs(v)==1?n++:-1;
           if(i==6){raw[h][0]=v;slot[h][0]=-1;continue;}
           int r=(1<<i);
           for(int d=0;d<3;++d){
              for(int j:{r,37-r}){
                  assert(!raw[h][j]);
                  raw[h][j]=v;slot[h][j]=a;sgn[j]=r==j?1:-1;
              }
              r=r*10%37;
           }
        }
        if(h==2)cut=n;
     }
     assert(n==27);
   }
   // Use direct differences of three integer correlations. Phase v_j
   // at each orbit is used as a constant here to recover the highest
   // coefficients for the rotation of a general affine phase.
   Vec value(Vec x)const{
      U pos[2][9]{};
      for(int i=0;i<6;++i)for(int j=0;j<37;++j){
         int v=raw[i][j],a=slot[i][j],l=a<0?0:mod(x.at(a)+sgn[j]*x.at(a+27));
         for(int t=0;t<3;++t)if((v>0)^(abs(v)==1&&l==t))pos[i/3][i%3+3*t]|=1ULL<<j;
      }
      Vec ans;
      for(int g=0;g<18;++g){
          int d=1<<(g%6);if(g>=12)d=37-d;
          int rel[3]={};
          for(auto& a:pos)for(int j=0;j<9;++j)for(int u=0;u<3;++u){
             U b=a[(j+(g>=6)+3*u)%9];
             U mask=((b>>d)|(b<<(37-d)))&((1ULL<<37)-1);
             rel[u]+=37-2*__builtin_popcountll(a[j]^mask);
          }
          ans.assign(g,rel[1]-rel[2]);
          ans.assign(g+18,rel[1]+rel[2]);
      }
      return ans;
   }
   Vec eval(Vec v)const{
      Vec g{};
      for(U bits=v.mask();bits;bits&=bits-1){
         int x=lead(bits);
         g=g+linear[x]*v.at(x)+poly[x][x];
         for(U b=bits&(bits-1);b;b&=b-1){
            int y=lead(b);Vec t=poly[x][y];g=g+(v.at(x)==v.at(y)?t:-t);
         }
      }
      return g;
   }
   void fit(){
      offset=value({});
      Vec raw1[54]{};
      for(int i=0;i<54;++i){
         Vec a=raw1[i]=value(unit(i))-offset,b=value(-unit(i))-offset;
         linear[i]=(b-a).keep(first);
         poly[i][i]=-a-b;
         assert(!(poly[i][i].mask()&first));
         if(i<27)assert(!(linear[i].mask()&six));
         for(int j=0;j<i;++j){
            Vec q=poly[i][j]=poly[j][i]=value(unit(i)+unit(j))-offset-a-raw1[j];
            assert(!(q.mask()&first));
            if(i>=27&&j<27)assert(!(q.down(18).mask()&six));
         }
      }
      for(int i=0;i<54;++i){
         Vec t{};for(int j=0;j<54;++j)t.assign(j,(j*j+13*i+7)/(4+i));
         Vec u=(value(t)+value(-t)+offset);
         Vec q=eval(t);
         assert(!((u+q).mask()&~first));
         assert(!((value(t)-offset-q).mask()&first));
      }
   }
   U number(Vec x)const{
      U w=0;
      for(int i=0;i<27;++i)w=3*w+mod(x.at(i));
      return w;
   }
};
