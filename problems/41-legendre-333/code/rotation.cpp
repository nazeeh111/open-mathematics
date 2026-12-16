// Binary field obstruction to a rotating pair of base sequences.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
using T=array<U,3>;using W=array<U,9>;
using V=vector<U>;
using Z=array<U,2>;
static void need(bool b){if(!b){cerr<<"error\n";exit(2);}}
static constexpr U one=(U(1)<<37)-2;
static inline int size1(U x){return __builtin_popcountll(x);}
static inline U bit(int j){return U(1)<<j;}
static inline U mul(U a,U b){
    U r=0;
    while(a){
       int j=__builtin_ctzll(a);a&=a-1;
       r^=(b<<j)|(b>>(37-j));
    }
    return (r&one)^(-(r&1)&one);
}
static inline U alt(U a){
    U u=0;while(a){int k=__builtin_ctzll(a);a&=a-1;u|=bit(37-k);}
    return u;
}
static inline U sigma(U a,int h){
    U u=0;while(a){int k=__builtin_ctzll(a);a&=a-1;u|=bit(k*h%37);}
    return u;
}
static W orbit(U a,int h){
    W z;z[0]=a;for(int i=1;i<9;i++)z[i]=sigma(z[i-1],h);need(sigma(z[8],h)==a);return z;
}
static T fold(W a,int m=511){
    T t{};for(int i=0;i<9;i++)if(m>>i&1)t[i%3]^=a[i];return t;
}
static Z lin(T a,T b){
    Z out{};
    for(int i=0;i<3;i++){
       auto z=mul(alt(a[i]),b[i]);
       out[0]^=z^alt(z);
       out[1]^=mul(alt(a[i]),b[(i+1)%3])^mul(alt(b[i]),a[(i+1)%3]);
    }
    return out;
}
struct Basis{
    Z piv[80]{};
    U ids[80]{};
    V ker;
    bool reduce(Z v,U& c,bool insert){
       for(int i=0;i<2;i++)while(v[i]){
         int j=i*37+__builtin_ctzll(v[i]);
         if(!ids[j]){
            if(insert){piv[j]=v;ids[j]=c;}
            return false;
         }
         v[0]^=piv[j][0];v[1]^=piv[j][1];c^=ids[j];
       }
       if(insert)ker.push_back(c);
       return true;
    }
    void put(Z z,U a){reduce(z,a,true);}
};
static V low,high;
static void init(){
    for(int i=0,j=1;i<12;i++,j=j*2%37){
       U a=bit(j),b=bit(10*j%37),c=bit(26*j%37);
       low.push_back(a|b|c);
       high.push_back(a|b);high.push_back(a|c);
    }
    need(size1(one)==36&&mul(one,one)==one);
}
static W add9(W a,W b){for(int i=0;i<9;i++)a[i]^=b[i];return a;}
static int small[4096],con[4096];
static U toQ[4096];
using L=array<int,3>;
static int expand(int i){int h=1;while(i-->0)h=h*16%37;return h;}
static int circ(int v,int j){return ((v<<j)|(v>>(12-j)))&4095;}
static int smallcode(U x){
    int a=0;
    for(int k=0;k<12;k++){
       if(x&low[k]){need((x&low[k])==low[k]);a|=1<<k;}
    }
    return a;
}
static uint16_t tap[4096][4096];
static void maps(){
    for(int i=1;i<4096;i++){
       int k=__builtin_ctz(i);
       toQ[i]=toQ[i&(i-1)]^low[k];
       con[i]=circ(i,6);
    }
    for(int i=0;i<4096;i++){
       for(int j=1;j<4096;j++){
          if(!(j&(j-1)))tap[i][j]=smallcode(mul(toQ[i],toQ[j]));
          else tap[i][j]=tap[i][j&(j-1)]^tap[i][j&-j];
       }
       small[i]=tap[i][con[i]];
    }
}
struct Vec {
    L a;
    int mark;
};
static int cond(const L& r){
    return tap[con[r[0]]][r[1]]^tap[con[r[1]]][r[2]]^tap[con[r[2]]][r[0]];
}
static U lowtests;
static vector<pair<int,int>> bodies;
static void lows(int m,int u,int v,W e,W f){
   T E=fold(e),F=fold(f);
   L a,b,mask;
   for(int j=0;j<3;j++){
      mask[j]=((m>>j)^(m>>(j+3))^(m>>(j+6)))&1;
      a[j]=mask[j]?smallcode(F[j]):smallcode(E[j]);
      b[j]=mask[j]?smallcode(E[j]):smallcode(F[j]);
   }
   vector<Vec> G[4096];vector<Vec> H;
   for(int k=0;k<4096;k++){
      bool odd=size1(k)&1;
      int step=(odd?u:v)*4;
      L w;int tag=0;
      for(int j=0;j<3;j++){
         w[j]=circ(k,j*step%12)^(odd?a[j]:b[j]);
         tag^=small[w[j]];
      }
      if(odd)H.push_back({w,k});else G[tag].push_back({w,k});
   }
   bodies.clear();lowtests=0;
   for(auto& o:H)for(auto& j:G[4095^small[o.a[0]]^small[o.a[1]]^small[o.a[2]]]){
      L p=o.a,q=j.a;
      for(int t=0;t<3;t++)if(mask[t])swap(p[t],q[t]);
      ++lowtests;
      if(cond(p)==cond(q))bodies.emplace_back(o.mark,j.mark);
   }
}

using J=array<int,9>;
using Tag=array<int,16>;
using Key=pair<U,U>;
static U adj[37],squares;
static int A,B,mask0,signs[2][9],center[2][9];
static J alpha,beta;
static U records[8]{};
static int popmix(U x){return 2*size1(x&squares)-size1(x);}
static int form(U x){
    // Ordered differences on the nonzero 37-coordinate.
    int m=size1(x),v=0;
    U a=x;
    while(a){
        int j=__builtin_ctzll(a);a&=a-1;
        v+=size1(adj[j]&x);
    }
    return 2*v-m*(m-1);
}
static void init2(){
    for(int i=1;i<37;i++)squares|=bit(i*i%37);
    for(int i=1;i<37;i++)for(int k=1;k<37;k++)if((squares>>((i+37-k)%37))&1)adj[i]|=bit(k);
}
// pi(r) modulo 3 is given. At a mixed t the singleton row has
// prescribed exponent. The other two can occur in either order.
struct Cluster{J bits;vector<J> perms;};
using Families=vector<Cluster>;
static Families family(int u,L controls,bool left){
   map<J,vector<J>> all;
   int pos[3]={-1,-1,-1};
   for(int t=0;t<3;t++)for(int r=t;r<9;r+=3){
      int i=mask0>>r&1,j=mask0>>((r+3)%9)&1,k=mask0>>((r+6)%9)&1;
      if(i!=j&&j==k)pos[t]=r;
   }
   for(int k=0;k<216;k++){
     int code=k;J perm{};
     bool valid=true;
     for(int t=0;t<3;t++){
        int s=code%6;code/=6;
        for(int r=t;r<9;r+=3)
           perm[r]=u*t%3+3*((s/2+(s%2+1)*(r/3))%3);
        if(pos[t]>=0&&perm[pos[t]]/3!=controls[t])valid=false;
     }
     if(!valid)continue;
     J bits{};for(int i=0;i<9;i++)bits[perm[i]]=(left?alpha:beta)[i];
     all[bits].push_back(perm);
   }
   Families z;
   for(auto& e:all)z.push_back({e.first,e.second});
   return z;
}
static Tag signature(U a,const J& bits,int sign){
   Tag result{};
   for(int c=0;c<2;c++){
      int v=1<<c;
      int y[9];
      for(int i=0;i<9;i++){
         y[i]=int(a>>v&1)+int(a>>(37-v)&1);
         v=v*16%37;
      }
      int b[9]={};
      for(int i=0;i<9;i++)for(int j=0;j<9;j++)b[i]+=bits[j]*y[(i+9-j)%9];
      for(int i=1;i<9;i++)result[8*c+i-1]=sign*(b[i]-b[0]);
   }
   return result;
}
static inline U rot37(U x,int r){return ((x<<r)|(x>>(37-r)))&(one|1);}
static void exact(const W& f,const W& g,const J& p,const J& q){
   ++records[5];
   U w[2][9];
   for(int i=0;i<2;i++)for(int j=0;j<9;j++){
      bool sw=(mask0>>j&1)^i;
      w[i][j]=((sw?g[q[j]]:f[p[j]])^(signs[i][j]<0?one:0))|(center[i][j]<0);
   }
   for(int h=0;h<1;h++){
      for(int d=0;d<37;d++)if(d||h){
         int n=0;
         for(int i=0;i<2;i++)for(int j=0;j<9;j++)
            n+=size1(w[i][(j+h)%9]&rot37(w[i][j],d));
         if(n!=165)return;
      }
      ++records[6];
   }
   // For the 37-projection sum all pairs at each nonzero difference.
   for(int d=1;d<=18;d++){
      int n=0;
      for(auto& row:w)for(auto s:row)for(auto t:row)
         n+=size1(s&rot37(t,d));
      if(n!=9*165)return;
   }
   ++records[7];
   for(auto& row:w){
      for(int i=0;i<333;i++)cout<<(row[i%9]>>(i%37)&1?'-':'+');
      cout<<endl;
   }
}
static void visit(U a,U b,const Families& f,const Families& g){
   records[0]++;
   if(size1(a)!=17||size1(b)!=14)return;
   records[1]++;
   int x=popmix(a),y=popmix(b);
   if((A*x+B*y)%9)return;
   records[2]++;
   if(9*(form(a)+form(b)+x+y)!=A*x+B*y)return;
   records[3]++;
   vector<Tag> small;
   small.reserve(f.size());
   for(auto& z:f)small.push_back(signature(a,z.bits,1));
   for(auto& r:g){
      Tag s=signature(b,r.bits,-1);
      for(size_t k=0;k<small.size();k++)if(small[k]==s){
         records[4]++;
         auto F=orbit(a,16),G=orbit(b,16);
         for(auto& p:f[k].perms)for(auto& q:r.perms)exact(F,G,p,q);
      }
   }
}
static map<int,U> nums;
static U maxdim=0;
static void expand(const V& K,const Families& f,const Families& g,int x,int y){
   nums[int(K.size())]++;
   maxdim=max(maxdim,U(K.size()));
   need(K.size()<=24);
   vector<Key> steps;
   for(U a:K){
      Key z{};
      while(a){
         int j=__builtin_ctzll(a);a&=a-1;
         (j>=24?z.second:z.first)^=high[j%24];
      }
      steps.push_back(z);
   }
   U a=toQ[x],b=toQ[y];
   for(unsigned i=0;i<(1u<<K.size());i++){
       if(i){
          auto t=steps[__builtin_ctz(i)];
          a^=t.first;b^=t.second;
       }
       visit(a,b,f,g);
   }
}
static void solve(int id,int u,int v,W e,W f){
    int m=mask0;
    lows(m,u,v,e,f);
    vector<int> mixed;
    for(int t=0;t<3;t++){
       int mask=(m>>t)&73;
       if(mask&&mask!=73)mixed.push_back(t);
    }
    need(!mixed.empty());
    vector<pair<int,int>> jobs;
    for(auto [a,b]:bodies){
       bool least=true;
       for(int k=1;k<12;k++)if(make_pair(circ(a,k),circ(b,k))<make_pair(a,b))least=false;
       if(least)jobs.emplace_back(a,b);
    }
    nums.clear();fill(records,records+8,0);maxdim=0;
    int cases=0;
    if(!jobs.empty())for(int r=0;r<(mixed.size()==3?81:mixed.size()==2?9:1);r++){
       L ix{},iy{};
       int t=r;
       for(size_t j=1;j<mixed.size();j++){
          ix[mixed[j]]=t%3;t/=3;iy[mixed[j]]=t%3;t/=3;
       }
       auto left=family(u,ix,true),right=family(v,iy,false);
       need(!left.empty()&&!right.empty());
       auto columns=[&](int u,const J& p){
          vector<T> c;
          for(U z:high){
             W a=orbit(z,16),out;
             for(int j=0;j<9;j++){out[j]=a[p[j]];need(p[j]%3==(u*j)%3);}
             c.push_back(fold(out,m));
          }
          return c;
       };
       auto x=columns(u,left[0].perms[0]),y=columns(v,right[0].perms[0]);
       x.insert(x.end(),y.begin(),y.end());
       for(auto [a,b]:jobs){
          auto D=add9(orbit(toQ[a],expand(u)),orbit(toQ[b],expand(v)));
          T d=fold(add9(D,add9(e,f)));
          Basis op;
          for(int i=0;i<48;i++)op.put(lin(x[i],d),bit(i));
          expand(op.ker,left,right,a,b);
       }
       ++cases;
    }
    cout<<id<<" "<<m<<" "<<u<<" "<<v<<" "<<lowtests<<" "<<bodies.size()<<" "<<jobs.size()<<" "<<cases;
    for(U k:records)cout<<" "<<k;
    for(auto l:nums)cout<<" "<<l.first<<":"<<l.second;
    cout<<endl;
}
int main(int argc,char**argv){
    ios::sync_with_stdio(false);
    init();init2();maps();
    string s;int id=0;
    while(cin>>s &&s=="found"){
       ++id;
       int F,G;cin>>F>>G>>mask0;
       need(F==2&&G==8);
       W e,f;
       for(int j=0;j<=1;j++){
          if(j){cin>>s;need(s=="|");}
          for(int i=0;i<9;i++){
             int y;cin>>y;
             int l=mask0>>i&1;
             int tag=l^j;
             int a=abs(y)-(tag?G:F);need(abs(a)==1);
             signs[j][i]=y>0?1:-1;center[j][i]=a*signs[j][i];
             (j?f:e)[i]=a<0?one:0;
             (tag?beta:alpha)[i]=a;
          }
       }
       A=B=0;for(int i=0;i<9;i++){A+=alpha[i];B+=beta[i];}
       need(A+4*B==-9);
       int lo=argc>1?atoi(argv[1]):1,hi=argc>2?atoi(argv[2]):47;
       if(id<lo||id>hi)continue;
       for(int u:{1,2})for(int v:{1,2})solve(id,u,v,e,f);
    }
    need(id==47);
}
