// Independent solution of the arbitrary partner constraints.
// Use the last four pivot columns available and intersect conics in two variables.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <set>
#include <string>
using namespace std;
using R=array<int,9>;
using V=array<int,4>;
using Matrix=array<array<int,12>,4>;
constexpr R profiles[2][2]={
 {{7,7,-11,7,-1,-1,1,-7,-1},{7,7,1,-1,-13,1,-1,1,-1}},
 {{7,7,-11,-1,-7,7,-1,1,-1},{7,1,1,7,-1,-1,1,-13,-1}}
};
int mod(int x){int v=x%37;return v>=0?v:v+37;}
int inv(int v){for(int i=1;i<37;++i)if(mod(i*v)==1)return i;abort();}
struct Mom{V a{},b{};};
Mom eval(R w,R y){
 Mom s;
 for(int i=0;i<9;++i)for(int j=0;j<4;++j){
    int m=(i+8-j)%9,n=(i+j+1)%9;
    int t=y[i]*w[i];
    s.a[j]+=t*(w[m]-w[n]);
    s.b[j]+=t*(y[i]*(w[m]+w[n])-2*y[m]*w[m]);
 }
 for(int& g:s.a)g=mod(g);
 for(int& g:s.b)g=mod(g);
 return s;
}
using U=uint64_t;
using B=array<U,22>;
B masks[2][37][37][37];
struct Run{
 R x,y;
 Matrix A{};
 V pivot{},freepos{};
 R T[4]{};
 int Q[4][4][4]{};
 void prep(){
    for(int j=0;j<4;++j){
       for(int i=1;i<9;++i)
          A[j][i-1]=mod(y[i]*(y[(i+8-j)%9]-y[(i+j+1)%9]));
       A[j][8+j]=1;
    }
    int r=0,n=0;
    for(int j=7;j>=0;--j){
       int i=r;while(i<4&&!A[i][j])++i;
       if(i==4){assert(n<4);freepos[n++]=j+1;continue;}
       pivot[r]=j+1;swap(A[r],A[i]);
       int u=inv(A[r][j]);
       for(int& v:A[r])v=mod(v*u);
       for(int k=0;k<4;++k)if(k!=r){
          u=A[k][j];
          for(int l=0;l<12;++l)A[k][l]=mod(A[k][l]-u*A[r][l]);
       }
       ++r;
    }
    assert(n==4&&r==4);
    for(int i=0;i<4;++i){
       T[i][freepos[i]]=1;
       for(int j=0;j<4;++j)T[i][pivot[j]]=mod(-A[j][freepos[i]-1]);
       assert(eval(y,T[i]).a==V{});
    }
    // Store the symmetric bilinear form, retaining both off-diagonal terms.
    for(int h=0;h<4;++h)for(int i=0;i<4;++i)for(int j=0;j<4;++j){
       int v=0;
       for(int l=0;l<9;++l){
          int m=(l+h+1)%9;
          v+=y[l]*y[m]*(T[i][l]-T[i][m])*(T[j][l]-T[j][m]);
       }
       Q[h][i][j]=mod(v);
    }
    for(int e=0;e<2;++e){
       auto q=Q[e+2];
       for(int a=0;a<37;++a)for(int b=0;b<37;++b)
       for(int u=0;u<37;++u)for(int v=0;v<37;++v){
          int j=37*u+v;
          int c=mod(a*u+b*v+q[2][2]*u*u+2*q[2][3]*u*v+q[3][3]*v*v);
          masks[e][a][b][c][j/64]|=U(1)<<(j%64);
       }
    }
 }
 int hits=0;
 void solve(R d,int side,int i){
    auto t=eval(x,d);R p{};
    for(int r=0;r<4;++r)for(int k=0;k<4;++k)
       p[pivot[r]]=mod(p[pivot[r]]-A[r][8+k]*t.a[k]);
    auto b=eval(y,p);
    V c;int a[4][4];
    for(int h=0;h<4;++h){
       assert((t.a[h]+b.a[h])%37==0);c[h]=mod(b.b[h]+t.b[h]);
       for(int j=0;j<4;++j){
          int v=0;for(int l=0;l<9;++l){
             int m=(l+h+1)%9;
             v+=2*y[l]*y[m]*(p[l]-p[m])*(T[j][l]-T[j][m]);
          }
          a[h][j]=mod(v);
       }
    }
    for(int u=0;u<37;++u)for(int v=0;v<37;++v){
       const B* test[2];
       for(int e=0;e<2;++e){
          int h=e+2;auto q=Q[h];
          int f=mod(c[h]+u*a[h][0]+v*a[h][1]+u*u*q[0][0]+v*v*q[1][1]+2*u*v*q[0][1]);
          int s=mod(a[h][2]+2*u*q[0][2]+2*v*q[1][2]);
          int t=mod(a[h][3]+2*u*q[0][3]+2*v*q[1][3]);
          test[e]=&masks[e][s][t][mod(-f)];
       }
       for(int w=0;w<22;++w){
          U z=(*test[0])[w]&(*test[1])[w];
          while(z){
             int j=w*64+__builtin_ctzll(z);z&=z-1;
             int g[4]={u,v,j/37,j%37};bool good=true;
             for(int h=0;h<2;++h){
                int s=c[h];
                for(int l=0;l<4;++l){
                   s+=a[h][l]*g[l];
                   for(int r=0;r<4;++r)s+=Q[h][l][r]*g[l]*g[r];
                }
                if(s%37){good=false;break;}
             }
             if(!good)continue;
             R other=p;
             for(int l=0;l<4;++l)for(int m=1;m<9;++m)other[m]=mod(other[m]+T[l][m]*g[l]);
             if(d==R{}){
                auto it=find_if(other.begin(),other.end(),[](int x){return x!=0;});
                if(it!=other.end()&&*it!=1)continue;
             }
             ++hits;
             cout<<"row "<<i;
             for(auto t:{side?other:d,side?d:other})for(int z:t)cout<<' '<<z;
             cout<<'\n';
          }
       }
    }
 }
};
int main(int argc,char**argv){
 assert(argc==5);
 int k=atoi(argv[1]),s=atoi(argv[2]),start=atoi(argv[3]),end=atoi(argv[4]);
 set<R> words;
 for(int t=0;t<6561;++t){
    R f{};int x=t;
    for(int i=1;i<9;++i){f[i]=x%3;x/=3;}
    if(find(f.begin(),f.end(),2)<find(f.begin(),f.end(),1))continue;
    for(int w=2;w<37;++w){
       R b=f;for(int& j:b)if(j==2)j=w;
       words.insert(b);
       if(f==b&&find(f.begin(),f.end(),2)==f.end())break;
    }
 }
 assert(words.size()==106131&&start>=0&&start<end&&end<=int(words.size()));
 Run h{};h.x=profiles[k][s];h.y=profiles[k][!s];h.prep();
 int i=-1;
 for(auto x:words)if(++i>=start&&i<end)h.solve(x,s,i);
 cout<<"done "<<k<<' '<<s<<' '<<start<<' '<<end<<' '<<h.hits<<"\n";
 cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
