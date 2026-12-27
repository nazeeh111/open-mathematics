// Fix a center word up to nonzero dilation. Solve the four linear and
// four quadratic equations for an arbitrary center word on the other side.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <vector>
using namespace std;
using W=array<int,9>;
using V=array<int,4>;
constexpr W S[2][2]={
 {{7,7,-11,7,-1,-1,1,-7,-1},{7,7,1,-1,-13,1,-1,1,-1}},
 {{7,7,-11,-1,-7,7,-1,1,-1},{7,1,1,7,-1,-1,1,-13,-1}}
};
int md(int a){int r=a%37;return r<0?r+37:r;}
int inv(int a){for(int i=1;i<37;++i)if(md(a*i)==1)return i;abort();}
W add(W a,W b,int m){
 for(int j=0;j<9;++j)a[j]=md(a[j]+b[j]*m);
 return a;
}
struct Test{V l{},q{};};
Test moments(W s,W c){
 Test t;
 for(int h=0;h<4;++h){
   for(int i=0;i<9;++i){
     int j=(i+h+1)%9;
     int d=c[j]-c[i];
     t.l[h]+=s[j]*s[i]*d;t.q[h]+=s[j]*s[i]*d*d;
   }
   t.l[h]=md(t.l[h]);t.q[h]=md(t.q[h]);
 }
 return t;
}
vector<W> inputs;
void assign(W x,int j,int t){
 if(j==9){inputs.push_back(x);return;}
 for(int i=0;i<=min(t+1,2);++i){
    if(i==2&&t<2)for(int z=2;z<37;++z){x[j]=z;assign(x,j+1,z);}
    else{x[j]=i==2?t:i;assign(x,j+1,max(i,t));}
 }
}
int ncolors(W v){
 int t=0;
 for(int i=0;i<9;++i)if(find(v.begin(),v.begin()+i,v[i])==v.begin()+i)++t;
 return t;
}
struct Roots{int n,x[2];};
struct Trial{
 W a,b,f[4],part[4];
 int t[4][4][4]{};
 int order;
 Roots table[37][37]{};
 int which(int h){return (h+order)%4;}
 void begin(W x,W y){
    a=x;b=y;
    // Reduce linear forms by elementary operations on coordinate columns.
    int rank=0,n=0,piv[4];
    bool busy[4]{};
    for(int z=1;z<=8;++z){
       W u{};u[z]=1;
       for(int h=0;h<rank;++h)u=add(u,part[piv[h]],-moments(b,u).l[piv[h]]);
       V e=moments(b,u).l;int p=0;while(p<4&&!e[p])++p;
       if(p==4){assert(n<4);f[n++]=u;continue;}
       assert(!busy[p]);busy[p]=true;
       part[p]=add({},u,inv(e[p]));
       for(int h=0;h<rank;++h)part[piv[h]]=add(part[piv[h]],part[p],-moments(b,part[piv[h]]).l[p]);
       piv[rank++]=p;
    }
    assert(n==4&&rank==4);
    for(int j=0;j<4;++j){
       V v{};v[j]=1;
       assert(v==moments(b,part[j]).l&&moments(b,f[j]).l==V{});
       for(int k=j;k<4;++k)for(int h=0;h<4;++h){
          int l=moments(b,f[j]).q[h];
          t[h][j][k]=j==k?l:md(moments(b,add(f[j],f[k],1)).q[h]-l-moments(b,f[k]).q[h]);
       }
    }
    order=0;while(order<4&&!t[order][3][3])++order;
    assert(order<4);
    for(int i=0;i<37;++i)for(int j=0;j<37;++j){
       int u=md(-i*j-t[order][3][3]*j*j);auto& v=table[i][u];
       assert(v.n<2);v.x[v.n++]=j;
    }
 }
 int hits=0;
 template<class Emit>
 void solve(W x,Emit emit){
    Test m=moments(a,x);W y{};
    for(int j=0;j<4;++j)y=add(y,part[j],-m.l[j]);
    Test q=moments(b,y);int constant[4],lin[4][4];
    for(int h=0;h<4;++h){
       constant[h]=md(q.q[h]+m.q[h]);
       for(int j=0;j<4;++j)lin[h][j]=md(moments(b,add(y,f[j],1)).q[h]-q.q[h]-t[h][j][j]);
    }
    int H=order,I=which(1);
    auto check=[&](int p,int r,int s,int z){
       for(int j=2;j<=3;++j){
          int h=which(j);
          int u[4]={p,r,s,z},v=constant[h];
          for(int i=0;i<4;++i){
             int c=lin[h][i];
             for(int k=i;k<4;++k)c+=t[h][i][k]*u[k];
             v+=c*u[i];
          }
          if(v%37)return;
       }
       W w=add(add(add(add(y,f[0],p),f[1],r),f[2],s),f[3],z);
       if(x==W{})for(int v:w)if(v){if(v!=1)return;break;}
       Test u=moments(b,w);
       for(int j=0;j<4;++j)assert((m.l[j]+u.l[j])%37==0&&(m.q[j]+u.q[j])%37==0);
       ++hits;emit(w);
    };
    for(int p=0;p<37;++p)for(int r=0;r<37;++r){
       int acc[2],slope[2],last[2];
       for(int j=0;j<2;++j){
          int h=j?I:H;
          acc[j]=constant[h]+p*(lin[h][0]+t[h][0][0]*p+t[h][0][1]*r)+r*(lin[h][1]+t[h][1][1]*r);
          slope[j]=lin[h][2]+t[h][0][2]*p+t[h][1][2]*r;
          last[j]=lin[h][3]+t[h][0][3]*p+t[h][1][3]*r;
       }
       for(int s=0;s<37;++s){
          const auto& v=table[(last[0]+t[H][2][3]*s)%37][(acc[0]+s*(slope[0]+t[H][2][2]*s))%37];
          for(int i=0;i<v.n;i++){
             int z=v.x[i];
             if((acc[1]+s*(slope[1]+t[I][2][2]*s)+z*(last[1]+t[I][2][3]*s+t[I][3][3]*z))%37==0)
                 check(p,r,s,z);
          }
       }
    }
 }
};
int main(int argc,char** argv){
 assert(argc==5);int k=atoi(argv[1]),side=atoi(argv[2]),l=atoi(argv[3]),r=atoi(argv[4]);
 assert(k>=0&&k<2&&side>=0&&side<2);
 assign({},1,0);assert(inputs.size()==106131);
 stable_sort(inputs.begin(),inputs.end(),[](W a,W b){return ncolors(a)<ncolors(b);});
 assert(0<=l&&l<r&&r<=int(inputs.size()));
 Trial a{};a.begin(S[k][side],S[k][!side]);
 int hist[10]{};
 for(int i=l;i<r;i++){
    W x=inputs[i];
    a.solve(x,[&](W w){
       ++hist[ncolors(w)];
       cout<<"case "<<k<<' '<<side<<' '<<i;
       for(auto y: {side?w:x,side?x:w})for(int j:y)cout<<' '<<j;
       cout<<"\n";
    });
 }
 cout<<"done "<<k<<' '<<side<<' '<<l<<' '<<r<<' '<<a.hits;
 for(int i=1;i<=9;++i)cout<<' '<<hist[i];
 cout<<"\n";cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
