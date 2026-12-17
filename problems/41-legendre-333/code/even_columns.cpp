// Even triples. Recover their column types by squaring a single ternary vector.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using T=array<int,3>;
using A=array<T,37>;
static void require(bool b){if(!b)exit(2);}
static int mod(int z){return (z%3+3)%3;}
static T shape[]={{-5,-3,9},{-13,5,9},{-13,7,7}};
static int tar[3][7]={{0,0,0,0,0,0,43},{12,-3,-6,12,-3,-6,67},{6,3,-3,6,3,-3,28}};
static int star[37],idx[37],rep[18];
static int index0,changes;
static A v;
static vector<T> cells[2][3][3];
static U stat[8];static int small[37];
static int budget(T h){return (3*(h[0]*h[0]+h[1]*h[1]+h[2]*h[2])-(h[0]+h[1]+h[2])*(h[0]+h[1]+h[2]))/8;}
static void check(){
   stat[4]++;
   for(int t=0;t<3;t++){
     int s=0;
     for(const T& c:v)s+=c[t];
     if(s!=shape[index0][t])return;
   }
   stat[5]++;
   for(int d=0;d<=18;d++){
      int q=0;
      for(int j=0;j<37;j++){
          auto x=v[j],y=v[(j+d)%37];
          for(int i=0;i<3;i++)q+=x[i]*(y[i]-y[(i+1)%3]);
      }
      if(q!=4*tar[index0][idx[d]%6+6*(d==0)])return;
   }
   stat[6]++;
   bool fixed=true;for(int i=1;i<37;i++)if(v[i]!=v[10*i%37])fixed=false;
   stat[7]+=!fixed;
   cout<<"row "<<index0<<" "<<fixed<<" ";
   for(auto c:v)for(int h:c)cout<<(h+3)/2;
   cout<<"\n";
}
static int variable[6];
static void restore(int u){
    if(u==0){check();return;}
    int i=variable[u-1];
    for(auto w:cells[star[i]<0][0][mod(-star[i])]){
        v[i]=v[37-i]=w;
        restore(u-1);
    }
}
static inline int diff(U a,U b,int d){
    U s=(a>>d)|(a<<(37-d)),t=(b>>d)|(b<<(37-d));
    return __builtin_popcountll((s&a)|(t&b))-__builtin_popcountll((s&b)|(t&a));
}
static void examine(U a,U b){
    stat[0]++;
    if(mod(__builtin_popcountll(a|b)+(1-16*tar[index0][6])/3-2*v[0][0]))return;
    stat[1]++;
    {
       U key=0;
       for(int i=0;i<18;i++)key|=U(small[rep[i]])<<(2*i);
       for(int h:{12,24})if((((key<<h)|(key>>(36-h)))&((U(1)<<36)-1))<key)return;
    }
    stat[2]++;
    int used=0;
    for(int j=1;j<=18;j++){
        int z=mod(2*(diff(a,b,j)-16*tar[index0][idx[j]%6]/3));
        const auto& c=cells[star[j]<0][small[j]][z];
        if(c.empty())return;
        if(c.size()==1)v[j]=v[37-j]=c[0];
        else{
            if(used==changes)return;
            require(c.size()==3&&z==mod(-star[j])&&used<6);
            variable[used++]=j;
        }
    }
    if(used!=changes)return;
    stat[3]++;
    restore(used);
}
static void dfs(int j,int k,U a,U b){
    if(k<0||j+k>19)return;
    if(j==19){examine(a,b);return;}
    small[j]=0;dfs(j+1,k,a,b);
    if(k){
       U t=(U(1)<<j)|(U(1)<<(37-j));
       small[j]=1;dfs(j+1,k-1,a|t,b);
       small[j]=2;dfs(j+1,k-1,a,b|t);
    }
}
int main(int argc,char**argv){
    require(argc==2);index0=atoi(argv[1]);require(index0>=0&&index0<3);
    auto s=shape[index0];
    for(int i=0,j=1;i<36;i++,j=j*2%37){idx[j]=i;if(i<18)rep[i]=min(j,37-j);star[j]=i%2?-1:1;}
    vector<T> centers;
    for(int i=-3;i<=3;i+=2)for(int j=-3;j<=3;j+=2)for(int k=-3;k<=3;k+=2){
        int x=i+j+k;T c={i,j,k};
        if(x==1&&(s[0]-i)%4==0&&(s[1]-j)%4==0&&(s[2]-k)%4==0)centers.push_back(c);
        if(abs(x)==3)cells[x<0][mod(j-k)][mod(i-x/3)].push_back(c);
    }
    for(auto c:centers){
        int m=tar[index0][6]-budget(c);
        if(m<0||m%6)continue;
        v[0]=c;int e=mod(c[1]-c[2]);
        for(changes=0;changes<=m/18;changes++)dfs(1,m/6-3*changes,e==1,e==2);
        cout<<"center "<<index0<<" "<<c[0]<<" "<<c[1]<<" "<<c[2];
        for(auto x:stat)cout<<" "<<x;
        cout<<endl;fill(stat,stat+8,0);
    }
    return 0;
}
