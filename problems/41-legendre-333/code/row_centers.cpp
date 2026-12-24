#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Row=array<int,18>;
using Vec=array<int,12>;
static int mod(int n){return (n%37+37)%37;}
static int inv(int n){for(int i=1;i<37;i++)if(mod(n*i)==1)return i;abort();}
static void need(bool b){if(!b)abort();}
static int add9(int i,int d){return (i/9)*9+(i+9+d)%9;}
using Mat=array<array<int,16>,4>;
static vector<int> reduce(Mat& b,int m){
    vector<int> piv;
    for(int j=0;j<m;j++){
        int h=int(piv.size());
        for(int i=h;i<4;i++)if(mod(b[i][j])){
            swap(b[h],b[i]);
            int a=inv(b[h][j]);
            for(int& x:b[h])x=mod(a*x);
            for(int k=0;k<4;k++)if(k!=h){
                int t=mod(b[k][j]);
                for(int l=0;l<16;l++)b[k][l]=mod(b[k][l]-t*b[h][l]);
            }
            piv.push_back(j);break;
        }
    }
    return piv;
}
static int w,m,level,rank1;
static int values[6]={1,1,5,11,11,13};
static int assigned[6],wanted[6];
static int blocks,attempts,ok,zero;
static map<int,int> dist;
static Row x,v;
static void trial(const Row& c,const Mat& b){
    attempts++;
    int t[4]={};
    for(int i=0;i<18;i++)for(int d=1;d<=4;d++){
        int j=add9(i,d);
        t[d-1]-=x[i]*x[j]*(c[i]-c[j])*(c[i]-c[j]);
    }
    for(int& u:t)u=mod(u);
    int result[4]{};
    for(int i=3;i>=0;i--){
        for(int j=0;j<4;j++)result[i]+=b[i][m+j]*t[j];
        result[i]=mod(result[i]);
        if(i>=m&&result[i])return;
    }
    ok++;int tag=0;
    for(int i=0;i<m;i++)if(result[i])tag|=1<<i;
    if(!tag)zero++;
    dist[tag]++;
    cout<<w<<" ";
    for(int n:v)cout<<n;
    for(int n:c)cout<<" "<<n;
    for(int i=0;i<m;i++)cout<<" "<<result[i];
    cout<<"\n";
}
static void place(){
    blocks++;
    int id[12];
    fill(id,id+12,-2);
    id[v[0]]=id[6+v[9]]=-1;
    int r=0;
    for(int i=0;i<18;i++){
        int& z=id[(i<9?0:6)+v[i]];
        if(z==-2)z=r++;
    }
    Mat a{},b{};
    for(int i=0;i<18;i++){
        int s=id[(i<9?0:6)+v[i]];
        for(int d=1;d<=4;d++){
            int j=add9(i,d),k=add9(i,-d);
            if(s>=0)a[d-1][s]+=x[i]*(x[k]-x[j]);
            b[d-1][v[i]/2]+=((v[i]&1)?-1:1)*inv(x[i])*(x[k]+x[j]);
        }
    }
    for(int i=0;i<4;i++)b[i][m+i]=1;
    vector<int> pi=reduce(a,r),free;
    need(int(reduce(b,m).size())==m);
    for(int j=0;j<r;j++)if(!count(pi.begin(),pi.end(),j))free.push_back(j);
    need(free.size()<=3);
    rank1=max(rank1,int(free.size()));
    // Enumerate projective first moments. The zero tuple is treated separately.
    for(int p=0;p<int(free.size());p++){
        int cap=1;for(int i=0;i<p;i++)cap*=37;
        for(int q=0;q<cap;q++){
            Vec t{};t[free[p]]=1;
            for(int j=0,n=q;j<p;j++,n/=37)t[free[j]]=n%37;
            for(int j=0;j<int(pi.size());j++){
                int h=0;for(int u:free)h-=a[j][u]*t[u];
                t[pi[j]]=mod(h);
            }
            Row c{};
            for(int i=0;i<18;i++){
                int u=id[v[i]+(i<9?0:6)];c[i]=u<0?0:t[u];
            }
            trial(c,b);
        }
    }
}
static void assign(int i){
    if(i==18){place();return;}
    for(int j=0;j<2*m;j++)if(values[j]==abs(x[i])&&assigned[j]<wanted[j]){
        if(j==1&&!assigned[0])continue;
        v[i]=j;
        assigned[j]++;assign(i+1);assigned[j]--;
    }
}
int main(){
    for(w=0;w<6;w++){
        for(int& j:x)need(bool(cin>>j));
        level=w>=4;m=level+2;
        wanted[0]=wanted[1]=5+level;
        wanted[2]=wanted[3]=4-2*level;
        wanted[4]=wanted[5]=level;
        blocks=attempts=ok=zero=rank1=0;dist.clear();
        assign(0);
        cerr<<w<<" blocks "<<blocks<<" dim "<<rank1<<" tried "<<attempts<<" shifts "<<ok<<" S=0 "<<zero;
        for(auto [a,b]:dist)cerr<<" "<<a<<":"<<b;
        cerr<<endl;
    }
}
