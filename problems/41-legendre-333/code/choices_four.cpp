// Four changes with identical autocorrelations, and a third assignment.
#include <array>
#include <algorithm>
#include <iostream>
#include <cstdint>
#include <cstdlib>
using namespace std;
using Word=array<int,37>;
using U=uint64_t;
static Word K{};
static int cs[333];
static U tried=0,ok=0,checked=0,pass=0,hit=0;
static int sign(int j){
    return K[j]+K[37-j]+K[1+j]+K[(38-j)%37]-K[2+j]-K[(39-j)%37]-K[4+j]-K[(41-j)%37];
}
static bool valid(int a,int b){
    auto v=K;
    if(a==0){v[0]=v[1]=9;v[2]=v[4]=-9;}
    else{v[0]=9*a;v[1]=-9*a;v[2]=9*b;v[4]=-9*b;}
    int u[19]{};
    for(int j=0;j<=18;j++){
        for(int i=0;i<37;i++)u[j]+=v[i]*v[(i+j)%37];
    }
    for(int k=1;k<=18;k++){
        int64_t sum=1000000LL*u[0];
        for(int j=1;j<=18;j++)sum+=2LL*cs[(j*9*k)%333]*u[j];
        if(sum>668000000LL+36*650)return false;
    }
    return true;
}
static void visit(int j,int energy,int mass){
    if(j==17){
        ++tried;
        if(mass!=1||sign(17)||sign(18))return;
        ++ok;
        if(!valid(0,0))return;
        ++checked;
        for(int u:{-1,1})for(int v:{-1,1}){
            ++pass;
            // Crossed assignments have one positive in each of {0,1}, {2,4}.
            if(!valid(u,v))continue;
            ++hit;
            cout<<"other "<<u<<" "<<v;
            for(int x:K)cout<<" "<<x;
            cout<<endl;
        }
        return;
    }
    int a=sign(j)-K[37-j]+K[j+4];
    int lo=max(-9,-9-a),hi=min(9,9-a);
    for(int x=lo;x<=hi;x+=2){
        int y=x+a,b=energy-x*x-y*y,r=mass+x+y,sites=32-2*j;
        if(b<sites||(r-1)*(r-1)>sites*b)continue;
        K[37-j]=x;K[4+j]=y;
        visit(j+1,b,r);
    }
}
int main(){
   int n;if(!(cin>>n)||n!=25846028)return 2;
   for(int& a:cs)if(!(cin>>a))return 2;
   for(int t=-9;t<=9;t+=2){
      K[3]=t;
      visit(1,129-t*t,t);
   }
   cout<<"done "<<tried<<" "<<ok<<" "<<checked<<" "<<pass<<" "<<hit<<endl;
}
