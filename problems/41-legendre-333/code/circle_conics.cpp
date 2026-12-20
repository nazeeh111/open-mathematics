// Quadratic characters on the unit circle of F_(11^3). Each job
// screens a range of orbits and gives the complete list of survivors.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using I=int64_t;
constexpr int p=1331,n=333,batch=1344;
static void require(bool test){if(!test){cerr<<"invalid circle test input\n";exit(3);}}
using Word=array<int,n>;
using Nine=array<int,9>;
using Triple=array<int,3>;
using Complex=array<int,2>;
static int red(int a){return (a%11+11)%11;}
static int encode(int x,int y,int z){return red(x)+11*red(y)+121*red(z);}
static Triple decode(int a){return {a%11,(a/11)%11,a/121};}
static int add0(int x,int y){
    auto a=decode(x),b=decode(y);
    return encode(a[0]+b[0],a[1]+b[1],a[2]+b[2]);
}
static int neg0(int x){auto a=decode(x);return encode(-a[0],-a[1],-a[2]);}
static int mul0(int x,int y){
    auto [a,b,c]=decode(x);auto [d,e,f]=decode(y);
    int u=b*f+c*e,v=c*f;
    return encode(a*d-4*u,a*e+b*d-u-4*v,a*f+b*e+c*d-v);
}
static int raise(int k,int exponent){
    int a=1;while(exponent){if(exponent&1)a=mul0(a,k);k=mul0(k,k);exponent>>=1;}
    return a;
}
static Complex times(Complex x,Complex y){
    auto [a,b]=x;auto [c,d]=y;
    return {add0(mul0(a,c),neg0(mul0(b,d))),add0(mul0(a,d),mul0(b,c))};
}
static int neg[p],frobenius[p],from[3][n],real0[p][n],imag0[p][n];
static uint16_t sum0[p][p];
alignas(64) static int8_t chi[p][batch];
static int co[n][n],si[n][n];
static bool small[17][17][17];
static Word powers;
static const int totals[][3]={
   {-1,-1,3},{-11,-5,17},{-5,3,3},{-15,3,13},{-5,1,5},{-13,-1,15},
   {-5,-1,7},{-15,5,11},{-5,-3,9},{-9,-5,15},{-5,-5,11},{-13,5,9},
   {-7,-3,11},{-13,7,7},{-9,-1,11},{-11,1,11},{-7,-5,13}
};
static void init(){
    int c;require(bool(cin>>c)&&c==25846028);
    for(int& x:powers)require(bool(cin>>x)&&abs(x)<=1000000);
    for(int k=1;k<=166;k++)for(int j=0;j<n;j++){
        co[k][j]=powers[j*k%n];si[k][j]=powers[(j*k+111)%n];
    }
    for(auto& t:totals){
        int a[3]={t[0],t[1],t[2]};
        do{small[(a[0]+15)/2][(a[1]+15)/2][(a[2]+15)/2]=true;}while(next_permutation(a,a+3));
    }
    int k[p]{};
    for(int i=0;i<p;i++){
        neg[i]=neg0(i);frobenius[i]=raise(i,11);
        int z=raise(i,(p-1)/2);
        require(!i||z==1||z==10);
        k[i]=z==10?-1:z;
    }
    for(int i=0;i<p;i++)for(int j=0;j<p;j++){
        sum0[i][j]=add0(i,j);chi[i][j]=int8_t(k[sum0[i][j]]);
    }
    Complex w{665,694},point{1,0};
    for(int j=0;j<n;j++){
        auto [a,b]=point;
        require(!j||point!=Complex{1,0});
        require(add0(mul0(a,a),mul0(b,b))==1);
        from[0][j]=a;from[1][j]=neg[b];from[2][j]=add0(a,neg[b]);
        auto [x,y]=times(point,point);
        for(int i=0;i<p;i++){real0[i][j]=mul0(i,x);imag0[i][j]=mul0(i,neg[y]);}
        point=times(point,w);
    }
    require(point==Complex{1,0});
}
static I counts[10]{},hits[167]{};
static int a,b,c;
static bool check9(const Nine& sx){
    int e=0;for(int u:sx){
        if(u< -21||u>21)return false;
        e+=u*u;
    }
    return e<=585;
}
static inline bool short3(int z){return z>=-15&&z<=17;}
static void evaluate(const int* x,int cc,const int* zeros,int z,int trial,int sg){
    Word t;
    for(int i=0;i<n;i++)t[i]=sg*chi[x[i]][cc];
    for(int i=0;i<z;i++)t[zeros[i]]=sg*(1-2*((trial>>i)&1));
    Nine sx{};
    int set[333],total=0;
    for(int j=0;j<n;j++){
        sx[j%9]+=t[j];
        if(t[j]<0)set[total++]=j;
    }
    require(total==166);
    if(!check9(sx))return;
    ++counts[8];
    // Primitive characters first, then the remaining nonprincipal ones.
    for(int h=0;h<2;h++)for(int l=1;l<=166;l++){
        if((l%3==0||l%37==0)!=h)continue;
        int u=0,v=0;
        for(int k=0;k<166;k++){u+=co[l][set[k]];v+=si[l][set[k]];}
        if(4*(I(u)*u+I(u)*v+I(v)*v)>3*I(12924000)*12924000){
            ++hits[l];return;
        }
    }
    ++counts[9];
    cout<<"sign "<<a<<" "<<b<<" "<<c<<" "<<cc<<" "<<trial<<" "<<sg<<" ";
    for(int j:t)cout<<(j==-1?'-':'+');
    cout<<"\n";
}
static void events(){
    int x[n],pos[p][4],num[p]{};
    alignas(64) int8_t s[3][batch]{};
    for(int i=0;i<n;i++){
        int r=sum0[from[a][i]][sum0[real0[b][i]][imag0[c][i]]];
        x[i]=r;
        int zero=neg[r];require(num[zero]<4);pos[zero][num[zero]++]=i;
        auto* d=s[i%3];auto* src=chi[r];
        for(int j=0;j<batch;j++)d[j]+=src[j];
    }
    ++counts[0];
    for(int j=0;j<p;j++){
        int m=num[j];++counts[1+m];
        int tot=s[0][j]+s[1][j]+s[2][j];
        if(abs(tot)>m+1)continue;
        for(int k=0;k<(1<<m);k++){
            int sign=tot+m-2*__builtin_popcount(k);
            if(abs(sign)!=1)continue;
            ++counts[6];
            int f[3]={s[0][j],s[1][j],s[2][j]};
            for(int i=0;i<m;i++)f[pos[j][i]%3]+=1-2*(k>>i&1);
            int g=sign*f[0],h=sign*f[1],r=sign*f[2];
            if(!short3(g)||!short3(h)||!short3(r)||!small[(g+15)/2][(h+15)/2][(r+15)/2])continue;
            ++counts[7];evaluate(x,j,pos[j],m,k,sign);
        }
    }
}
static int nextb(int state){
    int u=state/p,v=state%p;
    if(a==2)return frobenius[frobenius[u]]*p+frobenius[frobenius[v]];
    if(a==1)return neg[frobenius[u]]*p+frobenius[v];
    return frobenius[u]*p+neg[frobenius[v]];
}
int main(int argc,char** argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    if(argc==2){
        require(string(argv[1])=="control");init();
        int x[n],zeros[4]={0,1,2,3};string row;
        while(cin>>row){
            require(row.size()==n);
            int t=0;
            for(int i=0;i<n;i++){
                require(row[i]=='-'||row[i]=='+');
                x[i]=row[i]=='-'?10:1;
                if(i<4&&x[i]==10)t|=1<<i;
            }
            evaluate(x,0,zeros,4,t,1);
        }
        return 0;
    }
    require(argc==4);a=atoi(argv[1]);int lo=atoi(argv[2]),hi=atoi(argv[3]);
    require(0<=a&&a<3&&lo>=0&&lo<hi&&hi<=p);
    auto start=clock();init();
    I seen=0;
    for(b=lo;b<hi;b++)for(c=0;c<p;c++){
        int index=b*p+c,smallest=index,length=0;
        for(int k=index;;){
            k=nextb(k);smallest=min(smallest,k);
            require(++length<=6);if(k==index)break;
        }
        if(index==smallest){seen+=length;events();}
    }
    cout<<"tested "<<a<<" "<<lo<<" "<<hi<<" "<<seen;
    for(auto v:counts)cout<<" "<<v;
    cout<<"\n";
    for(int j=1;j<=166;j++)cout<<hits[j]<<(j==166?'\n':' ');
    cerr<<(clock()-start)*1.0/CLOCKS_PER_SEC<<endl;
}
