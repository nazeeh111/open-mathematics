// Second Klein check. Use all four-colorings modulo common square
// decimation, without using the length-nine partner test. Use separate
// cosines in the two coordinates and a different orbit representative.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <vector>
using namespace std;
using V=int64_t;
using U=uint64_t;
constexpr int size0=1<<18, blocks=size0/64;
constexpr V scale=1000000, step=4000000000000LL, fine=25846100000000LL;
constexpr int radius=25;
constexpr V coarse=28000000000000LL;
static int C[333];
static void need(bool b){if(!b){cerr<<"alternative Klein screen failed\n";abort();}}
using Row=array<V,72>;
static Row input[18][4],base;
static Row plus0[size0]; // 144 MiB
static U mask[72][2*radius+1][blocks]; // 115 MiB
static V absolute(V x){return x<0?-x:x;}
static int cycle(int i){return (i>>2)|((i&3)<<16);}
static int root(int a,int n){int v=1;while(n-->0)v=v*a%37;return v;}
static void prepare(){
    // For h=1,2,3,4 the constant part off j=0 is -2*chi(j).
    for(int i=0;i<18;i++)for(int h=1;h<=4;h++){
        int p=4*i+h-1,d=root(2,i);
        V c[4];for(int r=0;r<4;r++)c[r]=C[((r+1)*37*h)%333];
        base[p]=scale*(scale+2*(c[0]-c[1]+c[2]-c[3]));
        for(int j=0;j<18;j++){
            V ca=C[9*((d*root(2,j))%37)]*(j%2?-1:1);
            base[p]-=4*scale*ca;
            for(int r=0;r<4;r++)input[j][r][p]=-8*ca*c[r];
        }
    }
    for(int i=0;i<size0;i++){
        for(int j=0,t=i;j<9;j++,t>>=2)
            for(int f=0;f<72;f++)plus0[i][f]+=input[2*j][t&3][f];
        for(int f=0;f<72;f++){
            V n=plus0[i][f];
            need(absolute(n)<=72*scale*scale);
            // n+q*step lies in [-coarse,coarse]. Integer ceil/floor
            // by division of nonnegative numerators.
            int lo=int((radius*step-coarse-n+step-1)/step);
            int hi=int((radius*step+coarse-n)/step);
            need(0<=lo&&lo<=hi&&hi<=2*radius);
            mask[f][lo][i>>6]^=U(1)<<(i%64);
            if(hi<2*radius)mask[f][hi+1][i>>6]^=U(1)<<(i%64);
        }
    }
    for(int f=0;f<72;f++)for(int t=1;t<=2*radius;t++)
        for(int j=0;j<blocks;j++)mask[f][t][j]^=mask[f][t-1][j];
}
static U visits,bound,retained;
static void test(int i){
    Row a=base;
    for(int t=i,j=0;j<9;j++,t>>=2)
        for(int f=0;f<72;f++)a[f]+=input[2*j+1][t&3][f];
    ++visits;
    int order[72];const U* ok[72];
    for(int j=0;j<72;j++){
        V v=a[j];
        V w=(v+(v<0?-step/2:step/2))/step;
        if(w<-radius||w>radius)return;
        ok[j]=mask[j][radius+w];
        order[j]=j;
    }
    sort(order,order+72,[&](int l,int r){return absolute(a[l])>absolute(a[r]);});
    for(int b=0;b<blocks;b++){
        U m=ok[order[0]][b]&ok[order[1]][b]&ok[order[2]][b]&ok[order[3]][b];
        for(int f=4;f<72&&m;++f)m&=ok[order[f]][b];
        while(m){
            int k=b*64+__builtin_ctzll(m);
            m&=m-1;++bound;
            bool good=true;
            for(int f=0;f<72;f++)if(absolute(a[f]+plus0[k][f])>fine){good=false;break;}
            if(good){cout<<"row "<<k<<" "<<i<<endl;++retained;}
        }
    }
}
int main(){
 int cut;need(bool(cin>>cut)&&cut==25846028);
 for(int& v:C)need(bool(cin>>v)&&abs(v)<=scale);
 prepare();
 for(int n=0;n<size0;n++){
    int m=cycle(n);
    while(m<n)m=cycle(m);
    if(n==m)test(n);
 }
 cout<<"test "<<visits<<" "<<visits*size0<<" "<<bound<<" "<<retained<<endl;
}
