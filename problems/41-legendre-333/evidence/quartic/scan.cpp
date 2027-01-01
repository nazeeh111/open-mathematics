// Two quartic character factors on the 333-cycle over the field of 1331 elements.
// Keep the complete lag table check separate from the bit operations.
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
#include <iostream>
#include <numeric>
#include <cmath>
#include <ctime>
#include <string>
#include <cstdlib>
using namespace std;
using U=uint64_t;
using V=uint16_t;
constexpr int n=333,q=1331,m=q*q,L=(m-1)/n;
using Word=array<int,n>;
using Phase=array<unsigned char,n>;
#define need(a) do{if(!(a)){cerr<<"failed line "<<__LINE__<<endl;exit(2);}}while(0)
namespace field{
V mu[q][q],pl[q][q],neg[q];
int pack(int a,int b,int c){
 return (a+1210)%11+11*((b+1210)%11)+121*((c+1210)%11);
}
int mult(int x,int y){
 int a=x%q,b=x/q,c=y%q,d=y/q;
 return pl[mu[a][c]][neg[mu[b][d]]]+q*pl[mu[a][d]][mu[b][c]];
}
int add(int x,int y){return pl[x%q][y%q]+q*pl[x/q][y/q];}
int pw(int x,int k){int a=1;for(;k;k/=2,x=mult(x,x))if(k&1)a=mult(a,x);return a;}
unsigned char chi[m];
int rep[L],points[n];
int first(int i,int mod){
 int low=mod;
 for(int j=0;j<6;j++){low=min({low,i,mod-i});i=i*11%mod;}
 return low;
}
Phase row[L];
vector<int> alphas,all;
void init(){
 for(int i=0;i<11;i++)need((i*i*i+i+4)%11);
 for(int i=0;i<q;i++){
   int a=i%11,b=i/11%11,c=i/121;
   neg[i]=pack(-a,-b,-c);
   for(int j=0;j<q;j++){
     int d=j%11,e=j/11%11,f=j/121;
     pl[i][j]=pack(a+d,b+e,c+f);
     int v=b*f+c*e,w=c*f;
     mu[i][j]=pack(a*d-4*v,a*e+b*d-v-4*w,a*f+b*e+c*d-w);
   }
 }
 int g=1349,x=1;
 need(pw(g,m-1)==1);
 for(int d:{2,3,5,7,19,37})need(pw(g,(m-1)/d)!=1);
 fill(chi,chi+m,4);
 for(int i=0;i<m-1;i++,x=mult(x,g)){
    need(chi[x]==4);chi[x]=i%4;
    if(i<L)rep[i]=x;
    if(i%L==0)points[i/L]=x;
 }
 need(x==1 && points[1]==52546);
 for(int i=0;i<L;i++){
    if(pw(rep[i],q+1)==1)continue;
    all.push_back(i);
    if(first(i,L)==i)alphas.push_back(i);
    for(int j=0;j<n;j++){
      row[i][j]=chi[add(rep[i],points[j])];
      need(row[i][j]<4);
    }
 }
 need(alphas.size()==561&&all.size()==5316);
}
}
using namespace field;
constexpr int N=6;
constexpr U tail=(U(1)<<13)-1;
struct Tag{
    U hi[N]={},lo[N]={};
    void set(int j,int k){
       hi[j/64]|=U(k>>1)<<(j%64);
       lo[j/64]|=U(k&1)<<(j%64);
    }
};
struct Bits{
    U a[N],b[N];
    inline int test(const Tag& x,const Tag& y) {
        int u=0,v=0;
        for(int w=0;w<N;w++){
            a[w]=x.hi[w]^y.hi[w]^(x.lo[w]&y.lo[w]);
            b[w]=a[w]^x.lo[w]^y.lo[w];
            u+=__builtin_popcountll(a[w]);v+=__builtin_popcountll(b[w]);
        }
        return (u==166||u==167)&&(v==166||v==167);
    }
    inline int changes(const U* x,int s){
        U start=x[0];
        int t=0;
        for(int j=0;j<5;j++)t+=__builtin_popcountll(x[j]^((x[j]>>s)|(x[j+1]<<(64-s))));
        return t+__builtin_popcountll(x[5]^(((x[5]>>s)|(start<<(13-s)))&tail));
    }
    inline bool pass(int s){return changes(a,s)+changes(b,s)==334;}
};
struct Total{
    U count[8]={},minima=333,squares=~U(0);
    int A=0,B=0,j=0;
    void direct(int alpha,int beta,int shift,int k,const Bits&bits,int pre,bool keep){
        int u=0,v=0;
        Word x,y;
        for(int i=0;i<n;i++){
            int a=row[alpha][i],b=row[beta][(k*i+shift)%n];
            int p=(a+b)%4;
            u+=(x[i]=(p<=1)?1:-1);
            v+=(y[i]=(p==0||p==3)?1:-1);
            need(x[i]==1-2*int((bits.a[i/64]>>(i%64))&1));
            need(y[i]==1-2*int((bits.b[i/64]>>(i%64))&1));
        }
        need((abs(u)==1&&abs(v)==1)==(pre>0));
        if(!pre)return;
        U errors=0,cost=0;
        for(int d=1;d<n;d++){
            int c=0;
            for(int i=0;i<n;i++)c+=x[i]*x[(i+d)%n]+y[i]*y[(i+d)%n];
            if(d<pre)need(c==-2);
            if(pre<=5&&d==pre)need(c!=-2);
            if(c!=-2)errors++;
            cost+=U((c+2)*(c+2)/16);
        }
        if(!errors){
            cout<<"solution"<<endl;
            for(auto a:x)cout<<(a*u==1?'+':'-');
            cout<<endl;
            for(auto b:y)cout<<(b*v==1?'+':'-');
            cout<<endl;exit(9);
        }
        if(keep&&cost<squares){squares=cost;minima=errors;A=alpha;B=beta;j=shift;}
    }
    void scan(int k,int lo,int hi){
        vector<Tag> list(hi-lo);
        for(int w=lo;w<hi;w++)for(int i=0;i<n;i++)list[w-lo].set(i,row[alphas[w]][i]);
        Tag sw[n];
        for(int beta:all){
            U h[2][12]={};
            for(int i=0;i<2*n;i++){
                int p=row[beta][i*k%n];
                h[0][i/64]|=U(p>>1)<<(i%64);h[1][i/64]|=U(p&1)<<(i%64);
            }
            for(int i=0;i<n;i++){
                int r=i%64;
                for(int v=0;v<2;v++)for(int w=0;w<N;w++){
                    int x=i/64+w;
                    U z=h[v][x]>>r;
                    if(r)z|=h[v][x+1]<<(64-r);
                    (v?sw[i].lo:sw[i].hi)[w]=w==5?z&tail:z;
                }
            }
            for(int w=lo;w<hi;w++){
                auto& f=list[w-lo];
                count[0]+=n;
                for(int i=0;i<n;i++){
                    Bits r;
                    int pre=0;
                    if(r.test(f,sw[i])){
                       pre=1;
                       while(pre<=5&&r.pass(pre))pre++;
                       for(int a=1;a<=pre;a++)count[a]++;
                    }
                    if(pre==6|| (beta<5 && w==lo && i%41==0)){
                        direct(alphas[w],beta,k*i%n,k,r,pre,pre==6);
                        if(pre==6)count[7]+=332;
                    }
                }
            }
        }
        need(count[0]==U(hi-lo)*all.size()*n);
        cout<<k<<" "<<lo<<" "<<hi;
        for(U a:count)cout<<" "<<a;
        cout<<" "<<minima<<" "<<squares<<" "<<A<<" "<<B<<" "<<j<<endl;
    }
};
int main(int argc,char**){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    init();
    if(argc>1){
      for(int i:all){cout<<i<<" ";for(int x:row[i])cout<<x;cout<<"\n";}return 0;
    }
    int k,lo,hi;
    while(cin>>k>>lo>>hi){
       need(k>0&&k<n&&gcd(k,n)==1&&0<=lo&&lo<hi&&hi<=561);
       Total s;s.scan(k,lo,hi);
    }
    cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
