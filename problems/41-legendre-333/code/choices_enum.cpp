// Enumerate a necessary interval at each coordinate of a Gram decomposition.
// Projected norms are rounded down, and inner products are enclosed.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
using Z=int64_t;
using U=uint64_t;
using Four=array<Z,4>;
static void check(bool v){if(!v){cerr<<"bound error\n";exit(2);}}
static constexpr Z Q=65536,p=255297337;
static int d,serial,num;
static Z h[37],mu[37][37],coord[37];
static Four pieces[37];
static U calls,leaves,passes;
static void leaf(const Four& t){
    ++leaves;
    Z y=(t[0]%p)*(t[1]%p)+(t[2]%p)*(t[3]%p);
    if((y-668)%p)return;
    cout<<"hit "<<serial<<" "<<num;
    for(int j=0;j<d;j++)cout<<" "<<coord[j];
    cout<<"\n";++passes;
}
static void visit(int j,Z budget,Z noise,const Four& a,const Z* v){
    if(j<0){leaf(a);return;}
    ++calls;
    Z w=v[j],center=-w/(2*Q);
    // C++ division truncates toward zero. The lower starting point
    // must be floor(-w/(2Q)), even when -w is negative.
    if(w+2*Q*center>0)--center;
    check(w+2*Q*center<=0&&w+2*Q*(center+1)>0);
    for(int dir:{-1,1}){
        for(Z n=center+(dir==1);;n+=dir){
           check(n>=-1000000&&n<=1000000);
           Z b=max(Z(0),abs(w+2*Q*n)-noise);
           // The caps on n and mu, checked on input, keep b and all partial
           // numerators in range. Use a wide product before shifting.
           __int128_t cost=(__int128_t(b)*b*h[j])>>32;
           if(cost>budget)break;
           coord[j]=n;
           Z z[37];Four t;
           for(int i=0;i<j;i++)z[i]=v[i]+n*mu[j][i];
           for(int i=0;i<4;i++)t[i]=a[i]+n*pieces[j][i];
           visit(j-1,budget-Z(cost),noise+abs(n),t,z);
        }
    }
}
static void four(Four& a){for(auto& x:a)check(bool(cin>>x)&&x>=0&&x<p);}
int main(){
   ios::sync_with_stdio(false);cin.tie(nullptr);
   int n;check(bool(cin>>n)&&n>=0);
   for(int l=0;l<n;l++){
       int numcases;
       check(bool(cin>>serial>>d>>numcases)&&0<d&&d<=36&&numcases>=0&&numcases<=4);
       for(int j=0;j<d;j++){
           four(pieces[j]);
           check(bool(cin>>h[j])&&h[j]>=1&&h[j]<=100000000);
           for(int k=0;k<j;k++)check(bool(cin>>mu[j][k])&&abs(mu[j][k])<=10000000);
       }
       for(int r=0;r<numcases;r++){
           int budget;
           Four x{};Z v[37]{};
           check(bool(cin>>num>>budget)&&0<=num&&num<4&&budget>=0&&budget<=650*Q);
           four(x);
           for(int j=0;j<d;j++)check(bool(cin>>v[j])&&abs(v[j])<=100000000);
           calls=leaves=passes=0;
           visit(d-1,budget,1,x,v);
           cout<<"test "<<serial<<" "<<num<<" "<<calls<<" "<<leaves<<" "<<passes<<"\n";
       }
   }
   int extra;check(!(cin>>extra)&&cin.eof());
}
