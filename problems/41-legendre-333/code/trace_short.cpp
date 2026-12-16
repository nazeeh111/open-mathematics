// Enumerate short Eisenstein vectors satisfying prescribed congruences.
// All bounds are integral, with outward rounding. Real square root
// provides only a seed and is corrected to integer floor.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
using Z=int64_t;
static constexpr Z S=65536;
static constexpr int n=36;
static void need(bool b){if(!b){cerr<<"trace range check failed\n";exit(2);}}
static Z floorDiv(Z a){
    return a>=0?a/S:-1-((-a-1)/S);
}
static Z root(Z x){
    need(x>=0&&x<(Z(1)<<59));
    Z t=Z(sqrt(double(x)));
    while(t*t>x)--t;
    while((t+1)*(t+1)<=x)++t;
    return t;
}
struct Walk{
 int bound;
 Z basis[n][n],h[n],mu[n][n]{},coeff[n],nodes=0,leaves=0,found=0;
 void emit(){
    ++leaves;
    Z a[n]{},norm=0;
    for(int j=0;j<n;j++)if(coeff[j])
        for(int k=0;k<n;k++)a[k]+=coeff[j]*basis[j][k];
    for(int i=0;i<n;i++)need(abs(a[i])<=10000000);
    for(int i=0;i<18;i++)norm+=a[i]*a[i]+a[i+18]*a[i+18]-a[i]*a[i+18];
    if(!norm||norm>bound)return;
    ++found;
    cout<<"v "<<norm;for(Z x:a)cout<<" "<<x;cout<<"\n";
 }
 void visit(int j,Z budget,Z err){
    if(j<0){emit();return;}
    ++nodes;
    Z z=0;
    for(int i=j+1;i<n;i++)z+=coeff[i]*mu[i][j];
    Z w=root((((budget+1)<<32)-1)/h[j])+err;
    Z a=-floorDiv(z+w),b=floorDiv(w-z);
    need(a>=-1000000&&b<=1000000);
    for(Z t=a;t<=b;t++){
        Z r=max(Z(0),abs(z+S*t)-err);
        Z charge=r*r*h[j]>>32;
        need(charge>=0&&charge<=budget);
        coeff[j]=t;
        visit(j-1,budget-charge,err+abs(t));
    }
 }
 void run(){
   need(bool(cin>>bound)&&bound>=1&&bound<=400);
   for(int j=0;j<n;j++){
      for(Z& x:basis[j])need(bool(cin>>x)&&abs(x)<=100000);
      need(bool(cin>>h[j])&&1<=h[j]&&h[j]<=1000000000);
      for(int i=0;i<j;i++)need(bool(cin>>mu[j][i])&&abs(mu[j][i])<=10000000);
   }
   visit(n-1,2*bound*S,0);
   cout<<"done "<<bound<<" "<<nodes<<" "<<leaves<<" "<<found<<endl;
 }
};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 Walk w;w.run();
 int extra;need(!(cin>>extra)&&cin.eof());
}
