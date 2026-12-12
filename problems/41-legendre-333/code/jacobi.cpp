// An arithmetic certificate at 5477 for Jacobi sums at six split primes.
// No large number-field arithmetic is needed.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Z=int64_t;
constexpr int coeff[18]={23603,8259,2537,57267,13211,26066,51738,18006,
              61458,52658,43997,34288,39536,40039,16969,37343,9096,-11781};
constexpr int primes[]={149,3701,14653,291043,16295023,33821257};
void require_test(bool b){
    if(!b){cerr<<"Jacobi certificate rejected\n"; exit(1);}
}
Z power(Z x,Z n,Z p){
    Z r=1;
    while(n){if(n%2)r=r*x%p;x=x*x%p;n/=2;}
    return r;
}
bool prime(int p){
    for(int j=2;j*j<=p;++j) if(p%j==0)return false;
    return p>=2;
}
int main(){
    constexpr int q=5477;
    require_test(prime(q)&&q-1==37*148);
    const Z z=power(2,148,q);
    require_test(z==4191&&power(z,37,q)==1);
    for(int i=1;i<=18;++i) {
        int t=0;
        for(int j=1;j<=18;++j)t+=coeff[j-1]*(i*j%37<=18?1:-1);
        require_test(t==(i==1?524290:0));
        require_test((coeff[i-1]+3*power(i,31,37))%37==0);
    }
    require_test(524290%37==0);
    for(int p:primes) {
        require_test(prime(p)&&p%37==1);
        Z g=2;
        vector<int> fac;
        int x=p-1;
        for(int d=2;d<=x;++d)if(x%d==0){
            fac.push_back(d);
            while(x%d==0)x/=d;
        }
        while(any_of(fac.begin(),fac.end(),[p,g](int d){return power(g,(p-1)/d,p)==1;}))++g;
        // e(g^j)=j mod 37, with all products computed in 64 bits.
        vector<unsigned char> e(p);
        Z t=1;
        for(int j=0;j<p-1;++j){e[t]=j%37;t=t*g%p;}
        require_test(t==1);
        int hist[37]={};
        for(int k=2;k<p;++k)++hist[(e[k]+e[p+1-k])%37];
        Z at[37]={};
        for(int i=1;i<=36;++i) {
            for(int j=0;j<37;++j)at[i]=(at[i]+hist[j]*power(z,i*j,q))%q;
            if(i>=19)require_test(at[i]*at[37-i]%q==p%q);
        }
        int logval=-1;
        for(int i=1;i<=36;++i) {
            int inv=int(power(i,35,37));
            Z u=1;
            for(int j=1;j<=18;++j){
                int k=inv*j%37;
                Z b=at[k]*power(at[37-k],q-2,q)%q;
                u=u*power(b,(coeff[j-1]%(q-1)+q-1)%(q-1),q)%q;
            }
            u=power(u,148,q);
            if(i==1)for(int j=0;j<37;++j)if(power(z,j,q)==u)logval=j;
            require_test(logval>0&&u==power(z,logval*power(i,31,37),q));
        }
        cout<<"prime "<<p<<" generator "<<g<<" log "<<logval<<"\n";
    }
    // For each h^k=16^k reduce the weights modulo 37.
    require_test(power(16,31,37)==9&&power(9,3,37)!=1&&power(9,9,37)==1);
    int cnt=0;
    for(int mask=0;mask<512;++mask){
        int s=0;
        for(int j=0;j<9;++j) s+=((mask>>j)&1)*int(power(9,j,37));
        require_test((s%37==0)==(mask%73==0));
        cnt+=s%37==0;
    }
    cout<<"allowed masks "<<cnt<<" of 512, all periodic modulo three\n";
}
