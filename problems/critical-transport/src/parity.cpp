// Magnet check. Connectivity is deliberately discarded. Each cut edge is a
// parity bit, and an occupied vertex contributes 1/sqrt(3) regardless of pairing.
#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
int main(){
    ios::sync_with_stdio(false);
    int W,H,a,b,n,w,s,mode;
    while(cin>>W>>H>>a>>b>>n>>w>>s>>mode){
        const int m=(W+1)/2,N=1<<m;
        if(W%2!=1||H%2||a%2!=1||b%2!=1||n!=0||w!=0||m>20) throw runtime_error("unexpected task");
        vector<double> v(N),u(N);
        const double t=1/sqrt(3.);
        v[0]=v[1<<((a+1)/2)]=1.;
        for(int y=0;y<H;++y){
            int l,r;
            if(!(cin>>l>>r))return 2;
            auto single=[&](int p,int x){
                for(int i=0;i<N;i++)if(i&(1<<p))v[i]*=l<=x&&x<r?t:0.;
            };
            if(y%2)single(0,0);
            for(int p=0;p<m-1;p++){
                int x=2*p+y%2;
                bool first=l<=x&&x<r,second=l<=x+1&&x+1<r;
                int toggle=3<<p;
                for(int i=0;i<N;i++){
                    bool h=i&(1<<p),d=i&(2<<p);
                    u[i]=((!first&&h)||(!second&&d))?0.:v[i]*(h?t:1.)*(d?t:1.);
                    if(first&&second)u[i]+=v[i^toggle]*t*t;
                }
                u.swap(v);
            }
            if(y%2){
                for(int i=0;i<N/2;i++){u[2*i]=v[i];u[2*i+1]=0.;}
                u.swap(v);
            }else single(m-1,W-1);
        }
        cout<<setprecision(17)<<v[1<<((b+1)/2)]/t/v[0]<<endl;
    }
    if(!cin.eof())return 3;
}
