// Heuristic search for a negative boundary correlation. Signs here are proposals only.
// Integer witnesses are checked separately. Use alternating sides and log gaps symmetric
// under inversion, then vary the individual gaps. No extremality is assumed.
#include <iostream>
#include <cmath>
#include <algorithm>
#include <array>
#include <vector>
#include <iomanip>
#include <cassert>
using namespace std;
struct Ward{
    int n,N;
    vector<double> B,P,D,A;
    Ward(int m):n(m),N(1<<n),B(N),P(N),D(N),A(N*n){}
    vector<double> points(vector<double> gaps)const{
        double u=0;
        for(int i=0;i<n-1;i++)u-=gaps[min(i,n-2-i)]*.5;
        vector<double> x;
        for(int i=0;i<n;++i){
            x.push_back((i%2?-1:1)*exp(u));
            if(i<n-1)u+=gaps[min(i,n-2-i)];
        }
        return x;
    }
    void paths(vector<double> gaps){
        auto x=points(gaps);
        double r[20][20]={};
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){
            double t=x[j]/(x[j]-x[i]);
            r[i][j]=t*t;
        }
        fill(A.begin(),A.end(),0.);
        for(int i=0;i<n;++i)A[(1<<i)*n+i]=1.;
        B[0]=1.;
        for(int m=1;m<N;m++){
            double z=0;
            for(int u=m;u;u&=(u-1)){
                int i=__builtin_ctz(u);
                double a=A[m*n+i];z+=a;
                for(int v=N-1-m;v;v&=(v-1)){
                    int j=__builtin_ctz(v);
                    A[(m|(1<<j))*n+j]+=a*r[i][j];
                }
            }
            B[m]=z;
        }
    }
    double eval(double h,bool grad){
        // Formal differentiation T dP = h P dT. Differentiate once more in h for Newton steps.
        P[0]=1.;D[0]=0.;
        for(int m=1;m<N;m++){
            double z=0,w=0;
            int l=m&-m;
            for(int v=(m-l);;v=(v-1)&(m-l)){
                int s=v|l,t=m-s;
                z+=h*B[s]*P[t];
                if(grad)w+=B[s]*(P[t]+h*D[t]);
                if(v==0)break;
                z-=B[v]*P[m-v];
                if(grad)w-=B[v]*D[m-v];
            }
            P[m]=z;D[m]=w;
        }
        return P.back();
    }
    double root(double low){
        double a=low,b=.625,h=a;
        for(int q=0;q<15;++q){
            const double y=eval(h,true),d=D.back();
            if(y<0)a=h;else b=h;
            if(d>0&&abs(y/d)<1.e-11)return h;
            double t=h-y/d;
            h=t>a&&t<b?t:.5*(a+b);
        }
        return a;
    }
    void search(){
        vector<double> best(n/2,1.);
        double val=.499;
        for(int j=0;j<=14;++j){
            double d=.4+.06*j;
            vector<double> a(n/2,d);paths(a);
            for(double h=.624;h>val-.002;h-=.004){
                double k=max(val,h);
                if(eval(k,false)<0){val=root(k);best=a;break;}
                if(k==val)break;
            }
        }
        assert(val>=.5&&val<.625);
        for(double eps=.195;eps>.00008;eps*=.536){
            for(int step=0;step<4;step++){
                bool improve=false;
                for(int j=0;j<n/2;++j){
                    for(int sign:{-1,1}){
                        auto a=best;
                        a[j]+=eps*sign;
                        if(a[j]<.06)continue;
                        paths(a);
                        if(eval(val,false)< -1.e-13){
                            auto next=root(val);
                            if(next>val+1.e-11){
                                val=next;best=a;improve=true;
                                break;
                            }
                        }
                    }
                }
                if(!improve)break;
            }
        }
        cout<<n<<","<<setprecision(12)<<val<<",";
        auto z=points(best);
        for(int j=0;j<n;++j)cout<<(j?" ":"")<<llround(z[j]*100000.);
        cout<<endl;
    }
};
int main(int argc,char** argv){
    int maxn=argc>1?stoi(argv[1]):12;
    assert(maxn<=16);
    cout<<"n,proposal,points"<<endl;
    for(int n=3;n<=maxn;++n)Ward(n).search();
}
