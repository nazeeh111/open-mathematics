// Independent mean-spherical magnet. Build the actual interaction kernel from
// signed displacements, then sum every finite periodic Fourier mode.
#include <iostream>
#include <algorithm>
#include <cmath>
#include <map>
#include <vector>
#include <array>
#include <cassert>
#include <iomanip>
using namespace std;
struct Jump{int a,u,b,v;double rate;};
struct Medium{
    int d,L;char rule;
    vector<double> eigen;
    double scale,delta;
    Medium(int dim,int side,char r):d(dim),L(side),rule(r) {
        assert(3<=d && d<=5 && L>=6 && (rule=='A'||rule=='B'||rule=='C'));
        int N=1;
        vector<Jump> jumps;
        for(int i=0;i<d;i++){
            N*=L;
            for(int u:{-1,1}){
                jumps.push_back({i,u,0,0,rule=='A'?1.:.5});
                if(rule=='B')jumps.push_back({i,2*u,0,0,.125});
                if(rule=='C')for(int j=i+1;j<d;j++)for(int v:{-1,1})
                    jumps.push_back({i,u,j,v,1./(4*(d-1))});
            }
        }
        scale=d==3?L*L:d==4?L*L*sqrt(log(L)):pow(L,2.5);
        delta=scale/N;
        vector<double> cs(4*L+1);
        for(int k=-2*L;k<=2*L;k++)
            cs[2*L+k]=1.-cos(2*acos(-1.)*k/L);
        eigen.reserve(N);
        for(int i=0;i<N;i++){
            int p[5]={},y=i;
            for(int j=0;j<d;j++){p[j]=y%L;y/=L;}
            double sum=0.;
            for(auto v:jumps)sum+=v.rate*cs[2*L+v.u*p[v.a]+v.v*p[v.b]];
            if(i) assert(sum>0.);
            eigen.push_back(sum);
        }
        assert(eigen.front()==0.);
    }
    void solve(double W,double a,double b) const {
        double T=1./(W+a*delta),field=sqrt(T*delta)*b/scale;
        auto residual=[&](double z){
            double mass=z/scale;
            // Small blocks summed in double, totals in extended precision where available.
            long double tr=0.,sq=0.;double ctr=0.,csq=0.;
            for(size_t p=0;p<eigen.size();p+=256){
                double f=0.,g=0.;
                for(size_t i=p;i<min(eigen.size(),p+256);i++){
                    double v=1./(eigen[i]+mass);
                    f+=v;g+=v*v;
                }
                long double t=tr+(f-ctr),s=sq+(g-csq);
                ctr=(t-tr)-(f-ctr);csq=(s-sq)-(g-csq);
                tr=t;sq=s;
            }
            double m=field/mass;
            double value=(T*tr/eigen.size()+m*m-1)/(T*delta);
            double slope=(-T*sq/eigen.size()/scale-2*m*m/z)/(T*delta);
            return make_pair(value,slope);
        };
        double left=.0001,right=500,z=8.;
        assert(residual(left).first>0 && residual(right).first<0);
        int j=0;double rr=1.;
        for(;j<50;j++){
            auto [f,g]=residual(z);
            assert(g<0);rr=f;
            if(abs(f)<1.e-11)break;
            if(f>0)left=z;else right=z;
            double y=z-f/g;
            z=(y>left && y<right)?y:(left+right)*.5;
        }
        assert(j<50 && z>0);
        double m=field*scale/z;
        cout<<d<<','<<L<<','<<rule<<','<<a<<','<<b<<','<<T<<','<<field<<','<<z<<','<<m/sqrt(T*delta)<<','<<rr<<','<<j<<endl;
    }
};
int main(){
    cout<<setprecision(17)<<"d,L,rule,a,b,T,field,z,scaled_mean,residual,iterations"<<endl;
    int d,L,n;char rule;
    while(cin>>d>>L>>rule>>n){
        Medium M(d,L,rule);
        double W,a,b;
        for(int j=0;j<n;j++){
            if(!(cin>>W>>a>>b))return 1;
            M.solve(W,a,b);
        }
    }
}
