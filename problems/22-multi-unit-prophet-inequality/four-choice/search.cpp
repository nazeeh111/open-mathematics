// Offline search and integer replay. Compile: c++ -O3 -std=c++17 search.cpp -o search
#include "proof.hpp"
#include <array>
#include <cmath>
#include <fstream>
#include <iostream>
#include <iomanip>
#include <numeric>
#include <chrono>
#include <limits>
namespace adjacent {
using V=vector<double>;
using I=vector<int>;
// Return F_beta(k,m)(x/m) near the origin by integrating the
// finite density series. The first moment uses k=5.
double core(double x,double m,int k){
    double u=1./k,s=u;
    for(int i=1;i<=14;++i) {
        u*= -x*(1-i/m)*(k+i-1)/(i*(k+i));
        s+=u;
    }
    double a=(1+1/m)*(1+2/m)*x*x*x*.5;
    a*=x*(1+3/m)/3;
    if(k==5)a*=x*(1+4/m)/4;
    return s*a;
}
double inverse(double s,double m,double start){
    require(s>0&&s<1,"beta probability");
    double u=1/m,g=(1+u)*.5,v=g*(1+2*u)/3,c=v*(1+3*u);
    double y=-std::log1p(-s);
    double x=start;
    if(x<=0||x>=m)x=std::min(.98*m,y+std::sqrt(std::sqrt(4*y/c))+.25*y);
    for(int j=0;j<20;++j){
        double z=c*x*x*x,logder;
        double step;
        if(x<.25) {
            step=(core(x,m,4)-s)/(z*std::exp((m-1)*std::log1p(-x*u)));
            logder=3/x-(m-1)/(m-x);
        } else {
            double ax=x+g*x*x+v*x*x*x;
            step=(-m*std::log1p(-x*u)-std::log1p(ax)-y)*(1-x*u)*(1+ax)/z;
            logder=3/x+1/(m-x)-(1+2*g*x+3*v*x*x)/(1+ax);
        }
        if(std::abs(step)<x*1e-14)break;
        double den=1-.5*step*logder;
        double xn=x-step/(den>.4?den:1);
        if(xn<=0)xn=.5*x;
        if(xn>=m)xn=.5*(m+x);
        x=xn;
    }
    return x;
}
#include "series.hpp"
V read_table(const std::string& path) {
    std::ifstream in(path);
    require(bool(in),"cannot open seed table");
    int k,n,g,m;
    in>>k>>n>>g>>m;
    require(k==4&&g==90&&m==2071,"seed size");
    V out(m);
    for(double &x:out){in>>x;require(bool(in),"rate table");}
    return out;
}
V init(int n,const V& H){
    int m=n-4;
    V d(4*m);
    I hull;
    for(int i=0;i<int(H.size());++i){
        while(hull.size()>1) {
            int r=hull.back(),l=hull[hull.size()-2];
            if((H[r]-H[l])*(i-r)>(H[i]-H[r])*(r-l))break;
            hull.pop_back();
        }
        hull.push_back(i);
    }
    auto call=[&](double price,int& i){
        while(i && (H[hull[i]]-H[hull[i-1]])*90<=price*(hull[i]-hull[i-1]))--i;
        int k=hull[i];
        return H[k]-price*k/90.;
    };
    int j=hull.size()-1,l=j,f=j,t=j;
    double a=0,b=0,c=0,e=0;
    for(int i=0;i<n-1;++i){
        double da=call(a,j),db=call(b-a,l),dc=call(c-b,f),de=call(e-c,t);
        a+=da/n;b+=db/n;c+=dc/n;e+=de/n;
        if(i<m)d[i]=a;
        if(i && i<=m)d[m+i-1]=b-a;
        if(i>=2&&i<=m+1)d[2*m+i-2]=c-b;
        if(i>=3)d[3*m+i-3]=e-c;
    }
    return d;
}
double visits(const V& q,V& w){
    double a=0,b=0,c=0,d=1;
    int m=q.size()/4;
    for(int i=m-1;i>=0;--i){
        w[3*m+i]=d;
        a+=d*q[3*m+i]; d*=1-q[3*m+i];
        w[2*m+i]=a;
        b+=a*q[2*m+i]; a*=1-q[2*m+i];
        w[m+i]=b;
        c+=b*q[m+i]; b*=1-q[m+i];
        w[i]=c; c*=1-q[i];
    }
    return 4*d+3*a+2*b+c;
}
struct Sum {
    double sum=0,c=0;
    double add(double x){
        double u=x-c, v=sum+u;
        c=(v-sum)-u;return sum=v;
    }
};
struct Layout {
    V w,p,q; double forced=0,r=0;
    Quantile quant;
    int iterations=0;
    explicit Layout(int m): w(4*m),p(4*m),q(4*m,3./(m+4)),quant(m){
        forced=visits(q,w);
    }
    // Allocate visit masses in order along the beta distribution, and
    // propose each interval's conditional mean for its acceptance rate.
    void solve(const I& order,int m){
        V next(w.size());
        int n=m+4;
        for(int pass=0;pass<95;++pass){
            ++iterations;
            Sum tot;
            for(double a:w)tot.add(a);
            double total=tot.sum+forced;
            r=total/n;
            double g3=(1+1./m)*(1+2./m)/6,factor=g3*(1+3./m)/4,gprev=0;
            Sum accum;
            for(int j=0;j<4*m;++j){
                int i=order[j];
                double s=accum.add(w[i])/total;
                double x=quant(s);
                p[j]=x/m;
                double g=x<.25 ? core(x,m,5) : s-factor*x*x*x*x*(1-s)/(1+x+.5*(1+1./m)*x*x+g3*x*x*x);
                q[i]=4*r*(g-gprev)/w[i];
                gprev=g;
                require(0<q[i] && q[i]<1,"rate");
            }
            forced=visits(q,next);
            double err=0;
            for(int j=0;j<4*m;++j)err=std::max(err,std::abs(w[j]-next[j]));
            w.swap(next);
            if(err<.0008/(double(n)*n))break;
        }
    }
};
// Regenerate heights from the candidate ordering.
void heights(const I& order,const Layout& layout,V& d,int m,double c) {
    V p(4*m),g(4*m),out(4*m);
    for(int j=0;j<4*m;++j)p[order[j]]=layout.p[j];
    for(int iter=0;iter<90;++iter){
        double previous=0,total=c;
        for(int i:order){
            total+=(p[i]-previous)*d[i];
            g[i]=total;
            previous=p[i];
        }
        double a=total,b=2*total,e=3*total,f=4*total;
        for(int j=0;j<m;++j){
            out[j]=a;
            a+=g[j]-p[j]*a;
            out[m+j]=b-a;
            b+=g[m+j]-p[m+j]*(b-a);
            out[2*m+j]=e-b;
            e+=g[2*m+j]-p[2*m+j]*(e-b);
            out[3*m+j]=f-e;
            f+=g[3*m+j]-p[3*m+j]*(f-e);
        }
        double err=0;
        for(int i=0;i<4*m;++i)err=std::max(err,std::abs(d[i]-out[i]));
        d.swap(out);
        if(err<.01/(m+4))break;
    }
}
uint64_t fixed(double x) {
    require(x>=0 && x<=1,"invalid floating point proposal");
    return uint64_t(std::ldexp(x,61)+0.5);
}
Witness propose(int n,const V& H,double pad,bool trace){
    int m=n-4;
    double escape=H[0]/n;
    V d=init(n,H);
    Layout s(m);
    I order(4*m),previous;
    std::iota(order.begin(),order.end(),0);
    for(int k=0;k<(n<500?4:2);++k){
        previous=order;
        std::sort(order.begin(),order.end(),[&](int i,int j){return d[i]>d[j];});
        if(k && order==previous)break;
        s.solve(order,m);
        heights(order,s,d,m,escape);
        if(trace)std::cerr<<"  iteration "<<k<<" count "<<s.iterations<<" r "<<std::setprecision(17)<<s.r<<'\n';
    }
    Witness z;
    z.n=n;
    z.escape=fixed(escape);
    z.lower=fixed(s.r-pad/(double(n)*n));
    for(int i=0;i<4*m;++i){
        z.cutoff.push_back(fixed(s.q[i]));
        z.endpoint.push_back(fixed(s.p[i]));
        z.value.push_back(fixed(d[order[i]]));
        z.tangent.push_back(fixed(s.p[i]));
    }
    return z;
}
void save(const Witness& z,std::ostream& out) {
    out<<z.n<<' '<<z.escape<<' '<<z.lower<<'\n';
    for(auto* a:{&z.cutoff,&z.tangent,&z.endpoint,&z.value}) {
        for(auto v:*a)out<<v<<' ';
        out<<'\n';
    }
}
}
int main(int argc,char** argv) {
    using namespace adjacent;
    int n=0;
    try {
        require(argc>=4 && argc<=6,"usage: search seed.txt first last [pad [file]]");
        auto H=read_table(argv[1]);
        int start=std::stoi(argv[2]),stop=std::stoi(argv[3]);
        require(5<=start && start<=stop && stop<=10000,"bad range");
        double pad=argc>=5 ? std::stod(argv[4]):.055;
        bool trace=start==stop;
        uint64_t prev=unit;
        auto t=std::chrono::steady_clock::now();
        for(n=start;n<=stop;++n) {
            auto z=propose(n,H,pad,trace);
            if(argc==6) {
                std::ofstream out(argv[5]);
                save(z,out);
                require(bool(out),"write");
            }
            Bounds b=verify(z);
            require(b.hi<prev,"adjacent comparison");
            std::cout<<n<<' '<<b.lo<<' '<<b.hi<<'\n';
            prev=b.lo;
            if((n-start+1)%100==0 || trace){
                std::cout.flush();
                std::cerr<<"verified through "<<n<<" after "
                    <<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()<<" s\n";
            }
        }
        return 0;
    } catch(const std::exception& e) {
        std::cerr<<"ERROR at n="<<n<<": "<<e.what()<<'\n';
        return 1;
    }
}
