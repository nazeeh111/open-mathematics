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
double psi(double x,double m) {
    // -log(1 - F_beta(2,m)(x/m)). Use the series at small x.
    if(x>.025)return -m*std::log1p(-x/m)-std::log1p(x);
    double y=x/m, a=1./12, b=a;
    for(int i=11;i>=2;--i) {
        a=1./i-x*a;
        b=1./i+y*b;
    }
    return x*x*(a+b/m);
}
double inverse(double s,double m,double start) {
    // Solve psi(x,m)=-log1p(-s), 0 < x < m.
    if (!(0<s && s<1)) throw std::runtime_error("beta probability");
    double y=-std::log1p(-s);
    double x=start;
    if(x<=0 || x>=m) x=std::min(m*.95,y+std::sqrt(2*y));
    for(int j=0;j<14;++j) {
        double f=psi(x,m)-y;
        // derivative = x(1+1/m)/(1+x)/(1-x/m)
        double corr=f*(1+x)*(1-x/m)/(x*(1+1/m));
        if(std::abs(corr)<=2e-15*x)break;
        double denom=1-.5*corr*(1/(x*(1+x))+1/(m-x));
        double next=x-corr/(denom>.5?denom:1.);
        if(next<=0) next=x*.5;
        if(next>=m) next=.5*(m+x);
        x=next;
    }
    return x;
}
#include "series.hpp"
// Seed call table. Its accuracy is irrelevant to the checker.
V read_table(const std::string& path) {
    std::ifstream in(path);
    require(bool(in),"cannot open seed table");
    std::string s((std::istreambuf_iterator<char>(in)),{});
    auto j=s.find("\"H\"");
    require(j!=std::string::npos,"missing H");
    j=s.find('[',j)+1;
    V out;
    for(int i=0;i<640;++i){
        auto pos=s.find_first_of(",]",j);
        out.push_back(std::stod(s.substr(j,pos-j))/1e9);
        j=pos+1;
    }
    return out;
}
V init(int n,const V& H){
    int m=n-2;
    V d(2*m);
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
        while(i && (H[hull[i]]-H[hull[i-1]])*40<=price*(hull[i]-hull[i-1]))--i;
        int k=hull[i];
        return H[k]-price*k/40.;
    };
    int j=hull.size()-1,l=j;
    double a=0,b=0;
    for(int i=0;i<n-1;++i){
        double da=call(a,j),db=call(b-a,l);
        a+=da/n;b+=db/n;
        if(i<m)d[i]=a;
        if(i)d[m+i-1]=b-a;
    }
    return d;
}
double visits(const V& q,V& w){
    double a=1,b=0;
    int m=q.size()/2;
    for(int i=m-1;i>=0;--i){
        w[m+i]=a;
        b+=a*q[m+i]; a*=1-q[m+i];
        w[i]=b; b*=1-q[i];
    }
    return 2*a+b;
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
    explicit Layout(int m): w(2*m),p(2*m),q(2*m,1./(m+2)),quant(m){
        forced=visits(q,w);
    }
    // Allocate visit masses in order along the beta distribution, and
    // propose each interval's conditional mean for its acceptance rate.
    void solve(const I& order,int m){
        V next(w.size());
        int n=m+2;
        for(int pass=0;pass<70;++pass){
            ++iterations;
            Sum tot;
            for(double a:w)tot.add(a);
            double total=tot.sum+forced;
            r=total/n;
            double factor=(m+1.)/(2*m),gprev=0;
            Sum accum;
            for(int j=0;j<2*m;++j){
                int i=order[j];
                double s=accum.add(w[i])/total;
                double x=quant(s);
                p[j]=x/m;
                // F_{3,m}=F_{2,m}-m(m+1)t²(1-t)^m/2.
                double g=s-factor*x*x*(1-s)/(1+x);
                q[i]=2*r*(g-gprev)/w[i];
                gprev=g;
                require(0<q[i] && q[i]<1,"rate");
            }
            forced=visits(q,next);
            double err=0;
            for(int j=0;j<2*m;++j)err=std::max(err,std::abs(w[j]-next[j]));
            w.swap(next);
            if(err<2e-13)break;
        }
    }
};
// Regenerate heights from the candidate ordering.
void heights(const I& order,const Layout& layout,V& d,int m,double c) {
    V p(2*m),g(2*m),out(2*m);
    for(int j=0;j<2*m;++j)p[order[j]]=layout.p[j];
    for(int iter=0;iter<90;++iter){
        double previous=0,total=c;
        for(int i:order){
            total+=(p[i]-previous)*d[i];
            g[i]=total;
            previous=p[i];
        }
        double a=total,b=2*total;
        for(int j=0;j<m;++j){
            out[j]=a;
            a+=g[j]-p[j]*a;
            out[m+j]=b-a;
            b+=g[m+j]-p[m+j]*(b-a);
        }
        double err=0;
        for(int i=0;i<2*m;++i)err=std::max(err,std::abs(d[i]-out[i]));
        d.swap(out);
        if(err<1e-11)break;
    }
}
uint64_t fixed(double x) {
    require(x>=0 && x<=1,"invalid floating point proposal");
    return uint64_t(std::ldexp(x,61)+0.5);
}
Witness propose(int n,const V& H,double pad,bool trace){
    int m=n-2;
    double escape=.25/n;
    V d=init(n,H);
    Layout s(m);
    I order(2*m),previous;
    std::iota(order.begin(),order.end(),0);
    for(int k=0;k<3;++k){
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
    for(int i=0;i<2*m;++i){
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
        require(argc>=4 && argc<=6,"usage: search witness.json first last [pad [file]]");
        auto H=read_table(argv[1]);
        int start=std::stoi(argv[2]),stop=std::stoi(argv[3]);
        require(3<=start && start<=stop && stop<=100000,"bad range");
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

