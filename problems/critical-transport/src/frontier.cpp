#include "basis.hpp"
// Value and optional first two derivatives under x -> x exp(t).
struct Moments{
    double z=0.,d=0.,f=0.;
};
template<typename T> struct Ops;
template<> struct Ops<double>{
    static double value(double a){return a;}
    static double seed(){return 1.;}
    static void add(double& out,double a,double c,int){out+=a*c;}
    static void print(double v){cout<<v<<" 0 0";}
};
template<> struct Ops<Moments>{
    static double value(Moments a){return a.z;}
    static Moments seed(){return {1.,0.,0.};}
    static void add(Moments& out,Moments a,double c,int k){
        out.z+=c*a.z;
        out.d+=c*(a.d+k*a.z);
        out.f+=c*(a.f+2*k*a.d+k*k*a.z);
    }
    static void print(Moments a){cout<<a.z<<" "<<a.d<<" "<<a.f;}
};
template<typename T> void run(const Basis& B,int H,int a,int b,double n,double x,const vector<pair<int,int>>& rows){
    using F=Ops<T>;
    size_t N=B.word.size();
    int m=B.m;
    vector<T> v(N),buf(N);
    v[B.singleton[(a+1)/2]]=F::seed();
    const double wt[3]={1.,x,x*x};
    for(int y=0;y<H;y++){
        int l=rows[y].first,r=rows[y].second;
        auto alive=[=](int t){return l<=t && t<r;};
        auto endsite=[&](int p,int X){
            for(size_t j=0;j<N;j++) if(symbol(B.word[j],p)){
                T out{};
                if(alive(X)) F::add(out,v[j],x,1);
                v[j]=out;
            }
        };
        if(y%2)endsite(0,0); // down with no left edge
        for(int p=0;p<m-1;p++){
            int X=2*p+(y%2);
            bool U=alive(X),D=alive(X+1);
            // Pair (up vertex, down vertex). h=0 preserves both sockets.
            // h=1 toggles both, reconnecting their partners if necessary.
            const auto &to=B.jump[p];
            fill(buf.begin(),buf.end(),T{});
            for(size_t j=0;j<N;j++){
                T t=v[j];
                if(!F::value(t)) continue;
                bool A=symbol(B.word[j],p),C=symbol(B.word[j],p+1);
                if((A&&!U)||(C&&!D)) continue;
                F::add(buf[j],t,wt[A+C],A+C);
                if(U&&D) {
                    uint32_t i=to[j];
                    F::add(buf[i&Basis::mask],t,(i&Basis::cycle)?wt[2]*n:wt[2],2);
                }
            }
            v.swap(buf);
        }
        if(y%2){
            fill(buf.begin(),buf.end(),T{});
            for(size_t j=0;j<N;j++) if(B.roll[j]>=0)buf[B.roll[j]]=v[j];
            v.swap(buf);
        } else endsite(m-1,2*m-2); // up with no right edge
    }
    T ans{};
    // Vertex factors count one extra vertex on a chord, independent of shape.
    F::add(ans,v[B.singleton[(b+1)/2]],B.source?1/x:1.,-int(B.source));
    if(!isfinite(F::value(ans)))throw runtime_error("nonfinite contraction");
    F::print(ans);
    cout<<" "<<N<<endl;
}
int main(){
    ios::sync_with_stdio(false);
    cout<<setprecision(17);
    unique_ptr<Basis> base;
    int W,H,a,b,s,mode; double n,x;
    while(cin>>W>>H>>a>>b>>n>>x>>s>>mode){
        if(W<3||W%2!=1||H%2||H<=0||a%2!=1||b%2!=1||a>=W||b>=W||n<0||n>2||x<0)
            throw runtime_error("bad geometry or weight");
        vector<pair<int,int>> rows(H);
        for(auto &[l,r]:rows)if(!(cin>>l>>r)||l<0||l>r||r>W)throw runtime_error("bad row");
        if(!x)x=1/sqrt(2+sqrt(2-n));
        if(!base||base->m!=(W+1)/2||base->source!=bool(s))
            base=make_unique<Basis>((W+1)/2,s);
        if(mode)run<Moments>(*base,H,a,b,n,x,rows);
        else run<double>(*base,H,a,b,n,x,rows);
    }
    if(!cin.eof())return 2;
}
