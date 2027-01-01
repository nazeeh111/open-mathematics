// Two rows per step. The l ordered through lines cannot terminate on one another.
// A componentwise ratio encloses the growth rate, including for reducible sectors.
#include "basis.hpp"
void apply2(const Basis &B,const vector<double>& src,vector<double>& dst,
            vector<double>& work,double n,double x){
    const size_t N=src.size();
    const double u[]={1.,x,x*x};
    dst=src;
    for(int y=0;y<2;y++){
        if(y) for(size_t j=0;j<N;j++){
            const Key w=B.word[j];
            dst[j]*=u[!!symbol(w,B.m-1)+!!symbol(w,0)];
        }
        for(int p=0;p<B.m-1;p++){
            const auto &to=B.jump[p];
            fill(work.begin(),work.end(),0.);
            for(size_t j=0;j<N;j++) if(dst[j]){
                const Key w=B.word[j];
                work[j]+=dst[j]*u[!!symbol(w,p)+!!symbol(w,p+1)];
                uint32_t i=to[j];
                if(i!=Basis::forbidden)
                    work[i&Basis::mask]+=dst[j]*((i&Basis::cycle)?n*u[2]:u[2]);
            }
            work.swap(dst);
        }
    }
    fill(work.begin(),work.end(),0.);
    for(size_t j=0;j<N;j++)if(B.roll[j]>=0)work[B.roll[j]]=dst[j];
    dst.swap(work);
}
void evaluate(const Basis& B,double n,double x,double tol,int maxiter){
    if(!x)x=1/sqrt(2+sqrt(2-n));
    size_t N=B.word.size();
    cout<<B.m<<" "<<B.legs<<" "<<n<<" "<<x<<" "<<N<<" ";
    if(!B.legs&&!n){cout<<"0 1 1 1 1"<<endl;return;}
    vector<double> v(N),w(N),scratch(N);
    v.at(B.seed)=1.;
    for(int i=1;i<=maxiter;i++){
        apply2(B,v,w,scratch,n,x);
        double lo=numeric_limits<double>::infinity(),hi=0.,scale=0.,tiny=1.;
        bool stable=true;
        int active=0;
        for(size_t j=0;j<N;j++) {
            if(v[j]){
                active++;
                double r=w[j]/v[j];
                if(!isfinite(r)||r<0.)throw runtime_error("bad ratio");
                lo=min(lo,r);
                hi=max(hi,r);
                tiny=min(tiny,v[j]);
            }else if(w[j])stable=false;
            scale=max(scale,w[j]);
        }
        if(tiny<1e-150||scale==0.||!v[B.seed])throw runtime_error("scaling problem");
        if(stable&&lo>0.&&((hi-lo)<=tol*lo||i==maxiter)){
            cout<<i<<" "<<lo<<" "<<hi<<" "<<active<<" "<<tiny<<endl;
            return;
        }
        for(double &a:w)a/=scale;
        v.swap(w);
    }
    throw runtime_error("failed to get a sub- and super-solution");
}
int main(){
    ios::sync_with_stdio(false);
    cout<<setprecision(17);
    unique_ptr<Basis> b;
    int m,l,it;double n,x,tol;
    while(cin>>m>>l>>n>>x>>tol>>it){
        if(m<2||m>16||l<0||l>=m||n<0||n>2||x<0||x>1) return 2;
        if(!b||b->m!=m||b->legs!=l)b=make_unique<Basis>(m,l);
        evaluate(*b,n,x,tol,it);
    }
}
