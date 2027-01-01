// Centered terminals only. Positive transfer of separate deletion subgraphs.
// Each half is run independently for 16 ordinary subgraphs. No record of visited bits.
// Multiply the 16 vectors and 16 covectors at the central cut.
#include "basis.hpp"
using Vec=vector<double>;
struct Run{
    const Basis& b;
    const int W,H,m;
    const size_t N;
    const double t=1/sqrt(2+sqrt(2.));
    const double w[3]={1,t,t*t};
    Run(const Basis& basis,int k):b(basis),W(4*k-1),H(4*k),m(2*k),N(b.word.size()){}
    Vec apply(int upper,int mark,vector<pair<int,int>> limits)const {
        Vec z(N),buf(N);
        z[b.singleton[mark]]=1;
        for(int h=0;h<H/2;++h){
            int y=upper?H-1-h:h;
            int l=limits[y].first,r=limits[y].second;
            auto alive=[=](int x){return x>=l&&x<r;};
            auto single=[&](int q,int x){
                double f=alive(x)?t:0.;
                for(size_t j=0;j<N;++j)if(symbol(b.word[j],q))z[j]*=f;
            };
            if(!upper&&y%2)single(0,0);
            if(upper){
                if(y%2){
                    for(size_t j=0;j<N;++j)buf[j]=b.roll[j]<0?0.:z[b.roll[j]];
                    z.swap(buf);
                }else single(m-1,W-1);
            }
            for(int i=0;i<m-1;++i){
                int p=upper?m-2-i:i,x=2*p+y%2;
                bool U=alive(x),V=alive(x+1);
                const auto& idx=b.jump[p];
                if(!upper)fill(buf.begin(),buf.end(),0.);
                for(size_t j=0;j<N;++j){
                    if(!upper&&z[j]==0.)continue;
                    bool a=symbol(b.word[j],p),c=symbol(b.word[j],p+1);
                    double y0=(!a||U)&&(!c||V)?z[j]*w[a+c]:0.;
                    auto d=idx[j];
                    if(!upper){
                        buf[j]+=y0;
                        if(U&&V&&!(d&Basis::cycle))buf[d]+=z[j]*w[2];
                    }else{
                        if(U&&V&&!(d&Basis::cycle))y0+=z[d]*w[2];
                        buf[j]=y0;
                    }
                }
                z.swap(buf);
            }
            if(!upper){
                if(y%2){
                    fill(buf.begin(),buf.end(),0.);
                    for(size_t j=0;j<N;++j)if(b.roll[j]>=0)buf[b.roll[j]]=z[j];
                    z.swap(buf);
                }else single(m-1,W-1);
            }
            if(upper&&y%2)single(0,0);
        }
        return z;
    }
};
int main(){
    int k;
    while(cin>>k){
        assert(2<=k&&k<=8&&k%2==0);
        Basis b(2*k,1);Run d(b,k);
        vector<Vec> bottom;
        cout<<setprecision(17);
        for(int code=0;code<32;++code){
            int W,H,a,t,n,x,s,m;
            if(!(cin>>W>>H>>a>>t>>n>>x>>s>>m))return 2;
            assert(W==d.W&&H==d.H&&a==t&&a==2*k-1&&n==0&&x==0&&s==1&&m==0);
            vector<pair<int,int>> r(d.H);
            for(auto& line:r)if(!(cin>>line.first>>line.second))return 3;
            auto half=d.apply(code>=16,k,r);
            if(code<16)bottom.push_back(std::move(half));
            else for(int p=0;p<16;++p){
                const auto& v=bottom[p];double sum=0.;
                // Nonnegative block sums keep short error paths and give a different addition order.
                for(size_t i=0;i<d.N;i+=1024){
                    double block=0.;
                    for(size_t j=i;j<min(i+1024,d.N);++j)block+=v[j]*half[j];
                    sum+=block;
                }
                cout<<k<<' '<<16*(code-16)+p<<' '<<sum/d.t<<'\n';
            }
            if(code%4==3)cerr<<k<<" half runs completed "<<code+1<<endl;
        }
    }
}
