// All topological side bits on one seam. No floating point operations.
// A positive number is m * 2^(e-60), 2^59 <= m < 2^60.
// Each elementary operation rounds once towards zero.
#include "basis.hpp"
using Wide=__uint128_t;
constexpr uint64_t low=uint64_t(1)<<59, high=low*2;
struct Dy {
    uint64_t m=0; int e=0;
    Dy operator*(const Dy& b) const {
        if(!m||!b.m)return {};
        Wide p=Wide(m)*b.m;
        int h=p>=(Wide(1)<<119)?60:59;
        return {uint64_t(p>>h),e+b.e+h-60};
    }
    void operator+=(const Dy& b) {
        if(!b.m)return;
        if(!m){*this=b;return;}
        auto a=b;
        if(e<a.e)swap(*this,a);
        if(e-a.e<60)m+=a.m>>(e-a.e);
        if(m>=high){m>>=1;e++;}
    }
};
using Vec=vector<Dy>;
enum Kind{PAIR,SINGLE,ROLL};
struct Action{Kind op;int p;};
Vec half(const Basis& B,int k,Dy x,bool dual){
    vector<Action> v;
    for(int y=0;y<2*k;y++){
        if(y%2)v.push_back({SINGLE,0});
        for(int p=0;p<2*k-1;p++)v.push_back({PAIR,p});
        if(y%2)v.push_back({ROLL,0});
        else v.push_back({SINGLE,2*k-1});
    }
    size_t N=B.word.size();
    Vec a(N),b(N);
    Dy one{low,1},x2=x*x,t[3]={one,x,x2};
    a[B.singleton.at(k)]=one;
    if(dual)reverse(v.begin(),v.end());
    for(auto cmd:v){
        int p=cmd.p;
        if(cmd.op==SINGLE){
            for(size_t i=0;i<N;i++)if(symbol(B.word[i],p))a[i]=a[i]*x;
            continue;
        }
        fill(b.begin(),b.end(),Dy{});
        if(cmd.op==ROLL){
            for(size_t i=0;i<N;i++)if(B.roll[i]>=0){
                if(!dual)b[B.roll[i]]=a[i];else b[i]=a[B.roll[i]];
            }
        }else{
            auto& j=B.jump[p];
            for(size_t i=0;i<N;i++){
                if(!dual&&!a[i].m)continue;
                const int deg=int(symbol(B.word[i],p)!=0)+int(symbol(B.word[i],p+1)!=0);
                b[i]+=a[i]*t[deg];
                if(j[i]&B.cycle)continue;
                if(dual)b[i]+=a[j[i]]*x2;
                else b[j[i]]+=a[i]*x2;
            }
        }
        a.swap(b);
    }
    return a;
}
int main(){
    uint64_t q;
    if(!(cin>>q)||q<low||q>=high)return 1;
    cout<<"k,states,bits,mantissa,exponent\n";
    for(int k:{2,4,6,8}){
        int m=2*k;
        Basis B(m,1);
        cerr<<"size "<<k<<" dimension "<<B.word.size()<<endl;
        Vec a=half(B,k,Dy{q,0},false),b=half(B,k,Dy{q,0},true);
        Vec z(1u<<(m-2));
        for(size_t i=0;i<B.word.size();++i)if(a[i].m&&b[i].m){
            Key w=B.word[i];
            assert(!symbol(w,0));
            unsigned parity=0,bits=0;
            for(int j=1;j<=m-2;j++){
                parity^=(symbol(w,j)!=0);
                bits|=parity<<(j-1);
            }
            assert(parity!=(symbol(w,m-1)!=0));
            z[bits]+=a[i]*b[i];
        }
        for(size_t i=0;i<z.size();i++){
            assert(!z[i].m || (z[i].m>=low&&z[i].m<high));
            cout<<k<<','<<B.word.size()<<','<<i<<','<<z[i].m<<','<<z[i].e<<'\n';
        }
        cout.flush();cerr<<"joined "<<k<<endl;
    }
}
