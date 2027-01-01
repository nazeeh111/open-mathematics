// Positive transfer on a honeycomb strip. The horizontal coordinate is half a pitch.
// The outside regions and the remaining displacement tail are bounded by powers
// of two positive column maps. See the accompanying proof for the enclosures.
#include "basis.hpp"
#include <array>
#include <string>
#include <climits>
using Vec=vector<double>;
static const double x=0.5411961001461969844;
static const double wt[]={1.,x,x*x};
static_assert(numeric_limits<double>::is_iec559&&numeric_limits<double>::digits==53);
constexpr double cutoff=0x1p-390;
static int fanin=0,partners=0;
static void sane(const Vec& v){
    for(double t:v)if(!(t==0.||(t>cutoff&&t<0x1p200)))throw runtime_error("unsafe magnitude");
}
struct Layer{
    const Basis &b;
    vector<vector<unsigned char>> site;
    Vec aux;
    Layer(const Basis &B):b(B),site(B.m),aux(b.word.size()){
        size_t n=b.word.size();
        for(int i=0;i<b.m;i++){
            site[i].resize(n);
            Vec counts(n);
            for(size_t j=0;j<n;j++){
                site[i][j]=!!symbol(b.word[j],i);
                if(i+1<b.m){
                    auto k=b.jump[i][j];
                    if(k<Basis::cycle)++counts[k];
                }
            }
            fanin=max(fanin,int(*max_element(counts.begin(),counts.end())));
        }
    }
    void gate(Vec& v,int a){
        // The vertical edge is absent, or toggles the horizontal occupancies.
        auto& z=b.jump[a];auto &l=site[a];auto &r=site[a+1];
        for(size_t j=0;j<v.size();j++)
            aux[j]=v[j]*wt[l[j]+r[j]];
        for(size_t j=0;j<v.size();j++)
            if(z[j]<Basis::cycle)aux[z[j]]+=wt[2]*v[j];
        v.swap(aux);
    }
    void point(Vec& v,int a)const{
        for(size_t j=0;j<v.size();j++)if(site[a][j])v[j]*=x;
    }
    void column(Vec& v,int odd){
        if(!odd)point(v,0);
        for(int j=1-odd;j+1<b.m;j+=2)gate(v,j);
        if((b.m&1)==odd)point(v,b.m-1);
        sane(v);
    }
    void prior(Vec& v,int n){
        for(int i=0;i<n;i++){column(v,0);column(v,1);}
    }
    void repeat(Vec& v){column(v,1);column(v,0);}
};
static Vec mark(const Basis& e,const Basis& o,const Vec& v){
    unordered_map<Key,size_t> index;
    for(size_t j=0;j<o.word.size();j++)index[o.word[j]]=j;
    Vec a(o.word.size());
    for(size_t j=0;j<v.size();j++){
        Key w=e.word[j];
        if(!symbol(w,0))w=put(w,0,3);
        else{
            int d=1,k=0;
            while(d){
                int s=symbol(w,++k);
                d+=(s==1)-(s==2);
            }
            w=put(put(w,0,0),k,3);
        }
        size_t q=index.at(w);
        if(a[q]!=0.)throw runtime_error("mark not injective");
        a[q]=x*v[j];
    }
    sane(a);
    return a;
}
struct Pairing{
    uint32_t mask=0;
    int head=-1;
    array<int8_t,18> other{};
    Pairing(Key w,int h,bool right){
        int a[18],n=0;
        for(int i=0;i<h;i++){
            int d=symbol(w,i);if(!d)continue;
            int q=right?h-1-i:i;
            mask|=1u<<q;
            if(d==1)a[n++]=q;
            if(d==2){int z=a[--n];other[q]=z;other[z]=q;}
            if(d==3){head=q;other[q]=-1;}
        }
        assert(n==0&&head>=0);
    }
};
static Vec closure(const Basis& o,const Vec& v){
    const int h=o.m;int n=int(v.size());
    vector<Pairing> right;right.reserve(n);
    vector<vector<int>> at(1u<<h);
    for(int i=0;i<n;i++){
        right.emplace_back(o.word[i],h,true);
        at[right.back().mask].push_back(i);
    }
    Vec a(n);
    for(int i=0;i<n;i++){
        Pairing left(o.word[i],h,false);
        const auto &ids=at[left.mask];
        partners=max(partners,int(ids.size()));
        for(int q:ids){
            if(!v[q])continue;
            const auto& r=right[q];
            int j=left.head;
            auto mask=left.mask;
            for(;;){
                mask^=1u<<j;
                j=r.other[j];
                if(j<0)break;
                mask^=1u<<j;
                j=left.other[j];
                assert(j>=0);
            }
            if(!mask)a[i]+=v[q];
        }
    }
    sane(a);return a;
}
static double majorant(const Vec& u,const Vec& v){
    double r=0.;
    for(size_t j=0;j<u.size();j++)if(u[j]){
        if(!v[j])throw runtime_error("unstable support");
        r=max(r,u[j]/v[j]);
    }
    return r;
}
static double contract(const Vec& u,const Vec& v,Vec& work,bool finite){
    // Blocks avoid accumulating a million terms in a single floating-point sum.
    size_t n=u.size(),k=(n+63)/64;
    work.resize(k);
    for(size_t l=0;l<k;l++){
        double s=0.;
        for(size_t j=l*64;j<min(n,(l+1)*64);j++)s+=u[j]*v[j];
        work[l]=s;
    }
    double s=0.;for(double v0:work)s+=v0;
    if(!(finite&&s==0.)&&!(s>cutoff&&s<0x1p200))throw runtime_error("unsafe contraction");
    return s;
}
static void solve(int h,int left,int length){
    bool finite=left>=0;
    fanin=partners=0;
    Basis e(h,0),o(h,1);
    Layer E(e),O(o);
    Vec pre(e.word.size()),work;
    const int A=finite?left:8*(h+1),burn=h+2,B=22*(h+1);
    pre[0]=1.;E.prior(pre,A);
    assert(pre[0]==1.);
    double rho=0.;
    if(!finite){
        auto after=pre;after[0]=0.;
        E.prior(after,A);
        assert(after[0]==0.);
        rho=majorant(after,pre);
    }
    auto edge=mark(e,o,pre);
    auto source=edge;
    for(int j=1;j+1<h;j+=2)O.gate(source,j);
    sane(source);
    double z0=0.;
    if(!(h&1)){
        z0=contract(source,closure(o,edge),work,finite);
        O.point(source,h-1);
        if(finite)cout<<h<<","<<left<<",0,"<<z0<<endl;
    }
    auto terminal=closure(o,source);
    const int skip=(h&1)?1:2;
    if(skip==2)O.column(source,1);
    double sum=z0,m2=0.,m4=0.;
    Vec anchor;
    for(int j=0;j<(finite?length:burn+B);j++){
        if(!finite&&j==burn)anchor=source;
        int t=2*j+skip;
        double value=contract(source,terminal,work,finite);
        if(finite)cout<<h<<","<<left<<","<<t<<","<<value<<endl;
        sum+=2*value;
        m2+=2*value*t*t;
        m4+=2*value*t*t*t*t;
        if(skip==1)O.repeat(source);
        else{O.column(source,0);O.column(source,1);}
    }
    if(!finite){
        double sigma=majorant(source,anchor);
        cerr<<h<<" states "<<e.word.size()<<" + "<<o.word.size()<<" tail factors "<<rho<<" "<<sigma<<endl;
        cout<<h<<","<<A<<","<<burn<<","<<B<<","<<o.word.size()<<","<<fanin<<","<<partners<<","
            <<rho<<","<<sigma<<","<<sum<<","<<m2<<","<<m4<<endl;
    }
}
int main(int argc,char**argv){
    if(argc!=3&&argc!=5)return 2;
    int a=stoi(argv[1]),b=stoi(argv[2]);
    if(!(a>0&&a<=b&&b<=16))return 2;
    cout<<setprecision(17);
    if(argc==5){
        cout<<"rows,left,t,value\n";
        int left=stoi(argv[3]),len=stoi(argv[4]);
        if(left<0||len<1||left>40||len>1000)return 2;
        for(int j=a;j<=b;j++)solve(j,left,len);
    }else{
        cout<<"rows,A,burn,block,oddstates,fan,partners,rho,sigma,sum,m2,m4\n";
        for(int j=a;j<=b;j++)solve(j,-1,0);
    }
}
