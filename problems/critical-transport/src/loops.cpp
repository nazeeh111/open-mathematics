// Join two reflected half-rectangles. Every resulting meander cycle crosses
// the seam, and a prefix parity on that seam says which dual points it encloses.
#include "basis.hpp"
#include <array>
struct state {
    double z;
    array<unsigned char,16> mate;
};
struct Bin {
    double center[9]={},joint[9]={};
    void plus(const Bin& b){for(int i=0;i<9;i++){center[i]+=b.center[i];joint[i]+=b.joint[i];}}
};
vector<double> half(const Basis& B,double n,const vector<pair<int,int>>& rows){
    int m=B.m;
    double x=1/sqrt(2+sqrt(2-n));
    double wt[]={1.,x,x*x};
    size_t N=B.word.size();
    vector<double> v(N),w(N);
    v[0]=1.;
    for(int y=0;y<m;y++){
        int l=rows[y].first,r=rows[y].second;
        auto live=[=](int p){return l<=p&&p<r;};
        auto single=[&](int p,int X){
            for(size_t j=0;j<N;j++)if(symbol(B.word[j],p))v[j]*=live(X)?x:0.;
        };
        if(y%2)single(0,0);
        for(int p=0;p<m-1;p++){
            int u=2*p+(y%2);
            bool A=live(u),C=live(u+1);
            fill(w.begin(),w.end(),0.);
            for(size_t j=0;j<N;j++)if(v[j]){
                bool a=symbol(B.word[j],p),b=symbol(B.word[j],p+1);
                if((a&&!A)||(b&&!C))continue;
                w[j]+=v[j]*wt[a+b];
                if(A&&C) {
                    auto d=B.jump[p][j];
                    w[d&B.mask]+=v[j]*((d&B.cycle)?wt[2]*n:wt[2]);
                }
            }
            v.swap(w);
        }
        if(y%2){
            fill(w.begin(),w.end(),0.);
            for(size_t j=0;j<N;j++)if(B.roll[j]>=0)w[B.roll[j]]=v[j];
            v.swap(w);
        } else single(m-1,2*m-2);
    }
    return v;
}
void glue(const Basis& B,double n,const vector<double>& v){
    int m=B.m,k=m/2,h=k/2;
    vector<vector<state>> group(1<<m);
    for(size_t j=0;j<v.size();j++)if(v[j]){
        unsigned mask=0;
        state d{};d.z=v[j];int st[16],len=0;
        for(int i=0;i<m;i++){
            auto a=symbol(B.word[j],i);
            if(a)mask|=1u<<i;
            if(a==1)st[len++]=i;
            if(a==2){int p=st[--len];d.mate[p]=i;d.mate[i]=p;}
        }
        assert(!len && !(mask&1));
        group[mask].push_back(d);
    }
    Bin all;
    size_t tests=0;
    const int left=(1<<(k-h+1))-1,right=(1<<(k+h))-1,center=(1<<(k+1))-1;
    double powers[9]={1.};for(int i=1;i<9;i++)powers[i]=powers[i-1]*n;
    for(unsigned mask=0;mask<group.size();mask+=2){
        const auto& g=group[mask];
        if(g.empty())continue;
        Bin level;
        for(size_t i=0;i<g.size();i++){
            Bin row;
            for(size_t j=0;j<=i;j++){
                unsigned rem=mask;int cycles=0,common=0,inside=0;
                while(rem){
                    int start=__builtin_ctz(rem),a=start;unsigned bits=0;
                    do {
                        const int b=g[i].mate[a];bits|=(1u<<a)|(1u<<b);
                        a=g[j].mate[b];
                    } while(a!=start);
                    assert((bits&rem)==bits);rem^=bits;
                    cycles++;
                    inside+=__builtin_parity(bits&center);
                    common+=__builtin_parity(bits&left)&&__builtin_parity(bits&right);
                }
                double w=g[i].z*g[j].z*powers[cycles]*(i==j?1.:2.);
                row.center[inside]+=w;
                row.joint[common]+=w;
                tests++;
            }
            level.plus(row);
        }
        all.plus(level);
    }
    double den=0.;for(double d:all.center)den+=d;
    cout<<den<<" "<<tests;
    for(double d:all.center)cout<<" "<<d/den;
    for(double d:all.joint)cout<<" "<<d/den;
    cout<<endl;
}
int main(){
    cout<<setprecision(17);
    unique_ptr<Basis> base;
    int k;double n;
    while(cin>>k>>n){
        if(k<2||k>8||n<0||n>2)return 2;
        vector<pair<int,int>> rows(2*k);
        for(auto& p:rows)if(!(cin>>p.first>>p.second))return 3;
        if(!base||base->m!=2*k)base=make_unique<Basis>(2*k,0);
        glue(*base,n,half(*base,n,rows));
    }
    return 0;
}
