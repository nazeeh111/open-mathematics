// Exact support of the hit map. All floating-point updates are nonnegative.
// Join two four-bit records across the middle by the dual action of the gates.
#include "basis.hpp"
#include <array>
using Block=array<double,16>;
using Vec=vector<Block>;
enum class Op {pair_gate,single,rotate};
struct Gate {Op op; int p,one,two;};
constexpr int M=16;
inline void add(Block& d,const Block& v,int mask,double w,int n){
    if(!mask){
        for(int h=0;h<n;++h)d[h]+=v[h]*w;
    }else{
        for(int h=0;h<n;++h)d[h|mask]+=v[h]*w;
    }
}
struct Operator{
    const Basis& B; size_t N;
    double x=1/sqrt(2+sqrt(2.)),t[3]={1.,x,x*x};
    Operator(const Basis& b):B(b),N(B.word.size()){}
    Vec half(const vector<Gate>& ops,int q,bool adjoint)const {
        Vec a(N),b(N);
        a[B.singleton.at((q+1)/2)][0]=1.;
        int seen=0;
        for(int step=0;step<int(ops.size());step++){
            const auto& g=ops[adjoint?ops.size()-1-step:step];
            int p=g.p,n=1;
            while(n<=seen)n*=2;
            seen|=g.one|g.two;
            if(g.op==Op::single && !g.one){
                for(size_t i=0;i<N;++i)if(symbol(B.word[i],p))
                    for(int h=0;h<n;++h)a[i][h]*=x;
                continue;
            }
            fill(b.begin(),b.end(),Block{});
            if(g.op==Op::rotate){
                for(size_t i=0;i<N;++i)if(B.roll[i]>=0){
                    if(adjoint)b[i]=a[B.roll[i]];else b[B.roll[i]]=a[i];
                }
            }else if(g.op==Op::single){
                for(size_t i=0;i<N;++i){
                    if(symbol(B.word[i],p))add(b[i],a[i],g.one,x,n);
                    else b[i]=a[i];
                }
            }else{
                for(size_t i=0;i<N;++i){
                    bool l=symbol(B.word[i],p),r=symbol(B.word[i],p+1);
                    auto j=B.jump[p][i];
                    add(b[i],a[i],(l?g.one:0)|(r?g.two:0),t[l+r],n);
                    if(!(j&B.cycle)){
                        if(adjoint)add(b[i],a[j],g.one|g.two,t[2],n);
                        else add(b[j],a[i],g.one|g.two,t[2],n);
                    }
                }
            }
            a.swap(b);
        }
        assert(seen==15);
        return a;
    }
    void joint(const Vec& f,const Vec& r)const {
        array<Block,M> v{};
        for(size_t i=0;i<N;++i)
            for(int l=0;l<M;++l)if(f[i][l])
                for(int h=0;h<M;++h)v[h][l]+=f[i][l]*r[i][h];
        for(auto& a:v)for(auto z:a)cout<<' '<<z/x;
        cout<<endl;
    }
};
#include "sides.hpp"
int main(int argc,char** argv){
    vector<int> faces;
    for(int i=1;i<argc;i++)faces.push_back(stoi(argv[i]));
    ios::sync_with_stdio(false);cout<<setprecision(17);
    int k,start,nt;
    while(cin>>k>>start>>nt){
        if(k<2 || k>8 || k%2 || nt<1 || nt>3)throw runtime_error("unexpected geometry");
        int m=2*k,W=2*m-1,H=4*k;
        vector<int> targets(nt);
        for(auto& v:targets)if(!(cin>>v)||v<1||v>=W||v%2==0)return 2;
        vector<Gate> A,B;
        for(int y=0;y<H;++y){
            vector<int> bit(W);
            for(int& u:bit){
                if(!(cin>>u)||u < -1||u>=8)return 3;
                if(u!=-1 && u/4!=int(y>=H/2))return 4;
                u=u==-1?0:1<<(u%4);
            }
            auto& v=y<H/2?A:B;
            if(y%2)v.push_back({Op::single,0,bit[0],0});
            for(int i=0;i<m-1;++i){
                int j=2*i+y%2;
                v.push_back({Op::pair_gate,i,bit[j],bit[j+1]});
            }
            if(y%2)v.push_back({Op::rotate,0,0,0});
            else v.push_back({Op::single,m-1,bit.back(),0});
        }
        Basis basis(m,1);
        Operator op(basis);
        cerr<<k<<" seam dimension "<<op.N<<endl;
        Vec left=op.half(A,start,false);
        for(int target:targets){
            auto right=op.half(B,target,true);
            cout<<k<<' '<<target;
            if(faces.empty())op.joint(left,right);
            else sides(basis,left,right,faces,op.x);
            cerr<<k<<" target "<<target<<" joined"<<endl;
        }
    }
    return cin.eof()?0:5;
}
