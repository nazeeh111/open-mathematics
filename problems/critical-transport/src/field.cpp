// Reverse transfer with one checkpoint per row. Conditional sampling and every
// site occupation are computed together. All terms entering sums are nonnegative.
#include "basis.hpp"
#include <random>
using Vec=vector<double>;
enum Kind {PAIR,SINGLE,ROTATE};
struct Gate {Kind kind;int p,X;bool a,b;};
struct Sample {int index;string out;};
struct Model {
    const Basis& B; int W; size_t N; double n,x,t[3];
    Model(const Basis& b,double fugacity,double activity):B(b),W(2*b.m-1),N(b.word.size()),n(fugacity),x(activity),t{1.,x,x*x}{}
    inline void weights(const Gate &g,size_t i,double &u,double &v,int &dest,bool &a,bool &b) const{
        a=symbol(B.word[i],g.p);b=symbol(B.word[i],g.p+1);
        u=((a&&!g.a)||(b&&!g.b))?0.:t[a+b];
        auto d=B.jump[g.p][i];dest=d&B.mask;
        v= g.a&&g.b?((d&B.cycle)?n*t[2]:t[2]):0.;
    }
    void reverse(const Vec &out,Vec &in,const Gate &g) const{
        if(g.kind==ROTATE){
            for(size_t i=0;i<N;i++)in[i]=B.roll[i]<0?0.:out[B.roll[i]];
        }else if(g.kind==SINGLE){
            for(size_t i=0;i<N;i++)in[i]=symbol(B.word[i],g.p)?(g.a?out[i]*x:0.):out[i];
        }else{
            for(size_t i=0;i<N;i++){
                bool a,b;int j;double u,v;
                weights(g,i,u,v,j,a,b);
                in[i]=u*out[i]+v*out[j];
            }
        }
    }
    void forward(const Vec &in,Vec &out,const Vec &future,const Gate &g,double*field,
                 vector<Sample>& samples,int row,mt19937_64& rng)const{
        double left=0.,right=0.;
        if(g.kind==ROTATE){
            fill(out.begin(),out.end(),0.);
            for(size_t i=0;i<N;i++)if(B.roll[i]>=0)out[B.roll[i]]=in[i];
            for(auto &s:samples){s.index=B.roll[s.index];assert(s.index>=0);}
            return;
        } else if(g.kind==SINGLE){
            for(size_t i=0;i<N;i++){
                if(symbol(B.word[i],g.p)){
                    out[i]=g.a?in[i]*x:0.;
                    left+=out[i]*future[i];
                }else out[i]=in[i];
            }
            for(auto &s:samples)if(symbol(B.word[s.index],g.p))s.out[row*W+g.X]='0'+(g.X==0?1:2);
        }else{
            fill(out.begin(),out.end(),0.);
            for(size_t i=0;i<N;i++)if(in[i]){
                bool a,b;int j;double u,v;
                weights(g,i,u,v,j,a,b);
                double l=in[i]*u,r=in[i]*v;
                out[i]+=l;out[j]+=r;
                if(a) left+=l*future[i];
                if(b) right+=l*future[i];
                double both=r*future[j];left+=both;right+=both;
            }
            for(auto &s:samples){
                bool a,b;int j;double u,v;
                weights(g,s.index,u,v,j,a,b);
                u*=future[s.index];v*=future[j];
                assert(u+v>0.);
                double uniform=double(rng()>>11)*0x1.0p-53;
                bool toggle=(u==0.)||(v!=0.&&uniform<v/(u+v));
                if(toggle)s.index=j;
                s.out[row*W+g.X]='0'+toggle+2*(a!=toggle);
                s.out[row*W+g.X+1]='0'+(b!=toggle);
            }
            field[g.X+1]=right;
        }
        field[g.X]=left;
    }
};
int main(int argc,char** argv){
    if(argc!=1&&argc!=4)throw runtime_error("optional arguments are j, h, and the two-bit code");
    ios::sync_with_stdio(false);
    cout<<setprecision(17);
    int W,H,a,b,n,s,draws;double x;
    unique_ptr<Basis> base;
    mt19937_64 rng(628173901ULL);
    while(cin>>W>>H>>a>>b>>n>>x>>s>>draws){
        if(!x)x=1/sqrt(2+sqrt(2-n));
        if(W<3||W%2!=1||H%2||s<0||s>1||n<0||n>1||draws<0) return 2;
        int m=(W+1)/2;
        if(!base||base->m!=m||base->legs!=s)base=make_unique<Basis>(m,s);
        const auto& B=*base;
        Model M(B,n,x);
        vector<vector<Gate>> gates(H);
        for(int y=0;y<H;y++){
            int l,r;
            if(!(cin>>l>>r))return 3;
            auto good=[=](int X){return l<=X&&X<r;};
            if(y%2)gates[y].push_back({SINGLE,0,0,good(0),false});
            for(int p=0;p<m-1;p++){
                int X=2*p+(y%2);
                gates[y].push_back({PAIR,p,X,good(X),good(X+1)});
            }
            if(y%2)gates[y].push_back({ROTATE,0,0,false,false});
            else gates[y].push_back({SINGLE,m-1,W-1,good(W-1),false});
        }
        size_t N=M.N;
        // An optional diagonal projection on the seam makes rare side events
        // directly sampleable. Use it in both passes, including the checkpoint.
        auto filter=[&](Vec& v){
            if(argc==1)return;
            int j=stoi(argv[1]),h=stoi(argv[2]),code=stoi(argv[3]);
            if(n || !s || H!=2*m || m%2 || j<1 || j>=h || h>=m-1 || code<0 || code>3)
                throw runtime_error("unexpected seam constraint");
            for(size_t i=0;i<N;i++)if(v[i]){
                int p=0,left=0;
                for(int q=1;q<=h;q++){
                    p^=bool(symbol(B.word[i],q));
                    if(q==j)left=p;
                }
                if(left+2*p!=code)v[i]=0;
            }
        };
        int initial=B.singleton[(a+1)/2],terminal=B.singleton[(b+1)/2];
        vector<Vec> checkpoints(H+1,Vec(N));
        vector<Vec> tape(m+2,Vec(N));
        checkpoints.back()[terminal]=1.;
        Vec prev(N),tmp(N);
        for(int y=H-1;y>=0;y--){
            prev=checkpoints[y+1];
            for(auto it=gates[y].rbegin();it!=gates[y].rend();++it){
                M.reverse(prev,tmp,*it);
                prev.swap(tmp);
            }
            if(y==H/2)filter(prev);
            checkpoints[y]=prev;
        }
        double Z=checkpoints[0][initial];assert(Z>0.);
        prev.assign(N,0.);prev[initial]=1.;
        vector<Sample> samples(draws,{initial,string(W*H,'0')});
        Vec field(W*H);
        for(int y=0;y<H;y++){
            int h=int(gates[y].size());
            if(y==H/2)filter(prev);
            tape[h].swap(checkpoints[y+1]);
            for(int p=h-1;p>=1;p--)M.reverse(tape[p+1],tape[p],gates[y][p]);
            for(int p=0;p<h;p++){
                M.forward(prev,tmp,tape[p+1],gates[y][p],&field[W*y],samples,y,rng);
                prev.swap(tmp);
            }
        }
        assert(abs(prev[terminal]/Z-1)<1e-11);
        cout<<Z/(s?x:1.);
        for(double v:field)cout<<" "<<v/Z;
        cout<<"\n";
        for(auto& z:samples){assert(z.index==terminal);cout<<z.out<<"\n";}
        cout.flush();
    }
    return cin.eof()?0:1;
}
