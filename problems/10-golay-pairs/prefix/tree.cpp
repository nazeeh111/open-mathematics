// Prefix tree over a single prime field. Only a nonsingular prefix can
// give a primitive filter. Test continuation before cancelling a gcd.
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
using std::array;
using std::cout;
using std::runtime_error;
using Count=uint64_t;
using State=uint32_t;
using Vec=array<int16_t,16>;
using Key=array<int16_t,17>;

struct Search {
    int d,p,lambda;
    State keep;
    int inv[80]={}, a[17], b[17], imp[17][4];
    Vec basis[17][17]; // at depth j the affine space has d-j directions
    Count attempts=0, unique=0, extended=0, endpoints=0, walked=0;
    std::map<Key,int> found;
    std::vector<std::pair<State,int>> work;
    std::unordered_set<State> seen;
    constexpr static int quick=24;
    std::pair<State,int> small[quick];

    int res(int x) const {x%=p;return x<0?x+p:x;}

    bool primitive(const Key& w) const {
        int l=d,r=d;
        Key x=w,y=w;
        std::reverse(y.begin(),y.begin()+d+1);
        while(r>0){
            int f=inv[y[r]];
            for(int j=l;j>=r;--j){
                int coefficient=res(f*x[j]);
                for(int k=0;k<=r;k++)x[j-r+k]=res(x[j-r+k]-coefficient*y[k]);
            }
            std::swap(x,y);
            l=r;
            do {--r;} while(r>=0 && y[r]==0);
        }
        return r==0;
    }
    bool closed(State state)const{
        for(int i=2;i<=d;i++){
            State h=state;
            int sum=0;
            for(int j=i;j<=d;j++,h>>=2)sum+=imp[j][h&3];
            if(res(sum))return false;
        }
        return true;
    }
    int residual(State h)const{
        int v=0;
        for(int j=1;j<=d;j++,h>>=2)v+=imp[j][h&3];
        return res(v);
    }
    // The first few histories use linear lookup. Switch to a hash set
    // when this buffer fills, without imposing any cutoff on the graph.
    int finish(State start, int s0){
        int used=1;
        small[0]={start,d};
        bool large=false;
        for(int i=0;i<used;i++){
            ++walked;
            if (used>2000000000) throw runtime_error("history count overflow");
            auto [state,length]=large?work[i]:small[i];
            int u=i?residual(state):s0;
            if(!u && closed(state))return length;
            for(int j=0;j<4;j++){
                if(u!=imp[0][j])continue;
                State h=((state<<2)|j)&keep;
                if(!large){
                    int t=0;while(t<used && small[t].first!=h)++t;
                    if(t<used)continue;
                    if(used<quick){small[used++]={h,length+1};continue;}
                    large=true;
                    work.assign(small,small+used);
                    seen.clear();
                    for(int v=0;v<used;v++)seen.insert(small[v].first);
                }
                if(seen.insert(h).second){work.emplace_back(h,length+1);used++;}
            }
        }
        return 0;
    }
    void candidate(const Vec& w,State h){
        ++unique;
        int v= -lambda*lambda*b[0]+a[0];
        for(int j=1;j<d;j++)v+=a[d-j]*w[d-j]-lambda*b[d-j]*w[j];
        v=res(v);
        if(v!=0 && v!=2*lambda && v!=p-2*lambda)return;
        ++extended;
        Key k{};
        for(int j=0;j<d;j++)k[j]=w[j];
        k[d]=lambda;
        for(int j=1;j<=d;j++){
            int u=k[d-j],s=lambda*k[j];
            imp[j][0]=u-s;
            imp[j][1]=-u-s;
            imp[j][2]=u+s;
            imp[j][3]=-u+s;
        }
        int l=finish(h,v);
        if(!l)return;
        ++endpoints;
        if(!primitive(k))return;
        auto t=found.emplace(k,l);
        t.first->second=std::min(t.first->second,l);
    }
    // Inner products with the next constraint. Its constant term
    // from the new signs is lambda*(a_j-b_j).
    static int inner(const Vec& x,const Vec& y){
        int sum=0;
        for(int i=0;i<16;i++)sum+=x[i]*y[i];
        return sum;
    }
    template<int P>
    static Vec updated(const Vec& x,int f,const Vec& y){
        Vec out;
        for(int i=0;i<16;i++)out[i]=(x[i]+f*y[i])%P;
        return out;
    }
    template<int P>
    void visit(int j,const Vec& point, State history){
        ++attempts;
        Vec row{};
        for(int i=1;i<=j;i++){
            row[d-i]+=a[j-i];
            row[i]-=lambda*b[j-i];
        }
        int z[16],pivot=-1;
        for(int t=0;t<d-j;t++){
            z[t]=res(inner(row,basis[j][t]));
            if(z[t])pivot=t;
        }
        if(pivot<0)return;
        auto adjust=updated<P>(Vec{},inv[z[pivot]],basis[j][pivot]);
        for(int t=0,r=0;t<d-j;t++)if(t!=pivot)
            basis[j+1][r++]=updated<P>(basis[j][t],p-z[t],adjust);
        int v=res(inner(row,point));
        for(unsigned l=0;l<4;l++){
            if(j==1 && d%2==0 && (l&1))continue;
            a[j]=1-2*int(l&1);b[j]=1-int(l&2);
            int f=imp[0][l]-v;if(f<0)f+=p;
            auto u=updated<P>(point,f,adjust);
            State h=(history<<2)|l;
            if(j+1==d)candidate(u,h);
            else visit<P>(j+1,u,h);
        }
    }
    template<int P>void run(int r){
        if(r<2||r>16)throw runtime_error("degree");
        d=r;p=P;
        keep=~State(0)>>(32-2*d);
        lambda=1;
        while(res(lambda*lambda+1))++lambda;
        if(2*lambda>=p)throw runtime_error("root");
        for(int i=1;i<p;i++){
            for(int j=1;j<p;j++)if(res(i*j)==1)inv[i]=j;
            if(!inv[i])throw runtime_error("field");
        }
        imp[0][0]=imp[0][3]=0;
        imp[0][1]=2*lambda;
        imp[0][2]=p-2*lambda;
        std::fill_n(basis[1],d-1,Vec{});
        for(int i=1;i<d;i++)basis[1][i-1][i]=1;
        a[0]=b[0]=1;
        Vec init{};init[0]=1;
        visit<P>(1,init,0);
        for(auto& [w,len] : found){
            cout<<"word "<<d<<' '<<p<<' '<<len;
            for(int j=0;j<=d;j++)cout<<' '<<w[j];
            cout<<'\n';
        }
        cout<<"group "<<d<<' '<<p<<' '<<lambda<<' '<<attempts<<' '<<unique<<' '
            <<extended<<' '<<walked<<' '<<endpoints<<' '<<found.size()<<std::endl;
    }
};

int main(int argc,char** argv){
    if(argc<4)return 1;
    int lo=std::stoi(argv[1]),hi=std::stoi(argv[2]);
    for(int d=lo;d<=hi;d++)
        for(int i=3;i<argc;i++){
            int prime=std::stoi(argv[i]);
            auto start=std::clock();
            Search s;
            switch(prime){
                case 5:s.run<5>(d);break;
                case 13:s.run<13>(d);break;
                case 17:s.run<17>(d);break;
                case 29:s.run<29>(d);break;
                case 37:s.run<37>(d);break;
                case 41:s.run<41>(d);break;
                case 53:s.run<53>(d);break;
                case 61:s.run<61>(d);break;
                default:throw runtime_error("prime");
            }
            std::cerr<<d<<' '<<prime<<' '<<(std::clock()-start)/double(CLOCKS_PER_SEC)<<std::endl;
        }
}
