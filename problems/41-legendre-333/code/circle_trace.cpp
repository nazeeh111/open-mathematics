// Nonlinear F11 colors. All 54 mixed orbits are screened with integer bounds.
#include <iostream>
#include <ctime>
#include <numeric>
#include <vector>
#include <array>
#include <cstdlib>
#include <algorithm>
#include <cstdint>
#include <set>
using namespace std;
using U=uint64_t;
using Z=int64_t;
static constexpr int R=25846400,scale=500000;
#define need(x) do{if(!(x)){cerr<<"error "<<__LINE__<<endl;exit(2);}}while(false)
static int binof(int x){return x<0?-((-x+scale-1)/scale):x/scale;}
struct Plane{
    int bottom,top,width;
    vector<U> table;
    const U* cap(int h)const{
        int a=min(top,binof(h));
        return a<bottom?nullptr:&table[(a-bottom)*width];
    }
    void init(const vector<int>& data){
        int n=int(data.size());
        width=(n+63)/64;
        bottom=binof(*min_element(data.begin(),data.end()));
        top=binof(*max_element(data.begin(),data.end()));
        table.resize((top+1-bottom)*width);
        for(int j=0;j<n;j++){
            int k=binof(data[j])-bottom;
            table[k*width+j/64]|=U(1)<<(j%64);
        }
        for(int j=width;j<int(table.size());j++)table[j]|=table[j-width];
    }
};

using Tri=array<int,3>;
struct Spec {U v=0;Tri z[18]{};};
struct Blocks {
    int old;
    vector<U> masks;
};
int cs[333],pos[3][37],freq[18];
vector<Blocks> blocks[3];
struct Trial {int profile[5];int idx[3];};
vector<Trial> jobs;
static void input(){
    int n;need(bool(cin>>n)&&n==25846028);
    for(int& x:cs)need(bool(cin>>x)&&abs(x)<=1000000);
    for(int t=0;t<3;t++)for(int j=0;j<36+int(t>0);j++){
        int d;need(bool(cin>>d)&&d%111&&d%3==t);
        pos[t][j]=d;
    }
    set<int> vis;
    for(int k=0;k<18;k++){
        int d=k<6?9*(1<<k):37+9*(1<<(k-6));
        freq[k]=d%333;
        for(int v=0;v<3;v++)for(int h:{1,121,322})for(int m:{1,-1}){
            int r=(d+111*v)*h*m%333;if(r<0)r+=333;
            need(bool(r%37)&&vis.insert(r).second);
        }
    }
    need(vis.size()==324);
    int l;need(bool(cin>>l)&&l==28);
    for(int t=0;t<3;t++){
        int n;need(bool(cin>>n)&&n>0);
        blocks[t].resize(n);
        for(auto& a:blocks[t]){
            int k;need(bool(cin>>a.old>>k)&&k>0&&a.old>0);
            a.masks.resize(k+a.old);
            for(auto& x:a.masks)need(bool(cin>>x)&&!(x>>(36+(t!=0))));
        }
    }
    jobs.resize(l);
    for(int r=0;r<l;r++){
        int id;need(bool(cin>>id)&&id==r);
        for(int& x:jobs[r].profile)need(bool(cin>>x));
        for(int& x:jobs[r].idx)need(bool(cin>>x));
    }
}
static Spec spectrum(int t,U mask){
    Spec s{};s.v=mask;
    for(int k=0;k<18;k++){
        for(int v=0;v<3;v++)s.z[k][v]=t?0:-2*cs[111*v];
        for(U a=mask;a;a&=a-1){
            int p=pos[t][__builtin_ctzll(a)];
            for(int r=0,d=p*freq[k]%333;r<3;r++,d=d*121%333)
                for(int v=0;v<3;v++)s.z[k][v]-=2*cs[(d+111*v)%333];
        }
    }
    return s;
}
struct Run {
    vector<Spec> component[3];
    int old[3]{};
    Plane cap[18][6];
    U visits=0,hits=0;
    void prepare(int id){
        for(int t=0;t<3;t++){
            auto& a=blocks[t].at(jobs[id].idx[t]);
            old[t]=a.old;
            for(auto mask:a.masks)component[t].push_back(spectrum(t,mask));
        }
        for(int k=0;k<18;k++){
            vector<int> data[6];
            for(auto& v:component[2]){
                int a=v.z[k][0],b=v.z[k][1];
                int e=0;
                for(int h:{a,-a,b,-b,a+b,-a-b})data[e++].push_back(h);
            }
            for(int t=0;t<6;t++)cap[k][t].init(data[t]);
        }
    }
    void pair(int i,int j,bool brute){
        const auto& x=component[0][i];const auto& y=component[1][j];
        auto& tail=component[2];
        int n=int(tail.size());
        int first=(i<old[0]&&j<old[1])?old[2]:0;
        visits+=n-first;
        const U* use[108];int m=0,hi=0,top=-1000000000;
        int a[54],b[54];
        for(int k=0;k<18;k++){
            int u[3],v[3],w[3];
            for(int t=0;t<3;t++){
                int r=(3-t)%3;
                u[t]=a[3*k+t]=x.z[k][t]+y.z[k][r];
                v[t]=b[3*k+t]=x.z[k][(t+1)%3]+y.z[k][(r+1)%3];
                w[t]=u[t]+v[t];
            }
            if(brute)continue;
            int t=0;
            for(auto q:{u,v,w}){
                int l=min({q[0],q[1],q[2]}),h=max({q[0],q[1],q[2]});
                for(int d:{h,-l}){
                    auto& p=cap[k][t++];
                    if(R-d>=p.top*scale)continue;
                    auto z=p.cap(R-d);
                    if(!z)return;
                    if(d>top){hi=m;top=d;}
                    use[m++]=z;
                }
            }
        }
        if(m)swap(use[0],use[hi]);
        for(int j0=first/64;j0*64<n;j0++){
            U f=m?use[0][j0]:~U(0);
            for(int k=1;k<m&&f;k++)f&=use[k][j0];
            if(j0==first/64)f&=~U(0)<<(first%64);
            if(n-j0*64<64)f&=(U(1)<<(n-j0*64))-1;
            for(;f;f&=f-1){
                int h=64*j0+__builtin_ctzll(f);
                const auto& z=tail[h];
                int t=0;
                for(;t<54;t++){
                    Z r=a[t]+z.z[t/3][0],s=b[t]+z.z[t/3][1];
                    if(4*(r*r+r*s+s*s)>3*Z(R)*R)break;
                }
                if(t==54){
                    need(h>=first&&h<n);
                    cout<<"row "<<x.v<<" "<<y.v<<" "<<z.v<<"\n";
                    hits++;
                }
            }
        }
    }
    void run(int id,int start,int finish,bool brute){
        clock_t t=clock();
        prepare(id);
        if(finish<0)finish=int(component[0].size());
        need(0<=start&&start<finish&&finish<=int(component[0].size()));
        for(int i=start;i<finish;i++)for(int j=0;j<int(component[1].size());j++)pair(i,j,brute);
        cout<<"done "<<id<<" "<<start<<" "<<finish<<" "<<visits<<" "<<hits<<endl;
        cerr<<id<<" "<<double(clock()-t)/CLOCKS_PER_SEC<<endl;
    }
};
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    input();
    for(int j=1;j<argc;j++){
        int x=atoi(argv[j]);
        if(x<0){Run job;job.run(-1-x,0,2,true);}
        else {Run job;job.run(x,0,-1,false);}
    }
}
