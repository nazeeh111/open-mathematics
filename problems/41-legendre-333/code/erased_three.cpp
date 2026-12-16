// A projected row, fixed modulo three up to translation.
// Enumerate the differences D=(sigma B-B)/6 and solve for the orbit means.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <map>
#include <numeric>
#include <ctime>
using namespace std;
using U=uint64_t;
using T=array<int,3>;
using Raw=array<T,37>;
using Pattern=array<T,3>;
static void check(bool val){if(!val){cerr<<"bad data\n";exit(2);}}
static constexpr int N=10007;
static int inv[N];
struct Part {
    int id,i,wt,key;
    Pattern pat{};
    int perm[6]{};
    vector<T> opts;  // first column in coordinates P=(B-1)/2
    Raw a{};
    vector<pair<int,int>> vars;
};
using Vec=array<int,36>;
struct Gap{
    U bits=0;
    Vec v{};
};
static int Y[37],anchor[13],ix[37],lim,terms,range0;
static vector<Part> data0;
static vector<int> domain[13];
static int base[13][3][3];
static vector<Raw> all;
static vector<vector<Gap>> gap;
static vector<vector<U>> bits;
static unsigned cost[13];
static int mod(int n){return (n%N+N)%N;}
static Gap difference(const Raw& a,const Raw& b,bool both){
    int val[37]={};
    for(int i=0;i<37;i++)for(int t=0;t<3;t++)if(a[i][t]){
        for(int j=0;j<37;j++){
            val[(j+37-i)%37]+=a[i][t]*b[j][(t+1)%3];
            if(both)val[(i+37-j)%37]+=a[i][t]*b[j][(t+2)%3];
        }
    }
    Gap w;
    for(int i=1;i<37;i++){
        int d=val[10*i%37]-val[i];
        check(d%3==0);
        w.v[i-1]=d/3;
        if(w.v[i-1]%2)w.bits|=U(1)<<(i-1);
    }
    return w;
}
static void setup(){
    for(int i=1;i<N;i++)inv[i]=i==1?1:mod(-inv[N%i]*(N/i));
    for(int i=1;i<N;i++)check(inv[i]*i%N==1);
    check(bool(cin>>lim>>terms)&&0<=terms&&terms<=6&&0<=lim&&lim<=55);
    range0=1;for(int i=0;i<terms;i++)range0*=3;
    for(int& t:Y)check(bool(cin>>t)&&t%2&&abs(t)<=9);
    ix[0]=12;
    for(int i=0,j=1;i<36;i++,j=2*j%37){
        ix[j]=i%12;
        if(i<12)anchor[i]=j;
    }
    for(int i=0;i<13;i++){
        int count;check(bool(cin>>count)&&count>0&&count<=64);
        cost[i]=100;
        while(count--){
            Part a{};a.id=int(data0.size());a.i=i;
            cin>>a.wt>>a.key;
            check(0<=a.key&&a.key<range0);
            for(auto& t:a.pat)for(int& z:t)cin>>z;
            int m;cin>>m;check(m>=1&&m<=12);
            int low=7;
            while(m--){
                T v{};
                int u=0,w=0;
                for(int& d:v){
                    cin>>d;
                    check(abs(d)<=3&&d%2);
                    u+=d;w+=abs(d)==3;
                    d=(d-1)/2;
                }
                check(bool(cin)&&u==Y[anchor[i]]);
                low=min(low,w);
                a.opts.push_back(v);
            }
            check(low==a.wt);
            cost[i]=min(cost[i],unsigned(a.wt)*(i==12?1:3));
            int last=-1;
            for(int j=0;j<3;j++){
                bool v=false;
                for(auto t:a.opts)v|=t[j]!=a.opts[0][j];
                if(v)last=j;
            }
            for(int j=0;j<last;j++){
                bool v=false;
                for(auto t:a.opts)v|=t[j]!=a.opts[0][j];
                if(v)a.vars.push_back({j,last});
            }
            T v=a.opts[0];
            int h=anchor[i];
            for(int k=0;k<3;k++){
                a.a[h]=v;
                for(int j=0;j<3;j++){
                    check(-2<=v[j]&&v[j]<=1);
                    v[j]+=3*a.pat[k][j];
                }
                h=h*10%37;
            }
            check(v==a.opts[0]);
            domain[i].push_back(a.id);
            data0.push_back(a);all.push_back(a.a);
        }
    }
    check(domain[12].size()==1);
    for(Part& a:data0){
        T s={0,1,2};
        int p=0;
        do{
            auto d=a.pat;
            for(int i=0;i<3;i++)for(int j=0;j<3;j++)d[i][j]=a.pat[i][s[j]];
            int z=-1;
            for(int h:domain[a.i])if(data0[h].pat==d)z=h;
            check(z>=0);a.perm[p++]=z;
        }while(next_permutation(s.begin(),s.end()));
    }
    for(int i=0;i<13;i++)for(int j=0;j<3;j++)for(int k=j+1;k<3;k++){
        Raw a{};
        for(int h=0;h<37;h++)if(ix[h]==i)a[h][j]=1,a[h][k]=-1;
        base[i][j][k]=int(all.size());all.push_back(a);
    }
    gap.assign(data0.size(),vector<Gap>(all.size()));
    bits.assign(data0.size(),vector<U>(all.size()));
    for(size_t i=0;i<data0.size();i++)for(size_t j=0;j<all.size();j++){
       Gap v=difference(all[i],all[j],i!=j);
       gap[i][j]=v;bits[i][j]=v.bits;
    }
}
static U stat[6],mult0;
static int set0[13],cols[26];
static int matrix0[36][27],L;
static void linear(){
    Vec rhs{};
    for(int i=0;i<13;i++){
        auto& row=gap[set0[i]];
        for(int j=0;j<=i;j++){
            auto& f=row[set0[j]].v;
            for(int t=0;t<36;t++)rhs[t]-=f[t];
        }
    }
    for(int t=0;t<36;t++)matrix0[t][L]=mod(rhs[t]);
    for(int k=0;k<L;k++){
        Vec v{};
        for(int i=0;i<13;i++){
            auto& f=gap[set0[i]][cols[k]].v;
            for(int j=0;j<36;j++)v[j]+=f[j];
        }
        for(int t=0;t<36;t++)matrix0[t][k]=mod(v[t]);
    }
    int piv=0;
    for(int i=0;i<L;i++){
       int j=piv;
       while(j<36&&!matrix0[j][i])j++;
       if(j==36)continue;
       int iv=inv[matrix0[j][i]];
       for(int k=i;k<=L;k++){
          swap(matrix0[j][k],matrix0[piv][k]);
          matrix0[piv][k]=matrix0[piv][k]*iv%N;
       }
       for(int r=piv+1;r<36;r++)if(matrix0[r][i]){
           int z=matrix0[r][i];
           for(int k=i;k<=L;k++)matrix0[r][k]=mod(matrix0[r][k]-z*matrix0[piv][k]);
       }
       ++piv;
    }
    for(int t=piv;t<36;t++)if(matrix0[t][L])return;
    ++stat[3];
}
static void analyze(){
    ++stat[1];stat[4]+=mult0;
    set0[12]=domain[12][0];
    U b=0,a[26]={};
    L=0;
    for(int i=0;i<13;i++){
        auto& r=data0[set0[i]];
        for(auto [j,k]:r.vars)cols[L++]=base[i][j][k];
    }
    for(int i=0;i<13;i++){
        const auto& w=bits[set0[i]];
        for(int j=0;j<=i;j++)b^=w[set0[j]];
        for(int k=0;k<L;k++)a[k]^=w[cols[k]];
    }
    U piv[36]={};
    for(int i=0;i<L;i++){
        U w=a[i];
        while(w){
            int j=__builtin_ctzll(w);
            if(!piv[j]){piv[j]=w;break;}
            w^=piv[j];
        }
    }
    while(b){
        U z=piv[__builtin_ctzll(b)];
        if(!z)return;
        b^=z;
    }
    ++stat[2];stat[5]+=mult0;
    linear();
}
static int order0[12],nextcost[13],add[729][729];
static int plus3(int x,int y){
    int t=0;
    for(int j=1;j<range0;j*=3)t+=j*((x/j+y/j)%3);
    return t;
}
static int neg3(int x){
    int t=0;for(int j=1;j<range0;j*=3)t+=j*((3-x/j%3)%3);
    return t;
}
struct Small {unsigned short a[6],mult;};
static vector<Small> bins[729][19];
static void enumerate(int i,int n,int sum,bool left){
    if(n+nextcost[i]>lim)return;
    if(i==6&&left){
        int stabilizer=1;
        for(int h=1;h<6;h++){
            int k=0;
            for(;k<6;k++){
                int j=set0[order0[k]];
                if(data0[j].perm[h]!=j)break;
            }
            if(k==6)stabilizer++;
            else{
                int j=set0[order0[k]];
                if(data0[j].perm[h]<j)return;
            }
        }
        Small a;check(6%stabilizer==0);a.mult=6/stabilizer;
        for(int k=0;k<6;k++)a.a[k]=set0[order0[k]];
        bins[sum][n/3].push_back(a);
        stat[0]++;
        return;
    }
    if(i==12){
        int b=neg3(sum);
        for(int j=0;j<=(lim-n-int(cost[12]))/3;j++)for(const Small& a:bins[b][j]){
            for(int k=0;k<6;k++)set0[order0[k]]=a.a[k];
            mult0=a.mult;analyze();
        }
        return;
    }
    int p=order0[i];
    for(int h:domain[p]){
        const auto& u=data0[h];
        set0[p]=h;
        enumerate(i+1,n+3*u.wt,add[sum][u.key],left);
    }
}
int main(){
    setup();check(range0<=729);
    for(int i=0;i<range0;i++)for(int j=0;j<range0;j++)add[i][j]=plus3(i,j);
    int mask=0;U few=~U(0);
    for(int m=0;m<4096;m++)if(__builtin_popcount(unsigned(m))==6){
        U a=1,b=1;
        for(int k=0;k<12;k++)(m>>k&1?a:b)*=domain[k].size();
        if(a+b<few)few=a+b,mask=m;
    }
    int n=0;
    for(int i=0;i<2;i++)for(int k=0;k<12;k++)if((mask>>k&1)==i)order0[n++]=k;
    nextcost[12]=cost[12];
    for(int i=11;i>=0;--i)nextcost[i]=nextcost[i+1]+cost[order0[i]];
    enumerate(0,0,0,true);
    check(lim<=55);
    enumerate(6,0,0,false);
    cout<<"done";for(auto x:stat)cout<<" "<<x;cout<<"\n";
}
