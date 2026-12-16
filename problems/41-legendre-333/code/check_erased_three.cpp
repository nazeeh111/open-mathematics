// Independent audit of the exception test. Entire 111-coordinate vectors,
// full indexed domains, no permutation quotient. Uses all 55 lag pairs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
#include <set>
using namespace std;
using U=uint64_t;
using V=array<int,111>;
using M=array<int,18>;
using T=array<int,3>;
using G=array<int,55>;
static void require(bool p){if(!p){cerr<<"invalid computation\n";exit(2);}}
static int mod(int n,int p){return (n%p+p)%p;}
static int y[37],which[37],at[13],budget;
static U stats[6];
static int crt(int t,int j){return (37*t+75*j)%111;}
static int bilinear(const V& a,const V& d,int h){
    int s=0;
    for(int i=0;i<111;i++)
        s+=a[i]*(d[(i+h)%111]+d[(i+111-h)%111]);
    return s;
}
static M relation(const V& a,const V& d){
    M s;
    for(int j=1;j<=18;j++)s[j-1]=mod(bilinear(a,d,crt(1,j))-bilinear(a,d,crt(2,j)),3);
    return s;
}
static G equations(const V& x,const V& d){
    G v{};
    for(int h=1;h<=55;h++){
        v[h-1]=bilinear(x,d,h);
        for(int i=0;i<111;i++)v[h-1]+=3*d[i]*d[(i+h)%111];
    }
    return v;
}
static V direction(int i,int t,int u){
    V x{};
    for(int j=0;j<37;j++)if(which[j]==i)x[crt(t,j)]=1,x[crt(u,j)]=-1;
    return x;
}
static vector<pair<int,M>> pivot;
static void reduce3(M& r){
    for(auto& [k,u]:pivot){
        int c=r[k];
        if(c)for(int i=0;i<18;i++)r[i]=mod(r[i]-c*u[i],3);
    }
}
static bool add3(M r){
    reduce3(r);
    for(int i=0;i<18;i++)if(r[i]){
        int c=r[i];for(int& t:r)t=t*c%3;
        pivot.push_back({i,r});return true;
    }
    return false;
}
struct Option {
    int cost,key;
    int change[2]={-1,-1};
    V x,d;
};
static vector<Option> opts;
static vector<int> domains[13];
static vector<V> dirs;
static vector<M> codes;
static int radix;
static void init(){
    require(bool(cin>>budget));
    for(int i=0;i<37;i++)require(bool(cin>>y[i])&&y[i]%2&&abs(y[i])<=9);
    which[0]=12;
    for(int i=0,j=1;i<36;i++,j=2*j%37){
        which[j]=i%12;
        if(i<12)at[i]=j;
    }
    V Y{},delta{};
    for(int i=0;i<37;i++){
        Y[crt(0,i)]=y[i];
        require((y[10*i%37]-y[i])%6==0);
        delta[crt(0,i)]=(y[10*i%37]-y[i])/6;
    }
    for(int i=0;i<13;i++)for(int u:{0,1})add3(relation(direction(i,u,2),delta));
    stats[0]=pivot.size();
    for(int i=0;i<13;i++){
        map<V,set<V>> groups;
        int k=at[i],n=i==12?1:3;
        for(int id=0;id<64;id++){
            V x{};
            bool ok=true;
            int cnt=0;
            for(int r=0;r<3;r++){
                int a=((id>>(2*r))&3)-2;
                x[crt(r,k)]=a;cnt+=1+2*a;
            }
            if(cnt!=y[k])continue;
            // At each other column only coordinates with residue zero can vary.
            int l=10*k%37,h=10*l%37;
            for(int w=0;w<(n==1?1:64);w++){
                bool pos=ok;
                if(n==3){
                    for(int r=0;r<3;r++){
                        int d=x[crt(r,k)];
                        if(d==-2||d==1){
                            x[crt(r,l)]=(w>>(2*r)&1)?1:-2;
                            x[crt(r,h)]=(w>>(2*r+1)&1)?1:-2;
                        }else{
                            if((w>>(2*r))&3)pos=false;
                            x[crt(r,l)]=x[crt(r,h)]=d;
                        }
                    }
                    if(!pos)continue;
                    for(int j:{l,h}){
                        int u=3;
                        for(int a=0;a<3;a++)u+=2*x[crt(a,j)];
                        if(u!=y[j])pos=false;
                    }
                }
                if(!pos)continue;
                V d{};
                for(int r=0;r<111;r++){
                    int v=x[r*10%111]-x[r];require(v%3==0);
                    d[r]=v/3;
                }
                groups[d].insert(x);
            }
        }
        require(!groups.empty());
        for(auto& [d,values]:groups){
            Option op{};op.x=*values.rbegin();op.d=d;op.cost=10;
            for(auto& u:values){
                int cost=0;
                for(int r=0;r<111;r++)if(which[r%37]==i)cost+=abs(2*u[r]+1)==3;
                op.cost=min(op.cost,cost);
            }
            vector<int> free;
            for(int t=0;t<3;t++){
                int ix=crt(t,k);
                if(any_of(values.begin(),values.end(),[&](const V& v){return v[ix]!=op.x[ix];}))
                    free.push_back(t);
            }
            require(free.size()!=1);
            for(int t=1;t<int(free.size());t++){
                op.change[t-1]=dirs.size();dirs.push_back(direction(i,free[0],free[t]));
            }
            domains[i].push_back(opts.size());
            opts.push_back(op);
            M v=relation(Y,d);
            reduce3(v);
            codes.push_back(v);
        }
    }
    require(domains[12].size()==1);
    pivot.clear();
    // Inject the span of possible remainders into its pivot coordinates.
    for(auto& v:codes)add3(v);
    stats[1]=pivot.size();
    radix=1;
    for(size_t j=0;j<opts.size();j++){
        int z=0,t=1;
        for(auto& m:pivot){z+=t*codes[j][m.first];t*=3;}
        opts[j].key=z;radix=t;
    }
    require(radix<=729);
}
static vector<vector<U>> cross0,units;
static U pack(const G& g){
    U u=0;
    for(int t:g)u=2*u+(t&1);
    return u;
}
static void prepare(){
    int n=opts.size();cross0.resize(n);units.resize(n);
    for(int i=0;i<n;i++){
        auto& u=opts[i];
        cross0[i].resize(n);
        cross0[i][i]=pack(equations(u.x,u.d));
        for(int j=0;j<i;j++){
            auto& v=opts[j];
            G w;
            for(int h=1;h<=55;h++)
                w[h-1]=bilinear(u.x,v.d,h)+bilinear(v.x,u.d,h)+3*bilinear(u.d,v.d,h);
            cross0[i][j]=cross0[j][i]=pack(w);
        }
        for(auto& e:dirs){
            G w;
            for(int h=1;h<=55;h++)w[h-1]=bilinear(e,u.d,h);
            units[i].push_back(pack(w));
        }
    }
}
static int ix[13];
static inline bool consistent(U v,U* a,int n){
    U b[55]{};
    for(int i=0;i<n;i++){
        U t=a[i];
        while(t){
            int k=63-__builtin_clzll(t);
            if(!b[k]){b[k]=t;break;}
            t^=b[k];
        }
    }
    while(v){
        U w=b[63-__builtin_clzll(v)];
        if(!w)return false;
        v^=w;
    }
    return true;
}
static constexpr int p=1009;
static bool checkp(int* id,int n){
    V d{},x{};
    for(int a:ix)for(int j=0;j<111;j++){
        d[j]+=opts[a].d[j];x[j]+=opts[a].x[j];
    }
    int h[55][27]={};
    auto r=equations(x,d);
    for(int k=0;k<55;k++){
        h[k][n]=mod(r[k],p);
        for(int j=0;j<n;j++)h[k][j]=mod(bilinear(dirs[id[j]],d,k+1),p);
    }
    int m=0;
    for(int i=n-1;i>=0;i--){
        int k=m;
        while(k<55&&!h[k][i])k++;
        if(k==55)continue;
        for(int j=0;j<=n;j++)swap(h[k][j],h[m][j]);
        for(int t=m+1;t<55;t++){
            int c=h[t][i];
            if(!c)continue;
            for(int j=0;j<=n;j++)h[t][j]=mod(h[t][j]*h[m][i]-h[m][j]*c,p);
        }
        m++;
    }
    for(int i=m;i<55;i++)if(h[i][n])return false;
    return true;
}
static void visit(){
    stats[2]++;
    U c=0,all[26]{};
    int id[26],k=0;
    for(int i:ix)for(int x:opts[i].change)if(x>=0)id[k++]=x;
    for(int i=0;i<13;i++){
        auto& b=cross0[ix[i]];
        for(int j=0;j<=i;j++)c^=b[ix[j]];
        auto& w=units[ix[i]];
        for(int j=0;j<k;j++)all[j]^=w[id[j]];
    }
    if(!consistent(c,all,k))return;
    stats[3]++;
    if(!checkp(id,k))return;
    stats[4]++;
    if(stats[4]<3){cout<<"check";for(int q:ix)cout<<" "<<q;cout<<endl;}
}
static int table0[729][729];
struct Comb {unsigned short first[6];};
static vector<Comb> sets[729][56];
static int order0[12],remaining[13];
static void enumerate(int i,int key,int w,bool right){
    if(w+remaining[i]>budget)return;
    if(!right&&i==6){
        Comb a;
        for(int k=0;k<6;k++)a.first[k]=ix[order0[k]];
        sets[key][w].push_back(a);return;
    }
    if(i==12){
        int k=table0[key][key];
        for(int t=0;t<=budget-w-remaining[12];t++)for(auto z:sets[k][t]){
            for(int r=0;r<6;r++)ix[order0[r]]=z.first[r];
            visit();
        }
        return;
    }
    int u=order0[i];
    for(int id:domains[u]){
        ix[u]=id;
        enumerate(i+1,table0[key][opts[id].key],w+opts[id].cost,right);
    }
}
int main(){
    init();
    prepare();
    for(int i=0;i<radix;i++)for(int j=0;j<radix;j++)
        for(int t=1;t<radix;t*=3)table0[i][j]+=t*((i/t+j/t)%3);
    for(int i=0;i<12;i++)order0[i]=i;
    sort(order0,order0+12,[](int a,int b){return make_pair(domains[a].size(),a)<make_pair(domains[b].size(),b);});
    int a[12];for(int i=0;i<6;i++){a[i]=order0[2*i];a[6+i]=order0[11-2*i];}
    copy(a,a+12,order0);
    ix[12]=domains[12][0];
    remaining[12]=opts[ix[12]].cost;
    for(int j=11;j>=0;j--){
        int m=10;
        for(int k:domains[order0[j]])m=min(m,opts[k].cost);
        remaining[j]=remaining[j+1]+m;
    }
    enumerate(0,0,0,false);
    enumerate(6,0,0,true);
    cout<<"audit";for(auto v:stats)cout<<" "<<v;cout<<"\n";
}
