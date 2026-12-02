// Enumerate all ways to add a distinguished vertex to each sampled tournament.
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using Rows=array<unsigned,15>;
using Matrix=array<array<int64_t,15>,15>;

void grow(const Rows& rows,Matrix& p,int s,int v,unsigned free){
    for(unsigned b=rows[v]&free;b;b&=b-1){
        int w=__builtin_ctz(b);
        ++p[s][w];grow(rows,p,s,w,free^(1u<<w));
    }
}

int main(){
    mt19937 rng(59013);
    for(int n=5;n<=13;++n){
        unsigned all=(1u<<n)-1;
        for(int trial=0;trial<15000;++trial){
            Rows r{};
            for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
                if(int(rng()%17)<1+trial%16)r[i]|=1u<<j;
                else r[j]|=1u<<i;
            }
            Matrix p{};
            for(int s=0;s<n;++s)grow(r,p,s,s,all^(1u<<s));
            array<int64_t,15> out{};
            for(int u=0;u<n;++u)for(int v=0;v<n;++v)out[u]+=p[u][v];
            vector<int64_t> f(all+1);
            for(unsigned x=1;x<=all;++x){
                int u=__builtin_ctz(x);
                unsigned y=x&(x-1);
                f[x]=f[y]+out[u];
                for(unsigned b=y;b;b&=b-1){
                    int v=__builtin_ctz(b);f[x]-=p[u][v]+p[v][u];
                }
            }
            for(unsigned x=1;x<all;++x)if(f[x]){
                bool stable=true;
                for(int i=0;i<n && stable;++i)stable=f[x]<=f[x^(1u<<i)];
                if(stable){
                    cout<<"base "<<n<<" trial "<<trial<<" pivot_mask "<<x<<" cut "<<f[x]<<" rows";
                    for(int i=0;i<n;++i)cout<<' '<<r[i];
                    cout<<endl;return 0;
                }
            }
        }
        cout<<"completed "<<n<<endl;
    }
}
