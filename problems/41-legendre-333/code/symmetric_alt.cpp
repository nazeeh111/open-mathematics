// Independent real-spectrum sieve. Use products of two real transforms,
// normalize at r=1 instead of r=0, and group inequalities by column.
// The input rounded cosines are independently bracketed by a polynomial
// recurrence in symmetric_check.py.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using Z=int64_t;
using U=uint64_t;
using P=array<int,5>;
constexpr int D=1000000;
int C[333],h,N;
struct DFT {
    int z;
    short q[9][5];
    Z a[9][5];
};
struct Filter {
    U val[2];
    void put(int i){val[i/64]|=U(1)<<(i%64);}
};
static Filter up[9][601];
static void require(bool s){if(!s)exit(2);}
int cl[37],initial[37],indices[37];

int bits(int z,int u){
    int result=0;
    for(int i=1;i<37;++i)
        if(z&(1<<cl[i*u%37]))result|=1<<indices[i];
    return result;
}
vector<DFT> list_for(int r,int total){
    vector<DFT> ans;
    // Enumerate by subsets of the orbit representatives in increasing
    // order of their least positive elements, determining the center.
    for(int z=0;z<(1<<N);++z){
        int c=total;
        for(int j=1;j<37;++j)c-=((z>>cl[j])&1)?1:-1;
        if(c*c!=1)continue;
        if(r==1){
            bool least=true;
            for(int a=2;a<37;++a)if(bits(z,1)>bits(z,a))least=false;
            if(!least)continue;
        }
        DFT v{};
        v.z=z;
        for(int k=0;k<N;++k){
            Z value=c*D;
            for(int j=1;j<37;++j)
                value+=((z&(1<<cl[j]))?1:-1)*C[9*(j*initial[k]%37)];
            for(int s=0;s<=4;++s){
                Z p=value*(r?2*C[37*(s*r%9)]:D);
                v.a[k][s]=p;
                Z q=(8*abs(p)+Z(D)*D/2)/(Z(D)*D);
                v.q[k][s]=short(p<0?-q:q);
            }
        }
        ans.push_back(v);
    }
    return ans;
}
struct Pair {short value[9][5];int i,j;};
static vector<Pair> combine(const vector<DFT>& a,const vector<DFT>& b){
    vector<Pair> result;
    for(int i=0;i<int(a.size());++i)for(int j=0;j<int(b.size());++j){
        Pair c{};c.i=i;c.j=j;
        for(int k=0;k<N;++k)for(int s=0;s<5;++s)c.value[k][s]=a[i].q[k][s]+b[j].q[k][s];
        result.push_back(c);
    }
    return result;
}
static inline int index_for(int u){return min(600,max(0,u+300));}
int main(int argc,char** argv){
    if(argc!=7)return 1;
    h=atoi(argv[1]);require(h==4||h==6);
    int unused;cin>>unused;
    for(int& n:C){cin>>n;require(bool(cin)&&-D<=n&&n<=D);}
    vector<int> group=h==4?vector<int>{1,6,31,36}:vector<int>{1,10,11,26,27,36};
    fill(cl,cl+37,-1);
    for(int j=1;j<=36;++j)if(cl[j]<0){
        initial[N]=j;
        for(int u:group)cl[j*u%37]=N;
        N++;
    }
    require(N*h==36);
    for(int k=0,j=1;k<36;++k,j=2*j%37)indices[j]=k%N;
    array<vector<DFT>,5> a;
    for(int r=0;r<=4;++r){
        a[r]=list_for(r,atoi(argv[2+r]));
        require(!a[r].empty()&&a[r].size()<=128);
    }
    const auto p=combine(a[1],a[4]),q=combine(a[2],a[3]);
    for(int k=0;k<N;++k)for(int i=0;i<int(a[0].size());++i){
        int v=a[0][i].q[k][0];require(-300<v&&v<300);
        for(int j=v+300;j<=600;++j)up[k][j].put(i);
    }
    int hits=0,keep=0;
    set<P> canonical;
    for(auto& x:p)for(auto& y:q){
        U u=~U(0),v=~U(0);
        for(int k=0;k<N;++k){
            int mx=-10000,mn=10000;
            for(int s=0;s<5;++s){
                int z=x.value[k][s]+y.value[k][s];
                mx=max(mx,z);mn=min(mn,z);
            }
            auto high=up[k][index_for(209-mx)],low=up[k][index_for(-210-mn)];
            u&=high.val[0]&~low.val[0];v&=high.val[1]&~low.val[1];
            if(!(u|v))break;
        }
        if(!(u|v))continue;
        for(int i=0;i<int(a[0].size());++i){
            if(!((i<64?u:v)>>(i%64)&1))continue;
            ++hits;
            int m[5]={i,x.i,y.i,y.j,x.j};
            bool ok=true;
            for(int k=0;k<N;++k)for(int s=0;s<=4;++s){
                Z z=0;
                for(int t=0;t<5;++t)z+=a[t][m[t]].a[k][s];
                if(abs(z)>25847000000000LL)ok=false;
            }
            if(!ok)continue;
            ++keep;
            P best;
            for(int t=1;t<37;++t){
                P w;
                for(int j=0;j<5;++j)w[j]=bits(a[j][m[j]].z,t);
                if(t==1||w<best)best=w;
            }
            canonical.insert(best);
        }
    }
    for(auto& w:canonical){
        cout<<"row";for(int t:w)cout<<" "<<t;cout<<"\n";
    }
    for(int j=1;j<=6;++j)cout<<argv[j]<<" ";
    cout<<"full "<<p.size()*q.size()*a[0].size()<<" eighth "<<hits<<" remaining "<<keep<<"\n";
}
