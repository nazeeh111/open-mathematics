// Independent equations for symmetries on disagreements.
// Solve for the inverse on the orbit space. Accumulate the lag equations
// by incident edges. Check possible solutions by negative supports.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
constexpr int N=333,H=166;
using Mask=uint32_t;
using Bits=bitset<168>;
using Perm=array<int,29>;
using Matrix=array<Bits,167>;
struct Stats{
    uint64_t rows,no,inverse,parity,fail,accept;
    int dimension;
    uint64_t signs,balanced,hits;
};
static Stats totals;
static void require(bool flag){if(!flag)abort();}
static int absindex[N],label[N],n;
static vector<int> orbit[29];
static set<Perm> perms;
static Mask products[29][29];
static void init(int g){
    int v=g>=6?1:g%3==0?1:g%3==1?4:7;
    int t=(37*v+297*(g<3?16:g<6?8:g==6?27:6))%N;
    set<int> group;
    for(int a=1;!group.count(a);a=a*t%N){
        for(int b:{1,(g>=6?112:1),(g>=6?223:1)}){
            group.insert(a*b%N);
            group.insert(N-a*b%N);
        }
    }
    require(group.size()==(g<3?18:g==6?36:24));
    for(int i=0;i<N;i++){absindex[i]=min(i,N-i);label[i]=-1;}
    vector<int> order;
    for(int i=1;i<N;i++)if(g!=7||i%37)order.push_back(i);
    if(g==7)for(int i=37;i<N;i+=37)order.push_back(i);
    for(int j:order)if(label[j]<0){
        require(n<29);
        set<int> xs;
        for(int a:group)xs.insert(j*a%N);
        for(int x:xs){
            require(label[x]<0);
            label[x]=n;
            orbit[n].push_back(x);
        }
        n++;
    }
    const int dims[]={22,20,20,19,17,17,20,29};
    require(n==dims[g]);
    for(int a=1;a<N;a++)if(gcd(a,N)==1){
        Perm p{};
        for(int i=0;i<n;i++)p[label[orbit[i][0]*a%N]]=i;
        perms.insert(p);
    }
    require(perms.size()*group.size()==216);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        int s[N]={};
        for(int x:orbit[i])for(int y:orbit[j])s[(x+y)%N]^=1;
        require(!s[0]);
        for(int k=0;k<n;k++){
            int b=s[orbit[k][0]];
            for(int u:orbit[k])require(s[u]==b);
            products[i][j]|=Mask(b)<<k;
        }
    }
}
static bool least(Mask bound,Mask x){
    for(auto& p:perms){
        for(int j=n-1;j>=0;j--){
            int a=(bound>>j)&1,b=(x>>p[j])&1;
            if(a>b)return false;
            if(a<b)break;
        }
    }
    return true;
}
static Mask times(Mask x,Mask y){
    Mask v=0;
    for(int j=0;j<n;j++)if(x>>j&1)
        for(int i=0;i<n;i++)if(y>>i&1)v^=products[i][j];
    return v;
}
static Mask reciprocal(Mask x){
    Mask p[29]={},arg[29]={};
    for(int j=0;j<n;j++){
        Mask u=1u<<j,t=0;
        for(int k=0;k<n;k++)if(x>>k&1)t^=products[j][k];
        while(t){
            int h=__builtin_ctz(t);
            if(!p[h]){p[h]=t;arg[h]=u;break;}
            u^=arg[h];t^=p[h];
        }
        // The target is the identity of the even-weight algebra.
        // A nontrivial kernel therefore rules out an inverse.
        if(!t)return 0;
    }
    Mask e=0,z=(1u<<n)-1;
    while(z){
        int j=__builtin_ctz(z);
        z^=p[j];e^=arg[j];
    }
    require(times(x,e)==(1u<<n)-1);
    return e;
}
struct System{
    Matrix pivots{};
    bool add(Bits v){
        int j=0;
        while(j<=H){
            if(!v[j]){++j;continue;}
            if(!pivots[j][j]){
                pivots[j]=v;
                return true;
            }
            v^=pivots[j];
            j++;
        }
        return !v[167];
    }
    Bits solve(unsigned k) const{
        Bits v;v.set(167);
        for(int i=H;i>=0;i--){
            if(pivots[i][i])v.set(i,(pivots[i]&v).count()&1);
            else{v.set(i,k&1);k>>=1;}
        }
        require(k==0);
        return v;
    }
};
static void test(const Bits& v,const int color[],const int sign[]){
    totals.signs++;
    bitset<N>A,B;
    for(int i=0;i<N;i++){
        bool m=v[absindex[i]]^(sign[i]<0);
        A[i]=m;B[i]=m^(color[i]&1);
    }
    if(A.count()!=166||B.count()!=166)return;
    totals.balanced++;
    for(int s=N-1;s>0;--s){
        auto f=[&](const bitset<N>& z){return ((z<<s|z>>(N-s))&z).count();};
        require((f(A)+f(B))%4==1);
        if(f(A)+f(B)!=165)return;
    }
    totals.hits++;
    cout<<"solution\n";
    for(auto w:{A,B}){
        for(int j=0;j<N;j++)cout<<(w[j]?'-':'+');
        cout<<"\n";
    }
}
static void one(Mask d){
    if(!least(d,d))return;
    totals.rows++;
    Mask e=reciprocal(d);
    if(!e){totals.no++;return;}
    if(!least(d,e)){totals.inverse++;return;}
    int color[N]{},sign[N]{};
    vector<int> cells[4];
    for(int j=0;j<N;j++){
        int l=label[j];
        int c=color[j]=j==0?0:int((d>>l&1)+2*(e>>l&1));
        sign[j]=(j<=H||c==0||c==3)?1:-1;
        cells[c].push_back(j);
    }
    if(cells[3].size()%4){totals.parity++;return;}
    System s;
    int minus=int(cells[0].size()/2%2);
    for(int m:{0,1,2,3})if(!cells[m].empty()){
        Bits v;
        v.set(cells[m][0]);v.set(167,m==0&&minus);
        require(s.add(v));
    }
    for(int m:{0,3}){
        Bits v;
        for(int j:cells[m])if(j&&j<=H)v.set(j);
        v.set(167,v.count()/2%2);
        if(!s.add(v)){totals.parity++;return;}
    }
    Matrix equation{};
    int values[167]={};
    for(int i=1;i<=H;i++){
        for(int j:cells[color[i]])if(j!=i){
            int h=absindex[abs(j-i)];
            values[h]+=sign[j];
            if(j!=N-i)equation[h].flip(i);
            if(j==0){equation[h].flip(0);++values[h];}
        }
    }
    for(int i=H;i>=1;i--){
        require((1+values[i])%4==0);
        equation[i].set(167,((1+values[i])/4)%2!=0);
        if(!s.add(equation[i])){++totals.fail;return;}
    }
    totals.accept++;
    int f=0;
    for(int i=0;i<=H;i++)if(!s.pivots[i][i])f++;
    totals.dimension=max(totals.dimension,f);
    require(f<=22);
    for(unsigned j=0;j<(1u<<f);j++)test(s.solve(j),color,sign);
}
int main(int argc,char**argv){
    require(argc==4);
    int g=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]);
    require(0<=g&&g<=7);
    init(g);
    require(0<=lo&&lo<hi&&hi<=(1<<(g==7?27:n)));
    for(int i=hi;i>lo;i--)one(Mask(i-1)|(g==7?(3u<<27):0));
    const auto& t=totals;
    cout<<"task "<<g<<" "<<lo<<" "<<hi<<" "<<t.rows<<" "
        <<t.no<<" "<<t.inverse<<" "<<t.parity<<" "<<t.fail<<" "<<t.accept<<" "<<t.dimension
        <<" "<<t.signs<<" "<<t.balanced<<" "<<t.hits<<endl;
}
