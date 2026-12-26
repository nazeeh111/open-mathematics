// Independent elimination in F_2[C_37]. Enumerate supports by two lists
// of eighteen choices, bucketed by cardinality and sum of positions.
// Keep the least integer over rotations. Solve for both missing masks at
// once, without inversion in the cyclic algebra.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
static constexpr U all=(U(1)<<37)-1, cyc=all>>1;
static void check(bool b){if(!b)abort();}
static int cnt(U u){return __builtin_popcountll(u);}
static U shift(U u,int k){
    return ((u<<k)|(u>>(37-k)))&all;
}
static U reverse37(U u){
    U r=0;
    while(u){
        int k=__builtin_ctzll(u);
        r|=U(1)<<((37-k)%37);
        u&=u-1;
    }
    return r;
}
struct System{
    U pivot[37]{},a[37],b[37];
    U ku[28],kv[28];
    int dim=0;
    bool clear(U& e,U& u,U& v,bool insert){
        while(e){
            int j=63-__builtin_clzll(e);
            if(!pivot[j]){
                if(insert){pivot[j]=e;a[j]=u;b[j]=v;}
                return false;
            }
            u^=a[j];v^=b[j];e^=pivot[j];
        }
        return true;
    }
    void add(U e,U u,U v){
        if(clear(e,u,v,true)){
            check(dim<28);
            ku[dim]=u;kv[dim]=v;dim++;
        }
    }
};
static U seen=0,raw=0,total=0;
static bool wanted[16][16][16];
static void test(U m){
    seen++;
    U p=all^m,q=reverse37(p),rhs=1;
    for(U u=p;u;u&=u-1)rhs^=shift(q,__builtin_ctzll(u));
    System S;
    for(U w=m;w;w&=w-1){
        int j=__builtin_ctzll(w);
        U x=shift(q,j);
        S.add(x,0,U(1)<<j);
        S.add(x^shift(p,37-j),U(1)<<j,0);
    }
    U u=0,v=0;
    if(!S.clear(rhs,u,v,false))return;
    for(int i=0;i<(1<<S.dim);i++){
        if(i){
            int k=__builtin_ctz(i);
            u^=S.ku[k];v^=S.kv[k];
        }
        if(wanted[cnt(u&~v)][cnt(v&~u)][cnt(v&u)]){
            total++;
            cout<<"mask "<<p<<" "<<u<<" "<<v<<"\n";
        }
    }
}
struct Half{U bits,positions;};
static vector<Half> bins[2][15][37];
static void setup(int m,int lo,int hi){
    for(int p=0;p<2;p++){
        for(int label=0;label<(1<<18);label++){
            if(!p&&(!(label&1)||(label>>14)<lo||(label>>14)>=hi))continue;
            // A least rotation starts with a zero and ends with a one
            // when read from the most significant digit.
            if(p&&(label>>17))continue;
            if(cnt(label)>m)continue;
            U h=0;
            int s=0,j=p?36:1;
            for(int r=0;r<18;r++,j=j*2%37)if(label>>r&1){
                h|=U(1)<<j;s+=j;
            }
            bins[p][cnt(label)][s%37].push_back({U(label)<<(18*p),h});
        }
    }
}
static int orbit(U bits){
    int equal=1;
    for(U u=bits-1;u;u&=u-1){
        int k=__builtin_ctzll(u);
        U v=((bits>>k)|(bits<<(36-k)))&cyc;
        if(v<bits)return 0;
        if(v==bits)equal++;
    }
    check(36%equal==0);
    return 36/equal;
}
int main(int argc,char** argv){
    check(argc==4);
    int z=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]);
    check((z==1||z==2)&&0<=lo&&lo<hi&&hi<=16);
    int m=18-4*z;
    int a,b,c,n;
    while(cin>>a>>b>>c>>n)if(n==37-m){
        check(a>=0&&b>=0&&c>=0&&a+b+c==m-z);
        wanted[a][b][c]=true;
    }
    check(cin.eof());
    setup(m,lo,hi);
    for(int center=0;center<=1;center++)for(int t=0;t<=m-center;t++)
        for(int s=0;s<37;s++)for(auto u:bins[0][t][s])for(auto v:bins[1][m-center-t][(37-s)%37]){
            int k=orbit(u.bits|v.bits);
            if(k){
                raw+=k;
                test(u.positions|v.positions|U(center));
            }
        }
    cout<<"checked "<<z<<" "<<lo<<" "<<hi<<" "<<seen<<" "<<raw<<" "<<total<<endl;
    cerr<<double(clock())/CLOCKS_PER_SEC<<endl;
}
