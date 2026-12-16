#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <bitset>
#include <string>
#include <stdexcept>
#include <ctime>
using namespace std;
using U=uint64_t;
using UU=__uint128_t;
int n, s, d, orders, vectors;
constexpr int maximum=512;
using Mask=bitset<maximum>;
constexpr U one=U(1)<<42;
inline U bit(int i){return U(1)<<i;}
inline int low(U v){return __builtin_ctzll(v);}
struct Graph {
    U edges;
    UU q;
    int first,last;
    array<int,7> perm;
};
constexpr int chunks=79;
using Set=array<U,chunks>;
static Graph graphs[5040];
static Set truth[5][128];
static U term[4][128];
static UU minus_sign[128];
static U edge[9][9];
void prepare(){
    int m=0;
    for(int i=0;i<d;i++)for(int j=i+1;j<s;j++){
        edge[i][j]=edge[j][i]=bit(7+m);
        m++;
    }
    if(m!=d*(d+3)/2)throw runtime_error("edge count");
    for(int x=0;x<vectors;x++){
        for(int l=0;l<vectors;l++)if(__builtin_parity(x&l))minus_sign[x]|=UU(1)<<l;
        for(int c=0;c<4;c++){
            int z=x+(c<<d);U row=x;
            for(int i=0;i<d;i++)if(z>>i&1)
                for(int j=i+1;j<s;j++)if(z>>j&1)row|=edge[i][j];
            term[c][x]=row;
        }
    }
    array<int,7> a{0,1,2,3,4,5,6};
    int j=0;
    do {
        U e=edge[d][a[0]]|edge[d+1][a[d-1]];
        for(int i=1;i<d;i++)e|=edge[a[i-1]][a[i]];
        UU q=0;
        for(int i=0;i<vectors;i++)if(__builtin_parityll(e&term[0][i]))q|=UU(1)<<i;
        for(int k=0;k<5;k++)for(int x=0;x<128;x++){
            if(__builtin_parityll(e&(U(x)<<(7+7*k))))truth[k][x][j/64]|=bit(j%64);
        }
        graphs[j++]={e,q,a[0],a[d-1],a};
    }while(next_permutation(a.begin(),a.begin()+d));
    orders=j;
}
struct Bin {int n=0; uint8_t who[128]{};};
struct Test {
    int a,b,w[7];
    Bin bins[maximum];
    U basis[43]{};
    int rank=0;
    bool insert(U x){
        while(x && x!=one){
            int k=low(x);
            if(!basis[k]){basis[k]=x;rank++;return true;}
            x^=basis[k];
        }
        return !x;
    }
    void allocate(){
        int sum[128]={};
        for(int x=0;x<vectors;x++){
            if(x)sum[x]=sum[x&(x-1)]+w[__builtin_ctz(x)];
            Bin &p=bins[sum[x]];p.who[p.n++]=x;
        }
    }
    bool projection(){
        // Add path degrees modulo two.
        for(int i=0;i<s;i++){
            U eq=(i>=d)?one:0;
            for(int j=0;j<s;j++)eq|=edge[i][j];
            if(!insert(eq))return false;
        }
        for(int i=0;i<n/2;i++){
            int pos[4]={i,i-a,i-b,i-a-b};
            int single=0,largest=0;
            for(int x:pos)if(x>=0){
               single+=bins[x].n==1; largest=max(largest,bins[x].n);
            }
            if(single>1||largest==0)throw runtime_error("bad profile");
            if(!single && largest==2){
                U e=one;
                for(int j=0;j<4;j++)if(pos[j]>=0&&bins[pos[j]].n){
                    auto& f=bins[pos[j]];
                    e^=one^term[j][f.who[0]]^term[j][f.who[1]];
                }
                if(!insert(e))return false;
            }
            if(single)for(int j=0;j<4;j++)if(pos[j]>=0){
                auto& f=bins[pos[j]];
                auto t=[&](int k){return term[j][f.who[k]];};
                if(f.n==2 && !insert(one^t(0)^t(1)))return false;
                if(f.n==3 && (!insert(t(0)^t(1)) || !insert(t(0)^t(2))))return false;
                if(f.n==4 && !insert(t(0)^t(1)^t(2)^t(3)))return false;
            }
        }
        return true;
    }
    Set admissible(){
        Set ok{};
        for(int j=0;j<orders/64;j++)ok[j]=~U(0);
        ok[orders/64]=(U(1)<<(orders%64))-1;
        for(int r=7;r<42;r++)if(basis[r]){
            U g=basis[r],rhs=(g&one)?~U(0):0;
            auto &p=truth[0][(g>>7)&127],&q=truth[1][(g>>14)&127],
                 &u=truth[2][(g>>21)&127],&v=truth[3][(g>>28)&127],&w0=truth[4][(g>>35)&127];
            U alive=0;
            for(int i=0;i<chunks;i++){
                ok[i]&=~(rhs^p[i]^q[i]^u[i]^v[i]^w0[i]);alive|=ok[i];
            }
            if(!alive)break;
        }
        return ok;
    }
    UU assignments(const Graph &g) const {
        UU alive=vectors==128?~UU(0):(UU(1)<<vectors)-1;
        auto value=[&](int index,int c) {
            UU pos=0,neg=0;
            if(index<0)return pos;
            auto &bin=bins[index];
            for(int k=0;k<bin.n;k++){
                int x=bin.who[k];
                bool flip=bool(g.q>>x&1) ^ bool(c&1 && x>>g.first&1) ^ bool(c&2 && x>>g.last&1);
                UU negterm=flip?~minus_sign[x]:minus_sign[x];
                UU zero=~(pos|neg);
                UU next=(zero&~negterm)|(neg&negterm);
                neg=(zero&negterm)|(pos&~negterm);
                pos=next;
            }
            return pos|neg;
        };
        for(int i=0;i<n/2 && alive;++i){
            UU hit=0;
            for(int c=0;c<4;c++){
                UU v=value(i-(c&1?a:0)-(c&2?b:0),c);
                alive&=~(v&hit);
                hit|=v;
            }
            alive&=hit;
        }
        return alive;
    }
    bool canonical(const Graph& g) const {
        int ix[7];
        for(int k=0;k<d;k++)ix[g.perm[k]]=k;
        for(int i=0;i<d-1;i++) if(w[i]==w[i+1] && ix[i]>ix[i+1])return false;
        return true;
    }
    void hits(const Graph &g,UU z) const{
        for(int h=0;h<vectors;h++)if(z>>h&1){
            cout<<"hit "<<a<<" "<<b;
            for(int k=0;k<d;++k)cout<<" "<<w[g.perm[k]];
            int l=0;
            for(int j=0;j<d;j++)l|=((h>>g.perm[j])&1)<<j;
            cout<<" "<<l<<'\n';
        }
    }
};
struct Enumeration {
    int weights[9]{};
    U shapes=0,choices=0,single=0,affine=0,feasible=0,labeled=0,canonical=0,survivors=0;
    void filter(int i,int j){
        int a=weights[i],b=weights[j],inner[7],k=0;
        Mask seen=1, unique=1;
        for(int h=0;h<s;h++)if(h!=i && h!=j){
            int y=inner[k++]=weights[h];
            Mask shifted=seen<<y;
            unique=(unique|(unique<<y))&~(seen&shifted);
            seen|=shifted;
        }
        if((unique&(unique<<a)).any())return;
        unique|=unique<<a;
        if((unique&(unique<<b)).any())return;
        ++single;
        Test t{};
        t.a=a;t.b=b;
        for(int u=0;u<d;u++)t.w[u]=inner[u];
        t.allocate();
        if(!t.projection())return;
        ++affine;
        auto bits=t.admissible();
        U before=labeled;
        for(int h=0;h<chunks;h++)for(U x=bits[h];x;x&=x-1){
            ++labeled;
            const Graph &g=graphs[64*h+low(x)];
            if(!t.canonical(g))continue;
            ++canonical;
            UU z=t.assignments(g);
            if(z)t.hits(g,z);
            survivors+=__builtin_popcountll(U(z))+__builtin_popcountll(U(z>>64));
        }
        feasible+=labeled!=before;
    }
    void extend(int idx,int prev,int total){
        int l=s-idx;
        if(!l){
            if(total!=n-1)return;
            ++shapes;
            for(int i=0;i<s;i++)if(!i||weights[i-1]!=weights[i])
                for(int j=i+1;j<s;j++)if(weights[j-1]!=weights[j]){
                    ++choices;filter(i,j);
                }
            return;
        }
        int low=(n-1)/(1<<(l-1))-total;
        for(int a=max(prev,low);a<=1+total&&total+l*a<n;a++){
            weights[idx]=a;extend(idx+1,a,total+a);
        }
    }
    void run(){
        extend(0,1,0);
        cout<<"end "<<n<<' '<<s<<' '<<shapes<<' '<<choices<<' '<<single<<' '
            <<affine<<' '<<feasible<<' '<<labeled<<' '<<canonical<<' '<<survivors<<endl;
    }
};
int main(int argc,char**argv){
    if(argc<3)return 2;
    s=stoi(argv[1]);
    if(s<3 || s>9)return 2;
    d=s-2;vectors=1<<d;prepare();
    for(int i=2;i<argc;i++){
        n=stoi(argv[i]);
        if(n<2 || n>maximum || n%2 || n>(1<<s))return 2;
        Enumeration t;
        t.run();
        cerr<<n<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    return cout?0:2;
}
