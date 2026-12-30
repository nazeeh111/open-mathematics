// Evaluate all ternary cubics at the prescribed arguments.
// Residues occupy three bits, with one guard bit for addition.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int D=18,N=22;
constexpr U ONE=((U(1)<<(3*D))-1)/7;
inline U reduce3(U x){U h=(x+ONE)&(4*ONE);return x-h+(h>>2);}
inline U add(U x,U y){return reduce3(x+y);}
inline U sub(U x,U y){return reduce3(x+3*ONE-y);}
inline U digit(U x,int i){return x>>(3*i)&7;}
U load(){
    U v=0;for(int i=0;i<D;i++){
        int d;cin>>d;assert(cin&&0<=d&&d<3);v|=U(d)<<(3*i);
    }
    return v;
}
int m,n,offsets,split_at;
U triples[N][N][N],affine[N+1][6];
long long powers[N+1];
struct Poly{U c,L[N],Q[N][N];};
Poly fields[N+1];
void read_table(){
    cin>>n>>m;
    assert(cin&&n>=11&&n<=N&&m>=1&&m<=3);
    powers[0]=1;
    for(int i=0;i<n;i++)powers[i+1]=powers[i]*3;
    offsets=powers[m];
    split_at=n/2;
    Poly &v=fields[n];
    int cnt;cin>>cnt;
    assert(cnt==1+n+(n*(n+1))/2+n*(n+1)*(n+2)/6-n);
    for(int h=0;h<cnt;h++){
        int d,i=-1,j=-1,k=-1;cin>>d;assert(0<=d&&d<=3);
        if(d>=1){cin>>i;assert(0<=i&&i<n);}
        if(d>=2){cin>>j;assert(i<=j&&j<n);}
        if(d==3){cin>>k;assert(j<=k&&k<n&&k!=i);}
        U r=load();
        if(!d)v.c=r;
        if(d==1)v.L[i]=r;
        if(d==2)v.Q[j][i]=r;
        if(d==3)triples[k][j][i]=r;
    }
    cin>>cnt;assert(cnt==n+1);
    for(int h=0;h<=n;h++){
        int d,i=-1;cin>>d;assert(d==(h!=0));
        if(d){cin>>i;assert(i+1==h);}
        for(int j=0;j<m+3;j++)affine[h][j]=load();
    }
    string tag;cin>>tag;assert(tag=="end");
}
using Addr=array<uint16_t,D>;
vector<Addr> low,high;
// In each equation we have m free offsets and four sign choices.
// The last three columns are corrections to the first sign choice.
// High and low half-sums are packed in base five. Their digitwise
// sum is at most four, so ordinary addition of addresses is exact.
void prepare(vector<Addr>& dst,int a,int b){
    dst.resize(powers[b-a]);
    vector<array<U,6>> u(dst.size());
    if(!a)copy(affine[0],affine[0]+m+3,u[0].begin());
    for(int j=a,p=1;j<b;j++,p*=3)for(int i=0;i<p;i++){
        for(int k=0;k<m+3;k++){
            u[p+i][k]=add(u[i][k],affine[j+1][k]);
            u[2*p+i][k]=sub(u[i][k],affine[j+1][k]);
        }
    }
    for(size_t i=0;i<dst.size();i++)for(int t=0;t<D;t++){
        int addr=0;
        for(int j=m+2;j>=0;j--)addr=addr*5+digit(u[i][j],t);
        dst[i][t]=addr;
    }
}
using Masks=array<U,6>;
vector<Masks> bits;
void build_masks(){
    int size=1;for(int l=0;l<m+3;l++)size*=5;
    bits.resize(size);
    for(int a=0;a<size;a++){
        int d[6],p=a;
        for(int l=0;l<m+3;l++){d[l]=p%5;p/=5;}
        for(int j=0;j<4*offsets;j++){
            int q=j/offsets,y=j%offsets,r=q?d[m+q-1]:0;
            for(int l=0;l<m;l++){r+=d[l]*(y%3);y/=3;}
            bits[a][2*((6-r%3)%3)+j/64]|=U(1)<<(j%64);
        }
    }
}
long long found=0,visited=0;
inline void test(long long x,U v){
    const auto&a=low[x%powers[split_at]];
    const auto&b=high[x/powers[split_at]];
    ++visited;
    U r=~U(0),s=r;
    for(int t=0;t<D;t++){
        const auto&p=bits[a[t]+b[t]];
        int i=2*int(digit(v,t));
        r&=p[i];s&=p[i+1];
        if(!(r|s))return;
    }
    for(int j=0;j<4*offsets;j++)if(((j<64?r:s)>>(j%64))&1){
        cout<<x<<" "<<j/offsets<<" "<<j%offsets<<"\n";found++;
    }
}
// Substitute the coordinate j. In the Newton basis the second divided
// power binom(x,2) has values 0,0,1 at x=0,1,2 respectively.
template<int sign> inline void lower(const Poly& p,Poly& b,int j){
    b.c=sign==1?add(p.c,p.L[j]):add(sub(p.c,p.L[j]),p.Q[j][j]);
    for(int i=0;i<j;i++){
        b.L[i]=sign==1?add(p.L[i],p.Q[j][i]):add(sub(p.L[i],p.Q[j][i]),triples[j][j][i]);
        for(int k=0;k<=i;k++){
            b.Q[i][k]=sign==1?add(p.Q[i][k],triples[j][i][k]):sub(p.Q[i][k],triples[j][i][k]);
        }
    }
}
template<int count> void small(const Poly&p,long long x){
    constexpr int j=count-1;
    if constexpr(count==1){
        test(x,p.c);test(x+1,add(p.c,p.L[0]));test(x+2,add(sub(p.c,p.L[0]),p.Q[0][0]));
    }else{
        small<j>(p,x);
        lower<1>(p,fields[j],j);small<j>(fields[j],x+powers[j]);
        lower<-1>(p,fields[j],j);small<j>(fields[j],x+2*powers[j]);
    }
}
long long lo,hi;
void visit(const Poly& p,long long x,int j){
    if(x>=hi||x+powers[j+1]<=lo)return;
    if(j==4){assert(x>=lo&&x+powers[5]<=hi);small<5>(p,x);return;}
    visit(p,x,j-1);
    lower<1>(p,fields[j],j);visit(fields[j],x+powers[j],j-1);
    lower<-1>(p,fields[j],j);visit(fields[j],x+2*powers[j],j-1);
}
int main(int argc,char**argv){
    ios::sync_with_stdio(false);
    read_table();
    prepare(low,0,split_at);prepare(high,split_at,n);build_masks();
    assert(argc==3);
    lo=atoll(argv[1]);hi=atoll(argv[2]);
    assert(0<=lo&&lo<=hi&&hi<=powers[n]&&lo%243==0&&hi%243==0);
    visit(fields[n],0,n-1);
    assert(visited==hi-lo);
    cout<<"done "<<lo<<" "<<hi<<" "<<visited<<" "<<found<<endl;
    cerr<<double(clock())/CLOCKS_PER_SEC<<endl;
}
