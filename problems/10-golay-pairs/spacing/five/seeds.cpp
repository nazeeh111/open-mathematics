// Enumerate all ternary pairs of the specified span with zero Laurent
// norm modulo five. Translate to both occupied endpoints, force the
// initial signs to +1, and recover the opposite end from the top lag.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <vector>
using namespace std;
using U=unsigned long long;
using Count=uint64_t;
constexpr int maxD=33;
constexpr int target=15;
struct Step{int a,b,c,d;};
struct Set{int total=0;Step v[22];};
Set lists[2][5],centers[2][5];
Set bybudget[2][5][5];
int a[maxD+2],b[maxD+2],D,signIndex;
Count nodes,leaves,hits;
static inline int reduce(int t){return (t+100)%5;}
void make(){
    for(int k=0;k<2;k++){
        int eps=1-2*k;
        for(int i=-1;i<=1;i++)for(int j=-1;j<=1;j++)
        for(int x=-1;x<=1;x++)for(int y=-1;y<=1;y++){
            int v=reduce(eps*(i-j)+x+y);
            auto &s=lists[k][v];assert(s.total<22);
            s.v[s.total++]={i,j,x,y};
            for(int b=!!i+!!j+!!x+!!y;b<=4;b++){auto& o=bybudget[k][v][b];o.v[o.total++]={i,j,x,y};}
            if(i==x&&j==y){
               auto &t=centers[k][v];assert(t.total<22);
               t.v[t.total++]={i,j,x,y};
            }
        }
    }
}
void test(int upto,int weight,U x,U y,U m,U n){
    ++leaves;
    if(weight!=target)return;
    // x and y encode the two supports. m and n are their negative signs.
    for(int h=upto;h>=1;h--){
        U z=x&(x>>h),w=y&(y>>h);
        int sum=__builtin_popcountll(z)+__builtin_popcountll(w)
            -2*(__builtin_popcountll(z&(m^(m>>h)))+__builtin_popcountll(w&(n^(n>>h))));
        if(sum%5)return;
    }
    ++hits;
    printf("pair %d %d %llu %llu %llu %llu\n",D,weight,x,y,m,n);
}
void visit(int r,int weight,U x,U y,U m,U n){
    ++nodes;
    if(2*r>D){test((D-1)/2,weight,x,y,m,n);return;}
    int off=0;
    for(int j=1;j<r;j++)off+=a[j]*a[D-r+j]+b[j]*b[D-r+j];
    int v=reduce(-off);
    const Set& s=(2*r==D?centers[signIndex][v]:bybudget[signIndex][v][target-weight>=4?4:target-weight]);
    int l=D-r;U p=1ull<<r,q=1ull<<l;
    for(int i=0;i<s.total;i++) {
        const Step& t=s.v[i];
        int u=a[r]=t.a,v=b[r]=t.b,g=a[l]=t.c,j=b[l]=t.d;
        U xx=x|(u?p:0)|(g?q:0),yy=y|(v?p:0)|(j?q:0);
        U mm=m|(u<0?p:0)|(g<0?q:0),nn=n|(v<0?p:0)|(j<0?q:0);
        int w=weight+!!u+!!v+(l!=r?(!!g+!!j):0);
        if(w>target||(w+2*(l-r-1)<target && r<l))continue;
        if(2*(r+1)>D||w==target)test(D-r-1,w,xx,yy,mm,nn);
        else visit(r+1,w,xx,yy,mm,nn);
    }
}
int main(int argc,char**argv){
 #ifdef NDEBUG
 #error Enable assertions for this proof.
 #endif
 if(argc!=3)return 1;
 int low=atoi(argv[1]),high=atoi(argv[2]);
 if(low<1||high>maxD||low>high)return 2;
 make();
 for(D=low;D<=high;D++){
    nodes=leaves=hits=0;a[0]=b[0]=1;
    U z=1ull<<D;
    for(signIndex=0;signIndex<1;signIndex++){
       a[D]=1-2*signIndex;b[D]=-a[D];
       visit(1,4,1|z,1|z,signIndex?z:0,signIndex?0:z);
    }
    printf("group %d %llu %llu %llu\n",D,(unsigned long long)nodes,(unsigned long long)leaves,(unsigned long long)hits);
    fflush(stdout);
    fprintf(stderr,"span %d hits %llu cpu %.6f\n",D,(unsigned long long)hits,double(clock())/CLOCKS_PER_SEC);
 }
 return ferror(stdout)||fflush(stdout);
}
