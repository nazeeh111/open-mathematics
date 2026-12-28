// Necessary symmetry at 37 when the half-difference or half-sum is short.
// Each affine class is tested at all 37 possible centers.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <set>
using namespace std;
using U=uint64_t;
using List=array<int,5>;
constexpr int N=37,G=37*36;
int f[G][N],inv[G],compose[G][G];
constexpr U full=(U(1)<<37)-1;
int bucket[6][3];
using vec=array<int,37>;

struct shape{
    List a;
    vector<int> stab;
};
List image(int h,List x,int n){
    for(int i=0;i<n;i++)x[i]=f[h][x[i]];
    sort(x.begin(),x.begin()+n);
    return x;
}
void reps(int n,int k,List a,set<List>&r){
    if(k<n){
        for(int j=(k>2?a[k-1]:0);j<N;j++){
            a[k]=j;reps(n,k+1,a,r);
        }
        return;
    }
    List u=a;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(a[i]!=a[j]){
        int m=(a[j]-a[i]+37)%37;
        int v=1;while(v*m%37!=1)v++;
        int t=(v-1)*37+(37-(v*a[i])%37)%37;
        u=min(u,image(t,a,n));
    }
    r.insert(u);
}
vector<shape> classes(int n){
    set<List>r;r.insert(List{});
    if(n>=2)reps(n,2,{0,1,0,0,0},r);
    vector<shape> out;
    int mass=0;
    for(auto x:r){
        shape h{x,{}};
        for(int i=0;i<G;i++)if(image(i,x,n)==x)h.stab.push_back(i);
        mass+=G/h.stab.size();
        out.push_back(h);
    }
    static int raw[]={1,37,703,9139,91390,749398};
    assert(mass==raw[n]);return out;
}
template<int P>struct Field{
    int pow37[37][37]{},pos[37][37]{},neg[37][37]{},sq[P]{};
    void init(){
        for(int i=0;i<P;i++)sq[i*i%P]=1;
        int z=2;
        for(;;z++){
            int r=1;for(int i=0;i<37;i++)r=r*z%P;
            if(r==1)break;
            assert(z<P);
        }
        int t[37]={1};for(int i=1;i<37;i++)t[i]=t[i-1]*z%P;
        for(int i=0;i<37;i++)for(int j=0;j<37;j++){
            int r=pow37[i][j]=t[i*j%37];
            pos[i][j]=r;
            neg[i][j]=t[(37-i)*j%37];
        }
    }
    void val(const List&a,int n,const List&b,int m,vec&v)const{
        for(int i=1;i<37;i++){
            int x=5*P;for(int j=0;j<n;j++)x+=pow37[i][a[j]];
            for(int j=0;j<m;j++)x-=pow37[i][b[j]];
            v[i]=x%P;
        }
    }
    bool even(int c,const vec&v,int j)const{
        int r=(v[j]*pos[j][c]+v[37-j]*neg[j][c])%P;
        return sq[(r*r-8*v[j]*v[37-j]+9*P*P+4*334)%P];
    }
    // At a triple of field roots one must have a common U,V.
    // Subtracting two equations gives a two-by-two linear system.
    bool orbit(int c,const vec&v,int k)const{
        int a[3],b[3],u[3];
        for(int t=0;t<3;t++){
            int i=bucket[k][t];
            a[t]=v[i]*pos[i][c]%P;
            b[t]=v[37-i]*neg[i][c]%P;
            u[t]=a[t]*b[t]%P;
        }
        int l=b[1]-b[0],r=a[1]-a[0],g=2*(u[1]-u[0]);
        int L=b[2]-b[0],R=a[2]-a[0],H=2*(u[2]-u[0]);
        int d=(l*R-r*L)%P, A=(g*R-r*H)%P, B=(l*H-g*L)%P;
        if(!d)return !A&&!B;
        return ((A-a[0]*d)%P*((B-b[0]*d)%P) - (334-u[0])*(d*d%P))%P==0;
    }
    template<int order> U filter(U left,const vec&v)const{
        U out=0;
        while(left){
            int c=__builtin_ctzll(left);left&=left-1;
            bool good=true;
            if constexpr(order==2){
                for(int j=1;j<=18;j++)if(!even(c,v,j)){good=false;break;}
            }else{
                for(int j=0;j<6;j++)if(!orbit(c,v,j)){good=false;break;}
            }
            if(good)out|=U(1)<<c;
        }
        return out;
    }
};
Field<149> first;
Field<223> second;
Field<593> last;
U quick[19][149][149];
void setup(){
    for(int h=0;h<G;h++)for(int j=0;j<37;j++)f[h][j]=((h/37+1)*j+h%37)%37;
    for(int h=0;h<G;h++)for(int i=0;i<G;i++){
        int a=(h/37+1)*(i/37+1)%37;
        compose[h][i]=37*(a-1)+f[h][i%37];
        if(!compose[h][i])inv[h]=i;
    }
    for(int h=0;h<G;h++)assert(!compose[h][inv[h]]&&!compose[inv[h]][h]);
    for(int j=0;j<6;j++){
        int v=1<<j;
        for(int k=0;k<3;k++,v=v*10%37)bucket[j][k]=v;
    }
    first.init();second.init();last.init();
    for(int j=1;j<=18;j++)for(int a=0;a<149;a++)for(int b=0;b<149;b++){
        vec v{};v[j]=a;v[37-j]=b;
        for(int c=0;c<37;c++)if(first.even(c,v,j))quick[j][a][b]|=U(1)<<c;
    }
}
struct Search{
    int n,m;
    U tested=0,raw=0,pass[2][3]{};
    void test(List a,List b,U weight){
        for(int i=0;i<n;i++)for(int j=0;j<m;j++)if(a[i]==b[j])return;
        ++tested;raw+=weight;
        vec v;first.val(a,n,b,m,v);
        U e=full;
        for(int j=1;j<=18&&e;j++)e&=quick[j][v[j]][v[37-j]];
        U h=first.filter<3>(full,v);
        pass[0][0]+=__builtin_popcountll(e);
        pass[1][0]+=__builtin_popcountll(h);
        if(e|h){
            second.val(a,n,b,m,v);
            e=second.filter<2>(e,v);h=second.filter<3>(h,v);
            pass[0][1]+=__builtin_popcountll(e);
            pass[1][1]+=__builtin_popcountll(h);
        }
        if(e|h){
            last.val(a,n,b,m,v);
            e=last.filter<2>(e,v);h=last.filter<3>(h,v);
            pass[0][2]+=__builtin_popcountll(e);
            pass[1][2]+=__builtin_popcountll(h);
        }
        for(int u=0;u<2;u++)for(U mask=(u?h:e);mask;mask&=mask-1){
            printf("case %d %d %d",n+m,2+u,__builtin_ctzll(mask));
            for(int i=0;i<n;i++)printf(" %d",a[i]);
            for(int i=0;i<m;i++)printf(" %d",b[i]);
            printf("\n");
        }
    }
    void run(int s,int lo,int hi){
        n=(s+1)/2;m=s/2;
        auto X=classes(n),Y=classes(m);
        hi=min(hi,int(X.size()));
        assert(0<=lo&&lo<hi);
        for(int i=lo;i<hi;i++)for(int j=n==m?i:0;j<int(Y.size());j++){
            auto&x=X[i];auto&y=Y[j];
            bool used[G]{};
            for(int t=0;t<G;t++)if(!used[t]){
                int count=0;
                for(int a:x.stab)for(int b:y.stab){
                    int v=compose[compose[a][t]][b];
                    if(!used[v]){used[v]=true;count++;}
                    if(n==m&&i==j){
                        v=compose[compose[a][inv[t]]][b];
                        if(!used[v]){used[v]=true;count++;}
                    }
                }
                U top=U(count)*G*((n==m&&i!=j)?2:1),den=x.stab.size()*y.stab.size();
                assert(top%den==0);
                test(x.a,image(t,y.a,m),top/den);
            }
        }
        printf("done %d %d %d %d %d %llu %llu",s,lo,hi,int(X.size()),int(Y.size()),(unsigned long long)tested,(unsigned long long)raw);
        for(auto &r:pass)for(U c:r)printf(" %llu",(unsigned long long)c);
        printf("\n");
    }
};
int main(int argc,char**argv){
    assert(argc==4);
    setup();Search a;
    a.run(atoi(argv[1]),atoi(argv[2]),atoi(argv[3]));
}
