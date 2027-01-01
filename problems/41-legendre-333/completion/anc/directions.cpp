// Independent three-by-three test. All finite-field and integer checks are
// self contained. Binary words use positions 0 through 73, and bit 74 for
// a right side. The compiler must provide unsigned __int128.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <algorithm>
#include <array>
#include <ctime>
#include <set>
#include <map>
#include <vector>
#include <numeric>
using namespace std;
using U=uint64_t;
using W=unsigned __int128;
using L=int64_t;
using Key=array<int,3>;
using Z=array<int,74>;
constexpr W bit(int i){return W(1)<<i;}
constexpr W HALF=bit(37)-1, A=bit(74)-1;
constexpr int N=1<<18;
[[noreturn]] void stop(int l){fprintf(stderr,"failure %d\n",l);exit(2);}
#define verify(c) ((c)?void():stop(__LINE__))
int weight(W x){return __builtin_popcountll(U(x))+__builtin_popcountll(U(x>>64));}
int first(W x){return U(x)?__builtin_ctzll(U(x)):64+__builtin_ctzll(U(x>>64));}
int get(W x,int i){return int(x>>i&1);}
int rem(int a){return (a%37+37)%37;}
int reciprocal(int a){for(int j=1;j<=36;j++)if(rem(a*j)==1)return j;stop(__LINE__);}

namespace Trace{
int polynomial,logt[N],exp2t[2*N],squares[N],sqrtab[N],inverse[N];
int times(int x,int y){return x==0||y==0?0:exp2t[logt[x]+logt[y]];}
int polynomialTimes(int u,int v){
    int r=0;
    for(;v;v>>=1){
        if(v&1)r^=u;
        u<<=1;
        if(u&N)u^=polynomial;
    }
    return r;
}
struct F{
    int p,q; // p+q*z with z+1/z=T, hence z^2=1+T z
    F operator+(F b)const{return {p^b.p,q^b.q};}
    F operator*(F b)const{
        int u=times(q,b.q);
        return {times(p,b.p)^u,times(p,b.q)^times(q,b.p)^times(2,u)};
    }
    int tr()const{return times(q,2);}
    int norm()const{return squares[p]^squares[q]^times(p,tr());}
};
F z[38];
U basis[18];
void init(){
    int u=0,v=2;
    polynomial=1;
    for(int j=1;j<=18;j++){
        polynomial^=v;int r=(v<<1)^u;u=v;v=r;
    }
    verify((polynomial&N)!=0);
    int order=0,gen=2;
    for(;gen<N;gen++){
        int r=1;order=0;
        do{
            logt[r]=order;exp2t[order]=exp2t[order+N-1]=r;
            order++;r=polynomialTimes(r,gen);
        }while(r!=1&&order<N);
        if(order==N-1)break;
    }
    verify(gen<N);
    for(int j=0;j<N;j++){
        squares[j]=times(j,j);sqrtab[squares[j]]=j;
        if(j)inverse[j]=exp2t[N-1-logt[j]];
    }
    for(int j=1;j<N;j++)verify(times(j,inverse[j])==1&&squares[sqrtab[j]]==j);
    z[0]={1,0};
    for(int j=1;j<=37;j++)z[j]=z[j-1]*F{0,1};
    verify(z[37].p==1&&!z[37].q);
    // Reconstruct each polynomial bit from (z+z^-1)^i.
    basis[0]=1;
    for(int j=1;j<18;j++){
        U y=basis[j-1];
        basis[j]=U((y<<1)&HALF)^(y>>36)^(y>>1)^((y&1)<<36);
    }
    fprintf(stderr,"trace polynomial %d generator %d\n",polynomial,gen);
}
U polynomialWord(F u){
    U a=0,b=0;
    for(int i=0;i<18;i++){
        if(u.p>>i&1)a^=basis[i];
        if(u.q>>i&1)b^=basis[i];
    }
    a^=U((b<<1)&HALF)^(b>>36);
    if(__builtin_parityll(a))a^=U(HALF);
    return a;
}
struct Curve{
    W lut[4][512];
    int a,b,c,d,e;
    Curve(Key k){
        // Given the first component, solve for the second in the basis 1,z.
        F rhs[2]={z[0]+z[36],z[0]+z[37-k[0]]};
        F lhs[2]={z[0]+z[37-k[1]],z[0]+z[37-k[2]]};
        int p=lhs[0].tr(),q=(lhs[0]*z[1]).tr(),r=lhs[1].tr(),s=(lhs[1]*z[1]).tr();
        int delta=times(p,s)^times(q,r);
        verify(delta);
        auto partner=[&](F x){
            int g=(x*rhs[0]).tr(),h=(x*rhs[1]).tr();
            F y={times(inverse[delta],times(s,g)^times(q,h)),
                 times(inverse[delta],times(r,g)^times(p,h))};
            for(int i=0;i<2;i++)verify((x*rhs[i]+y*lhs[i]).tr()==0);
            return y;
        };
        for(int i=0;i<4;i++)for(int j=0;j<512;j++){
            int mask=j<<(9*(i%2));
            F x=i<2?F{mask,0}:F{0,mask};
            lut[i][j]=polynomialWord(x)|(W(polynomialWord(partner(x)))<<37);
        }
        auto norm=[&](F x){return x.norm()^partner(x).norm();};
        a=norm(z[0]);c=norm(z[1]);b=norm(z[0]+z[1])^a^c;
        d=(z[0]+partner(z[0])).tr();e=(z[1]+partner(z[1])).tr();
    }
    W unpack(int p,int q)const{
        return lut[0][p&511]^lut[1][p>>9]^lut[2][q&511]^lut[3][q>>9];
    }
    template<class Call> void points(Call apply){
        if(b==0){
            // Solve the additive equation on the 36 coefficient bits.
            int basis2[18]={};
            U choice[18]={};vector<U> kernel;
            for(int j=0;j<36;j++){
                int x=1<<(j%18),v=times(j<18?a:c,squares[x])^times(j<18?d:e,x);
                U w=U(1)<<j;
                for(int i=17;i>=0;i--)if(v>>i&1){
                    if(!basis2[i]){basis2[i]=v;choice[i]=w;break;}
                    v^=basis2[i];w^=choice[i];
                }
                if(!v)kernel.push_back(w);
            }
            if(!basis2[0])return;
            U w=choice[0];verify(kernel.size()<22);
            for(unsigned i=0;i<(1U<<kernel.size());i++){
                if(i)w^=kernel[__builtin_ctz(i)];
                apply(unpack(w&(N-1),w>>18));
            }
            return;
        }
        // Move the conic to its center and use one projective direction at a time.
        int g=times(e,inverse[b]),h=times(d,inverse[b]);
        int f=1^times(a,squares[g])^times(c,squares[h])^times(d,g);
        if(!f)apply(unpack(g,h));
        for(int t=0;t<=N;t++){
            int k=t==N?a:times(a,squares[t])^times(b,t)^c;
            if(k&&f){
                int w=sqrtab[times(f,inverse[k])];
                if(t==N)apply(unpack(g^w,h));
                else apply(unpack(g^times(t,w),h^w));
            }else if(!k&&!f){
                for(int w=1;w<N;w++){
                    if(t==N)apply(unpack(g^w,h));
                    else apply(unpack(g^times(t,w),h^w));
                }
            }
        }
    }
};
}
// Build an affine lower bound in the original two words of odd integers.
struct Lower{
    L cost[10][256],limit;
    bool impossible;
    void init(Key key,int e,int h){
        vector<Z> M;
        vector<int> rhs;
        for(int k=0;k<2;k++){
            Z u={};for(int j=0;j<37;j++)u[j+37*k]=1;
            M.push_back(u);rhs.push_back((k?h:e)-18);
            for(int j: {0,k?key[1]:1,k?key[2]:key[0]}){
                Z v={};v[j+37*k]=1;M.push_back(v);rhs.push_back(-9);
            }
        }
        for(int r=0;r<2;r++)for(int j=1;j<=18;j++){
            Z v={};
            for(int d:{j,-j}){
                v[rem(d)]--;v[37+rem(d)]--;
                v[rem((r?key[0]:1)+d)]++;v[37+rem(key[1+r]+d)]++;
            }
            M.push_back(v);rhs.push_back(0);
        }
        verify(M.size()==44);
        // Normal equations suggest a rational multiplier. Even a poor
        // approximation only keeps more cases in the *integer* comparison.
        // Remove two dependent rows by elimination with pivoting.
        double H[44][45];
        for(int i=0;i<44;i++){
            for(int j=0;j<44;j++)
                H[i][j]=inner_product(M[i].begin(),M[i].end(),M[j].begin(),0);
            H[i][44]=rhs[i];
        }
        int r=0,col[44];
        for(int j=0;j<44;j++){
            int k=r;
            for(int i=r;i<44;i++)if(abs(H[i][j])>abs(H[k][j]))k=i;
            if(abs(H[k][j])<1e-7)continue;
            swap(H[k],H[r]);col[r]=j;
            double a=H[r][j];for(int i=0;i<=44;i++)H[r][i]/=a;
            for(int i=0;i<44;i++)if(i!=r){
                double b=H[i][j];
                for(int l=0;l<=44;l++)H[i][l]-=b*H[r][l];
            }
            r++;
        }
        const L D=16384;
        L c[74]={};
        limit=650*D;
        for(int i=0;i<r;i++){
            verify(abs(H[i][44])<100000);
            L v=2*llround(D*H[i][44]);
            for(int k=0;k<74;k++)c[k]+=v*M[col[i]][k];
            limit-=v*rhs[col[i]];
        }
        L local[80][2]={},sum=0;
        for(int k=0;k<74;k++){
            local[k][0]=local[k][1]=L(1)<<45;
            for(int v=-9;v<=9;v+=2){
                auto& z=local[k][(v+9)/2%2];
                z=min(z,D*v*v-v*c[k]);
            }
            sum+=min(local[k][0],local[k][1]);
        }
        impossible=sum>limit;
        if(impossible)return;
        for(int j=0;j<10;j++)for(int w=0;w<256;w++){
            L a=0;
            for(int l=0;l<8;l++)a+=local[j*8+l][w>>l&1];
            cost[j][w]=a;
        }
    }
    bool holds(W y)const{
        L val=0;
        for(int j=0;j<10;j++)val+=cost[j][int((y>>(j*8))&255)];
        return val<=limit;
    }
};

struct Candidate{
    int e,h;
    int I[3],J[3];
    W fixed;
    Lower bound;
    U marked=0,firstBit=0,lifts=0,words=0,shortCount=0,tests=0,solutions=0;
    void init(Key k,int sign){
        I[0]=0;I[1]=1;I[2]=k[0];
        J[0]=0;J[1]=k[1];J[2]=k[2];
        e=sign&1?-1:1;h=sign&2?-1:1;
        fixed=0;for(int i=0;i<3;i++)fixed|=bit(I[i])|bit(37+J[i]);
        verify(weight(fixed)==6);
        bound.init(k,e,h);
    }
    void accept(const Z& row){
        if(accumulate(row.begin(),row.begin()+37,0)!=e-18||
           accumulate(row.begin()+37,row.end(),0)!=h-18)return;
        tests++;
        for(int i=0;i<3;i++){
            Z z=row;z[I[i]]+=18;z[37+J[i]]+=18;
            for(int d=0;d<37;d++){
                int v=0;
                for(int j=0;j<74;j++)v+=z[j]*z[j-j%37+(j+d)%37];
                if(v!=(d?-18:650))return;
            }
        }
        solutions++;
        printf("candidate %d %d %d %d %d",e,h,I[2],J[1],J[2]);
        for(int x:row)printf(" %d",x);
        puts("");fflush(stdout);
    }
    void adjust(Z& row,W freePos,int budget){
        if(!budget){accept(row);return;}
        while(freePos){
            int i=first(freePos);freePos&=freePos-1;
            int orig=row[i];
            for(int y=orig-8;y<=orig+8;y+=16){
                if(y<-9||y>9)continue;
                int cost=(y*y-orig*orig)/16;
                verify(cost>0);
                if(cost>budget)continue;
                row[i]=y;adjust(row,freePos,budget-cost);
                row[i]=orig;
            }
        }
    }
    void high(W p,W q,int n){
        verify(!(fixed&q));
        if(n%2)return;
        shortCount++;
        Z row={};
        for(int j=0;j<74;j++){
            int id=get(p,j)+2*get(q,j);
            int v[4]={-1,1,3,-3};
            row[j]=get(fixed,j)?-9:v[id];
        }
        adjust(row,A^fixed,(12-n)/2);
    }
    static W rotate(W x,int s){
        W lo=x&HALF,hi=x>>37;
        return (((lo<<s)|(lo>>(37-s)))&HALF)|
            ((((hi<<s)|(hi>>(37-s)))&HALF)<<37);
    }
    // Directly reduce the lag equations of each of the three pairs modulo four.
    void second(W p){
        marked++;
        if(!bound.holds(p))return;
        firstBit++;
        W eq[74]={};int expected=1494+9*(e+h)/2;
        auto insert=[&](W v,int rhs){
            v|=W(rhs&1)<<74;
            while(v& A){
                int i=first(v);
                if(!eq[i]){eq[i]=v;return true;}
                v^=eq[i];
            }
            return !v;
        };
        for(W f=fixed;f;f&=f-1)eq[first(f)]=f&(-f);
        int r=(315+e)/2-weight(p&HALF),s=(315+h)/2-weight(p>>37);
        verify(r%2==0&&s%2==0);
        if(!insert(HALF,r/2)||!insert(HALF<<37,s/2))return;
        for(int z=0;z<3;z++){
            W x=p|bit(I[z])|bit(37+J[z]);
            for(int i=1;i<=18;i++){
                W y=rotate(x,i);
                int t=expected-weight(x&y);
                verify(t%2==0);
                if(!insert(y^rotate(x,37-i),t/2))return;
            }
            int d=expected+167-weight(x);
            if(d%4||!insert(x^A,d/4))return;
        }
        U vars[75];vars[74]=1;
        int f=0;
        for(int j=73;j>=0;j--){
            U v=0;
            if(eq[j]){
                for(W a=eq[j]^bit(j);a;a&=a-1)v^=vars[first(a)];
            }else{
                ++f;verify(f<=24);v=U(1)<<f;
            }
            vars[j]=v;
        }
        lifts++;words+=U(1)<<f;
        W g[25]={};
        for(int j=0;j<74;j++)for(U v=vars[j];v;v&=v-1)g[__builtin_ctzll(v)]|=bit(j);
        const int split=f/2;
        W left[4096],right[4096];
        left[0]=g[0];right[0]=0;
        for(int i=0;i<split;i++)for(int j=0;j<(1<<i);j++)left[j+(1<<i)]=left[j]^g[i+1];
        for(int i=0;i<f-split;i++)for(int j=0;j<(1<<i);j++)right[j+(1<<i)]=right[j]^g[i+1+split];
        for(int i=0;i<(1<<split);i++)for(int j=0;j<(1<<(f-split));j++){
            W q=left[i]^right[j];
            int n=weight(q);
            if(n<=12)high(p,q,n);
        }
    }
    void report(U conic)const{
        printf("%d %d %d %d %d %d %llu %llu %llu %llu %llu %llu %llu %llu\n",e,h,I[2],J[1],J[2],int(bound.impossible),
          (unsigned long long)conic,(unsigned long long)marked,(unsigned long long)firstBit,(unsigned long long)lifts,(unsigned long long)words,(unsigned long long)shortCount,(unsigned long long)tests,(unsigned long long)solutions);
    }
};
// For the independent count put the *largest* geometry first in the ordering.
using Rep=array<int,5>; // geometry, signs
set<Rep> normalize(int j,int s,int t,int e,int h){
    int a[3]={0,1,j},b[3]={0,s,t};
    set<Rep> out;
    for(int role:{0,1}){
        int* x=role?b:a;int* y=role?a:b;
        for(int i=0;i<3;i++)for(int r=0;r<3;r++)if(i!=r){
            int k=3-i-r,c=reciprocal(x[r]-x[i]);
            for(int delta:{1,-1})
                out.insert({rem((x[k]-x[i])*c),rem((y[r]-y[i])*c*delta),
                            rem((y[k]-y[i])*c*delta),role?h:e,role?e:h});
        }
    }
    return out;
}
bool moment(Rep x){
    int j=x[0],s=x[1],t=x[2],e=x[3],h=x[4];
    for(int mu=0;mu<37;mu++){
        int q=rem(20*37+e-18-2*mu+rem((h-18)*s*s));
        int nu=q*reciprocal(2*s)%37;
        if(rem((e-18)*j*j+(h-18)*t*t-2*mu*j-2*nu*t)==0)return true;
    }
    return false;
}
auto catalog(){
    map<Key,int> out;
    set<Rep> visited;
    int total=0,classes=0,valid=0,labels=0;
    for(int j=36;j>=2;j--)for(int s=36;s>=1;s--)for(int t=36;t>=1;t--)if(s!=t)
    for(int e:{1,-1})for(int h:{1,-1}){
        ++total;
        Rep x={j,s,t,e,h};if(visited.count(x))continue;
        auto orb=normalize(j,s,t,e,h);
        verify(*orb.rbegin()==x);
        classes++;
        bool ok=moment(x);
        for(auto y:orb){verify(moment(y)==ok);verify(visited.insert(y).second);}
        if(ok){valid++;labels+=orb.size();out[{j,s,t}]|=1<<((e<0)+2*(h<0));}
    }
    verify(int(visited.size())==total&&total==176400&&valid==7195&&classes==7440&&labels==171640);
    fprintf(stderr,"catalog %d %d %d %d %d\n",total,classes,labels,valid,int(out.size()));
    return out;
}
int main(int argc,char**argv){
    auto table=catalog();
    if(argc>1){
        verify(argv[1][0]=='L');
        for(auto [k,bits]:table)printf("%d %d %d %d\n",k[0],k[1],k[2],bits);
        return 0;
    }
    Trace::init();
    int j,s,t,m;
    while(scanf("%d%d%d%d",&j,&s,&t,&m)==4){
        Key k={j,s,t};verify(m&&table.at(k)==m);
        Candidate c[4];bool use=false;
        for(int i=0;i<4;i++)if(m>>i&1){
            c[i].init(k,i);
            if(!c[i].bound.impossible)use=true;
        }
        U total=0;
        if(use){
            Trace::Curve curve(k);
            curve.points([&](W w){
                int label=get(w,0)+2*get(w,37);
                if((m>>label&1)&&!c[label].bound.impossible){
                    if(label&1)w^=HALF;
                    if(label&2)w^=HALF<<37;
                    if(!(w&c[label].fixed))c[label].second(w);
                }
                total++;
            });
        }
        for(int i=0;i<4;i++)if(m>>i&1)c[i].report(c[i].bound.impossible?0:total);
        printf("ok %d %d %d %d %.5f\n",j,s,t,m,double(clock())/CLOCKS_PER_SEC);
        fflush(stdout);
    }
}
