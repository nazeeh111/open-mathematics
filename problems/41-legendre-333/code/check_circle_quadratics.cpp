// Independent low-coefficient normalization for quadratics on the circle.
// Multiply as polynomials, use Euler's criterion and compute an independent
// circle generator by a rational parametrization.
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <cstdlib>
#include <ctime>
#include <vector>
using namespace std;
using U=uint64_t;
using D=int64_t;
constexpr int N=333,K=1331;
static void test(bool b){if(!b)abort();}
struct Field{
    int x[3];
    Field(int k=0):x{k%11,k/11%11,k/121}{}
    int value()const{return x[0]+11*x[1]+121*x[2];}
    Field operator+(Field w)const{
        for(int i=0;i<3;i++)w.x[i]=(x[i]+w.x[i])%11;
        return w;
    }
    Field operator-()const{
        Field w;
        for(int i=0;i<3;i++)w.x[i]=(11-x[i])%11;
        return w;
    }
    Field operator*(Field w)const{
        int r[5]{};
        for(int i=0;i<=2;i++)for(int j=0;j<=2;j++)r[i+j]+=x[i]*w.x[j];
        for(int i=4;i>2;i--){
            r[i-3]-=4*r[i];
            r[i-2]-=r[i];
        }
        Field v;
        for(int i=0;i<3;i++)v.x[i]=(r[i]%11+11)%11;
        return v;
    }
    Field power(int n)const{
        Field a=1,b=*this;
        for(;n;n>>=1,b=b*b)if(n&1)a=a*b;
        return a;
    }
};
struct E{
    Field u,v;
    E operator*(E z)const{return {u*z.u+ -(v*z.v),u*z.v+v*z.u};}
    bool one()const{return u.value()==1&&!v.value();}
};
static E pt[N+1];
static int sq[K],tau[K],anti[K],op[K],S[N],C[N];
static uint16_t add[K][K],p1[K][N],p2[K][N],linear[3][N];
static signed char sign2[K][K];
struct Count{U one,two;};
static Count values[121][K];
static void field(){
    for(int r=0;r<K;r++){
        Field c(r);
        tau[r]=c.power(11).value();anti[r]=(-c.power(11)).value();op[r]=(-c).value();
        int a=c.power(665).value();
        test((a==0)==(r==0) && (a==0||a==1||a==10));
        sq[r]=a==10?-1:a;
        for(int j=0;j<K;j++)add[r][j]=(c+Field(j)).value();
    }
    test(sq[2]==-1);
    for(int r=0;r<K;r++)for(int j=0;j<K;j++){
        int c=sq[add[r][j]];
        sign2[r][j]=c;
        if(c<0){
            auto& p=values[r%121][j];
            if(r<726)p.one|=U(1)<<(9*(r/121));
            else p.two|=U(1)<<(9*(r/121-6));
        }
    }
    pt[0]={1,0};
    for(int r=1;r<K;r++){
        Field v(r),w=v*v,b=(Field(1)+w).power(K-2);
        E g{(Field(1)+ -w)*b,(v+v)*b};
        for(int i=1;i<=N;i++)pt[i]=pt[i-1]*g;
        if(pt[N].one()&&!pt[111].one()&&!pt[9].one())break;
    }
    test(pt[N].one()&&!pt[111].one()&&!pt[9].one());
    for(int i=0;i<N;i++){
        E z=pt[i],d=pt[2*i%N];
        test((z.u*z.u+z.v*z.v).value()==1);
        for(int j=0;j<K;j++){
            p1[j][i]=(d.u*Field(j)).value();p2[j][i]=(d.v*Field(j)).value();
        }
        linear[0][i]=z.u.value();
        linear[1][i]=z.v.value();
        linear[2][i]=(z.u+ -z.v).value();
    }
}
static int isqrt(D n){
    int a=0,b=1000001;
    while(b-a>1){
        int c=(a+b)/2;
        if(D(c)*c>n)b=c;
        else a=c;
    }
    return a;
}
struct Coordinate{int a,b;};
using Word=array<int,37>;
static Coordinate db[166][37][512];
static void spec(){
    int dummy;
    test(bool(cin>>dummy)&&dummy==25846028);
    for(int& x:C)test(bool(cin>>x)&&abs(x)<=1000000);
    for(int i=0;i<N;i++){
        int x=abs(C[i]),y=isqrt(D(1000000)*1000000-D(x)*x);
        int lo=max(0,x-1),hi=min(1000000,x+1);
        test(isqrt(D(1000000)*1000000-D(lo)*lo)+1<=y+(i?1200:1416));
        test(isqrt(D(1000000)*1000000-D(hi)*hi)>=y-1200);
        S[i]=i<=166?y:-y;
    }
    for(int k=1;k<=166;k++)for(int l=0;l<37;l++){
        // Negative supports of blocks at the nine equally spaced sites.
        Coordinate* z=db[k-1][l];
        for(int j=0;j<9;j++){
            int r=(37*j+l)*k%N;
            for(int a=0;a<(1<<j);a++)z[a+(1<<j)]={z[a].a+2*C[r],z[a].b+2*S[r]};
        }
    }
}
static constexpr D rad=26300000;
static bool possible(const Word& w){
    for(int k=165;k>=0;k--){
        D a=0,b=0;
        for(int j=0;j<37;j++){
            const auto& t=db[k][j][w[j]];
            a+=t.a;b+=t.b;
        }
        if(a*a+b*b>rad*rad)return false;
    }
    return true;
}
static bool direct(const Word& w){
    int size=0;for(int b:w)size+=__builtin_popcount(b);
    test(size==166);
    for(int k=1;k<=166;k++){
        D a=0,b=0;
        for(int i=0;i<N;i++)if(w[i%37]>>(i/37)&1){
            a+=C[k*i%N];b+=S[k*i%N];
        }
        if(4*(a*a+b*b)>rad*rad)return false;
    }
    return true;
}
struct Label{int t,x,y,d;};
static bool keep[3][7][K];
static vector<Label> orbit(){
    vector<Label> reps;
    for(int t:{2,1,0}){
        auto left=[&](int u){return t==0?tau[u]:t==1?anti[u]:tau[tau[u]];};
        auto right=[&](int v){return t==0?anti[v]:t==1?tau[v]:tau[tau[v]];};
        vector<uint8_t> done(K*K);
        int order=t==2?3:6;
        for(int a=K*K-1;a>=0;a--)if(!done[a]){
            int d=0,b=a;
            do{
                test(!done[b]);done[b]=1;++d;b=K*left(b/K)+right(b%K);
            }while(b!=a);
            test(order%d==0);reps.push_back({t,a/K,a%K,d});
        }
        for(int d=1;d<=order;d++)if(order%d==0){
            vector<uint8_t> v(K);
            for(int a=K-1;a>=0;a--)if(!v[a]){
                keep[t][d][a]=true;
                int b=a;
                do{
                    v[b]=1;
                    for(int k=0;k<d;k++)b=left(b);
                }while(b!=a);
            }
        }
    }
    return reps;
}
struct Sweep{
    U total=0,nz[5]{},balanced=0,energy=0,found=0;
    bool control;
    int zeros[K]{},slots[K][4]{};
    int v[N];
    void examine(Label p,int r,int neg){
        if(!keep[p.t][p.d][r])return;
        int z=zeros[r];total++;nz[z]++;
        if(control){
            int a=0,b=0;
            for(int i=0;i<N;i++){
                int k=sign2[r][v[i]];a+=k<0;b+=!k;
            }
            test(a==neg&&b==z);
        }
        if(neg>167||neg+z<166)return;
        Word x{};
        int h[3]{};
        const signed char* s=sign2[r];
        for(int i=0;i<N;i++){
            int b=s[v[i]]<0;
            x[i%37]|=b<<(i/37);
            h[i%3]+=b;
        }
        test(h[0]+h[1]+h[2]==neg);
        for(int a=(1<<z)-1;a>=0;a--){
            int n=neg+__builtin_popcount(a);
            if(n!=166&&n!=167)continue;
            balanced++;
            int u[3]={h[0],h[1],h[2]};
            Word y=x;
            for(int j=0;j<z;j++)if(a>>j&1){
                int i=slots[r][j];y[i%37]^=1<<(i/37);u[i%3]++;
            }
            int e=0;
            for(int b:u)e+=(111-2*b)*(111-2*b);
            switch(e){
              case 11:case 43:case 51:case 75:case 115:case 171:case 179:case 203:
              case 243:case 267:case 275:case 331:case 371:case 395:case 403:case 435:break;
              default:continue;
            }
            energy++;
            if(n==167)for(int& w:y)w^=511;
            bool ok=possible(y);
            if(ok||control)test(ok==direct(y));
            if(ok){
                ++found;cout<<"hit "<<p.t<<" "<<p.x<<" "<<p.y<<" "<<r<<" "<<a<<" "<<n<<" ";
                for(int i=0;i<N;i++)cout<<((y[i%37]>>(i/37)&1)?'-':'+');
                cout<<endl;
            }
        }
    }
    void run(Label p){
        for(int i=N;i--;){
            int u=add[p1[p.x][i]][p2[p.y][i]];
            int t=v[i]=add[u][linear[p.t][i]];
            int z=op[t];test(zeros[z]<4);slots[z][zeros[z]++]=i;
        }
        for(int k=0;k<121;k++){
            U a=0,b=0;
            for(int i:v){
                auto t=values[k][i];a+=t.one;b+=t.two;
            }
            for(int i=0;i<6;i++,a>>=9)examine(p,k+121*i,int(a&511));
            for(int i=6;i<11;i++,b>>=9)examine(p,k+121*i,int(b&511));
        }
        for(int i:v)zeros[op[i]]=0;
    }
};
int main(int argc,char**){
    field();spec();auto labels=orbit();
    cout<<"catalogue "<<labels.size()<<endl;
    int l,r;
    while(cin>>l>>r){
        test(l>=0&&l<r&&r<=int(labels.size()));
        auto start=clock();
        Sweep a{};a.control=argc==2;
        for(int i=l;i<r;i++)a.run(labels[i]);
        cout<<"range "<<l<<" "<<r<<" "<<a.total;
        for(auto v:a.nz)cout<<" "<<v;
        cout<<" "<<a.balanced<<" "<<a.energy<<" "<<a.found<<endl;
        cerr<<"cpu "<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
    }
    test(cin.eof());
}
