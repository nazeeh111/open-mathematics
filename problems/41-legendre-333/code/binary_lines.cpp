// Single 36-dimensional component and an arbitrary binary word of period nine.
// Integer Fourier screen on the complete 333 signs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <cstdlib>
using namespace std;
using I=int64_t;
using U=uint64_t;
using Row=array<int,9>;
constexpr U B=(U(1)<<37)-1, one=B-1, N=B>>1;
static void test(bool b){if(!b){cerr<<"binary row failure\n";exit(2);}}
static U shift(U a,int k){return ((a<<k)&B)|(a>>(37-k));}
static U step(U a){return a^shift(a,2)^shift(a,3)^shift(a,6);}
static U mul(U a,U b){
    U t=0;
    while(b){int j=__builtin_ctzll(b);b&=b-1;t^=shift(a,j);}
    return t;
}
static U power(U a,U k){
    U b=one;
    for(;k;k>>=1,a=mul(a,a))if(k&1)b=mul(b,a);
    return b;
}
struct Z{int x,y;};
static Z operator+(Z a,Z b){return {a.x+b.x,a.y+b.y};}
static Z operator-(Z a,Z b){return {a.x-b.x,a.y-b.y};}
static Z operator*(int t,Z a){return {t*a.x,t*a.y};}
static bool ok(Z a){
    I x=a.x,y=a.y;
    return 4*(x*x+x*y+y*y)<=3*I(25846400)*25846400;
}
struct Tab{
    Z q[2560];
    void setup(Z c[37]){
        for(int i=0;i<4;i++){
            int n=i==3?10:9;
            Z* v=q+512*i;
            v[0]={0,0};
            for(int j=0;j<n;j++)v[0]=v[0]+c[9*i+j];
            for(int j=1;j<(1<<n);j++)
                v[j]=v[j&(j-1)]-2*c[9*i+__builtin_ctz(j)];
        }
    }
    Z operator()(U a)const{
        return (q[a&511]+q[512+(a>>9&511)])+(q[1024+(a>>18&511)]+q[1536+(a>>27)]);
    }
};
static int co[333];
static Tab tab[19][9];
static Z omega[9][9];
static Z angle(int x){return {co[x%333],co[(x+111)%333]};}
static bool allowed(int p){
    for(int i:{16,64,76,112,172,256,268,304})if(p==i||p==668-i)return true;
    return false;
}
static int idx(int a,int b,int c){
    return ((a+19)/4*11+(b+19)/4)*11+(c+19)/4;
}
struct Letter{
    int number=0,val[8]{},word[8]{},reverse[35]{};
    void init(int a,int b,int c){
        for(int j=0;j<8;j++){
            int v=(j&1?-a:a)+(j&2?-b:b)+(j&4?-c:c);
            if(abs(v)>17)continue;
            val[number]=v;
            int m=(j&1)|((j&2)<<2)|((j&4)<<4);
            reverse[17+v]|=1<<number;word[number++]=m;
        }
    }
};
static Letter letters[1331];
static bool ord[35][35],small[512];
static int h;
static void setup(){
    test(power(77,N)==one&&step(one)==77);
    for(int p:{3,5,7,13,19,37,73,109})test(power(77,N/p)!=one&&N%p==0);
    int bound;test(bool(cin>>bound)&&bound==25846028);
    for(int& x:co)test(bool(cin>>x));
    for(int q=0;q<9;q++){
        for(int r=0;r<9;r++)omega[q][r]=angle(37*r*q);
        for(int k=1;k<=18;k++){
            Z y[37];
            for(int j=0;j<37;j++)y[j]=angle(37*q+9*k*j);
            tab[k][q].setup(y);
        }
    }
    for(int a=-19;a<=21;a+=4)for(int b=-19;b<=21;b+=4)for(int c=-19;c<=21;c+=4)
        letters[idx(a,b,c)].init(a,b,c);
    for(int a=-17;a<=17;a+=2)for(int b=-17;b<=17;b+=2){
        int c=1-a-b;
        ord[a+17][b+17]=(abs(c)<=17&&allowed((3*(a*a+b*b+c*c)-1)/2));
    }
    for(int x=0;x<512;x++){
        bool t=true;
        for(int v=0;v<9;v+=3)for(int u:{1,4,7}){
            int y=0;
            for(int i=0;i<9;i++)y|=((x>>((u*i+v)%9))&1)<<i;
            if(y<x)t=false;
        }
        small[x]=t;
    }
}
struct Search{
    U n[10]{},sy=0,sq=0;
    U rows[9]{};
    Row v{};
    void check(int k,int mask){
        if(h==3&&!small[mask])return;
        n[4]++;
        int x[9],sum=0;
        U w[9];
        for(int r=0;r<9;r++){
            x[r]=(mask>>r&1)?-v[r]:v[r];
            w[r]=rows[r]^((mask>>r&1)?B:0);
            sum+=x[r];
        }
        test(sum==1);
        for(int q:{1,2,4}){
            Z a{};
            for(int r=0;r<9;r++)a=a+x[r]*omega[q][r];
            if(!ok(a))return;
        }
        n[5]++;
        for(int t=1;t<=18;t++){
            for(int q:{1,2,4,5,7,8,3,6,0}){
                Z a{};
                for(int r=0;r<9;r++)a=a+tab[t][q*r%9](w[r]);
                if(!ok(a))return;
            }
            if(t==1)n[6]++;
            if(t==6)n[7]++;
        }
        n[8]++;
        U sig=U(k)*512+mask;
        sy+=sig;sq+=sig*sig;
        cout<<"row "<<h<<" "<<k<<" "<<mask<<" ";
        for(int j=0;j<333;j++)cout<<((w[j%9]>>(j%37))&1?'-':'+');
        cout<<"\n";
    }
    void screen(U k){
        n[2]++;
        int q=0;
        for(int r=0;r<9;r++){
            int a=37-2*__builtin_popcountll(rows[r]);
            q+=a*a;
            if(q>585||abs(a)>21)return;
            v[r]=a;
        }
        n[3]++;
        const auto& a=letters[idx(v[0],v[3],v[6])];
        const auto& b=letters[idx(v[1],v[4],v[7])];
        const auto& c=letters[idx(v[2],v[5],v[8])];
        for(int i=0;i<a.number;i++)for(int j=0;j<b.number;j++){
            int x=a.val[i],y=b.val[j];
            if(!ord[17+x][17+y])continue;
            int f=a.word[i]|(b.word[j]<<1);
            for(int set=c.reverse[18-x-y];set;set&=set-1){
                int m=f|(c.word[__builtin_ctz(set)]<<2);
                check(int(k),m);
            }
        }
    }
    void run(int a,int b){
        U m=N/(37*h),z=power(77,N/h),e=power(77,a);
        test(b>a&&a>=0&&U(b)<=m);
        for(int j=0;j<9;j++){
            rows[j]=e;e=mul(e,z);
        }
        for(U k=a;k<U(b);k++){
            U l=k;int d=0;
            do{l+=l;if(l>=m)l-=m;d++;}while(l>k);
            if(l==k){
                test(d<=36&&36%d==0);
                n[0]+=d;n[1]+=d*37*h;
                screen(k);
            }
            for(int j=0;j<h;j++)rows[j]=step(rows[j]);
            if(h==3)for(int j=3;j<9;j++)rows[j]=rows[j-3];
        }
        e=power(77,b);
        for(U row:rows){test(row==e);e=mul(e,z);}
        cout<<"done "<<h<<" "<<a<<" "<<b;
        for(int j=0;j<9;j++)cout<<" "<<n[j];
        cout<<" "<<sy<<" "<<sq<<endl;
    }
};
int main(){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    setup();
    int a,b;
    while(cin>>h>>a>>b){
        test(h==3||h==9);
        auto t=clock();
        Search s{};s.run(a,b);
        cerr<<"cpu "<<h<<" "<<a<<" "<<b<<" "<<double(clock()-t)/CLOCKS_PER_SEC<<endl;
    }
    test(cin.eof());
}
