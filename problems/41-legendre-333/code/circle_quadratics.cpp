// Sign of a quadratic polynomial on a cyclic subgroup of the unit circle.
// The three gauges of the highest coefficient are u, v, and u+v.
// Encode 11 field translates in a pair of byte-packed sums.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using I=int64_t;
static constexpr int n=333,q=1331,cut=25846400;
using F=uint16_t;
static void need(bool b){if(!b)abort();}
static F add[q][q],mul[q][q],neg[q],fro[q];
static int sign0[q],cs[n];
static bool okenergy[446];
static F A[q][n],B[q][n],G[3][n];
static unsigned char minus0[q][q];
struct Pair{U a=0,b=0;};
static Pair table[q/11][q];
static int pos(int x){return (x%11+11)%11;}
static F key(int x,int y,int z){return pos(x)+11*pos(y)+121*pos(z);}
static void init(){
    int temp;
    need(bool(cin>>temp)&&temp==25846028);
    for(int& x:cs)need(bool(cin>>x)&&abs(x)<=1000000);
    for(int i=0;i<q;i++){
        int a=i%11,b=i/11%11,c=i/121;
        neg[i]=key(-a,-b,-c);
        for(int j=0;j<q;j++){
            int d=j%11,e=j/11%11,f=j/121;
            int k=b*f+c*e,r=c*f;
            add[i][j]=key(a+d,b+e,c+f);
            mul[i][j]=key(a*d-4*k,a*e+b*d-k-4*r,a*f+b*e+c*d-r);
        }
    }
    fill(sign0+1,sign0+q,-1);
    for(int i=0;i<q;i++){
        if(i)sign0[mul[i][i]]=1;
        int z=1;
        for(int j=0;j<11;j++)z=mul[i][z];
        fro[i]=z;
    }
    need(sign0[0]==0&&sign0[2]==-1&&sign0[q-1]!=0);
    need(count(sign0,sign0+q,1)==665);
    for(int i=0;i<q;i++){
        need(fro[fro[fro[i]]]==i&&sign0[i]==sign0[fro[i]]);
        for(int a=0;a<q;a++){
            int s=sign0[add[i][a]];
            minus0[a][i]=s<0;
            Pair& p=table[a/11][i];
            int j=a%11;
            if(j<6)p.a|=U(1+s)<<(8*j);
            else p.b|=U(1+s)<<(8*(j-6));
        }
    }
    int x=1,y=0;
    for(int j=0;j<n;j++){
        need((!j||x!=1||y)&&add[mul[x][x]][mul[y][y]]==1);
        for(int a=0;a<q;a++)A[a][j]=mul[a][x],B[a][j]=mul[a][y];
        int z=add[mul[x][665]][neg[mul[y][694]]];
        y=add[mul[x][694]][mul[y][665]];x=z;
    }
    need(x==1&&y==0);
    for(int j=0;j<n;j++){
        int u=A[1][2*j%n],v=B[1][2*j%n];
        G[0][j]=u;G[1][j]=v;G[2][j]=add[u][v];
    }
    for(int i=-21;i<=21;i+=2)for(int j=-21;j<=21;j+=2){
        int k=1-i-j,e=i*i+j*j+k*k;
        if(e<=446)okenergy[446-e]=true;
    }
}
struct Entry{int t,x,y,d;};
static int step(int i,int t,bool y){
    if(t==2)return fro[fro[i]];
    int z=fro[i];return ((t==1)^y)?neg[z]:z;
}
static bool good[3][7][q];
static vector<Entry> entries(){
    vector<Entry> a;
    for(int t=0;t<3;t++){
        int l=t<2?6:3;
        for(int d=1;d<=l;d++)if(l%d==0)for(int c=0;c<q;c++){
            int u=c,v=c;
            for(int i=1;i<=l;i++){
                u=step(u,t,false);
                if(i%d==0)v=min(v,u);
            }
            need(u==c);good[t][d][c]=v==c;
        }
        for(int b=0;b<q;b++)for(int u=0;u<q;u++){
            int i=u,j=b,d=0;
            do{
                i=step(i,t,false);j=step(j,t,true);d++;
                if(j*q+i<=b*q+u)break;
            }while(d<l);
            need(j*q+i<=b*q+u);
            if(i==u&&j==b)a.push_back({t,i,j,d});
        }
    }
    return a;
}
static constexpr int blocks=(n+7)/8;
struct XY{int u,v;};
static XY basis[166][blocks][256];
static void setup(){
    for(int s=1;s<=166;s++)for(int r=0;r<blocks;r++){
        auto w=basis[s-1][r];
        for(int k=1;k<256;k++){
            int j=8*r+__builtin_ctz(k);
            w[k]=w[k&(k-1)];
            if(j>=n)continue;
            w[k].u-=2*cs[j*s%n];w[k].v-=2*cs[(j*s+111)%n];
        }
    }
}
static bool spectral(const uint8_t* v){
    for(int s=0;s<166;s++){
        int x=0,y=0;
        for(int j=0;j<blocks;j++){
            auto t=basis[s][j][v[j]];x+=t.u;y+=t.v;
        }
        I u=x,w=y;
        if(4*(u*u+u*w+w*w)>3*I(cut)*cut)return false;
    }
    return true;
}
static bool literal(const uint8_t* v){
    int wt=0;
    for(int i=0;i<n;i++)wt+=v[i/8]>>(i%8)&1;
    need(wt==166);
    for(int s=1;s<=166;s++){
        I a=0,b=0;
        for(int j=0;j<n;j++)if(v[j/8]>>(j%8)&1){
            a-=2*cs[j*s%n];b-=2*cs[(j*s+111)%n];
        }
        if((2*a+b)*(2*a+b)+3*b*b>3*I(cut)*cut)return false;
    }
    return true;
}
struct Search{
    int z[q]{},where[q][4]{};
    F v[n];
    U total=0,nz[5]{},balanced=0,profile=0,hit=0;
    bool brute=false;
    void check(Entry w,int c,int mask,int sum){
        uint8_t b[blocks]{};
        const auto* m=minus0[c];
        for(int i=0;i<n;i++)b[i/8]|=m[v[i]]<<(i%8);
        for(int k=0;k<z[c];k++)if(mask>>k&1){
            int i=where[c][k];b[i/8]|=1<<(i%8);
        }
        if(sum<0){
            for(auto& x:b)x^=255;
            b[blocks-1]&=(1<<(n%8))-1;
        }
        bool ok=spectral(b);
        if(brute||ok)need(ok==literal(b));
        if(!ok)return;
        ++hit;
        cout<<"hit "<<w.t<<" "<<w.x<<" "<<w.y<<" "<<c<<" "<<mask<<" "<<sum<<" ";
        for(int i=0;i<n;i++)cout<<((b[i/8]>>(i%8)&1)?'-':'+');
        cout<<endl;
    }
    void attempt(Entry w,int c,int a,int b,int d){
        if(!good[w.t][w.d][c])return;
        total++;int r=z[c];nz[r]++;
        if(brute){
            int l[3]{};
            for(int i=0;i<n;i++)l[i%3]+=sign0[add[c][v[i]]];
            need(a==l[0]&&b==l[1]&&d==l[2]);
        }
        if(abs(a+b+d)>r+1)return;
        for(int h0=0;h0<(1<<r);h0++){
            int s=a+b+d+r-2*__builtin_popcount(unsigned(h0));
            if(abs(s)!=1)continue;
            balanced++;
            int u[3]={a,b,d};
            for(int i=0;i<r;i++)u[where[c][i]%3]+=1-2*(h0>>i&1);
            int e=u[0]*u[0]+u[1]*u[1]+u[2]*u[2];
            if(e>446||!okenergy[e])continue;
            ++profile;check(w,c,h0,s);
        }
    }
    void solve(Entry w){
        for(int i=0;i<n;i++){
            int a=v[i]=add[G[w.t][i]][add[A[w.x][i]][B[w.y][i]]];
            int c=neg[a];need(z[c]<4);where[c][z[c]++]=i;
        }
        for(int k=0;k<q/11;k++){
            const Pair* const tab=table[k];
            Pair x{},y{},b{};
            for(int i=0;i<n;i+=3){
                auto s=tab[v[i]],t=tab[v[i+1]],u=tab[v[i+2]];
                x.a+=s.a;x.b+=s.b;y.a+=t.a;y.b+=t.b;b.a+=u.a;b.b+=u.b;
            }
            for(int j=0;j<6;j++,x.a>>=8,y.a>>=8,b.a>>=8)
                attempt(w,11*k+j,int(x.a&255)-111,int(y.a&255)-111,int(b.a&255)-111);
            for(int j=0;j<5;j++,x.b>>=8,y.b>>=8,b.b>>=8)
                attempt(w,11*k+6+j,int(x.b&255)-111,int(y.b&255)-111,int(b.b&255)-111);
        }
        for(int i=0;i<n;i++)z[neg[v[i]]]=0;
    }
};
int main(int argc,char**){
    need(argc==1||argc==2);init();setup();auto cases=entries();
    cout<<"catalogue "<<cases.size()<<endl;
    int l,r;
    while(cin>>l>>r){
        need(l>=0&&l<r&&r<=int(cases.size()));
        auto t=clock();Search a;a.brute=argc==2;
        for(int i=l;i<r;i++)a.solve(cases[i]);
        cout<<"range "<<l<<" "<<r<<" "<<a.total;
        for(auto z:a.nz)cout<<" "<<z;
        cout<<" "<<a.balanced<<" "<<a.profile<<" "<<a.hit<<endl;
        cerr<<"cpu "<<double(clock()-t)/CLOCKS_PER_SEC<<endl;
    }
    need(cin.eof());
}
