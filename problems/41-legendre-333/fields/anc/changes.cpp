// Sign of a quadratic polynomial on a cyclic subgroup of the unit circle.
// The three gauges of the highest coefficient are u, v, and u+v.
// Encode 11 field translates in a pair of byte-packed sums.
#include <array>
#include <algorithm>
#include <string>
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
static constexpr int bits=6,blocks=(n+bits-1)/bits;
struct XY{int u,v;};
struct Group{
    int x[4]{},y[4]{};
    void add(const Group& t){
        for(int i=0;i<4;i++){x[i]+=t.x[i];y[i]+=t.y[i];}
    }
};
static Group pick[42][blocks][1<<bits];
static void setup(){
    for(int k=0;k<42;k++)for(int r=0;r<blocks;r++)for(int b=1;b<(1<<bits);b++){
        auto& g=pick[k][r][b];g=pick[k][r][b&(b-1)];
        int j=r*bits+__builtin_ctz(b);
        if(j>=n)continue;
        for(int i=0;i<4;i++){
            int t=(4*k+i+1)*j%n;
            g.x[i]-=2*cs[t];g.y[i]-=2*cs[(t+111)%n];
        }
    }
}
static constexpr int radius=5, lim=21+radius*2;
static unsigned char mark[lim+1][lim+1][lim+1];
static bool enough(int u,int v,int w,int k){
    if(max({abs(u),abs(v),abs(w)})>lim)return false;
    return mark[(u+lim)/2][(v+lim)/2][(w+lim)/2]<=k;
}
struct XY2{int x,y,k;I norm2()const{return 4*(I(x)*x+I(x)*y+I(y)*y);}};
static XY delta[333][166],transpose[166][333];static I bounds[radius+1];
static void prepare(){
    for(int d=0;d<=radius;d++){
        I L=cut+2000000*d;
        bounds[d]=3*L*L;
    }
    for(int u=-lim;u<=lim;u+=2)for(int v=-lim;v<=lim;v+=2)for(int w=-lim;w<=lim;w+=2){
        int best=100;
        for(int i=-21;i<=21;i+=2)for(int j=-21;j<=21;j+=2){
            int k=1-i-j,e=i*i+j*j+k*k;
            if(e<=446&&okenergy[e])for(int d:{-1,1})
                best=min(best,(abs(u-d*i)+abs(v-d*j)+abs(w-d*k))/2);
        }
        mark[(u+lim)/2][(v+lim)/2][(w+lim)/2]=best;
    }
    for(int i=0;i<n;i++)for(int s=0;s<166;s++)transpose[s][i]=delta[i][s]={-2*cs[i*(s+1)%n],-2*cs[(i*(s+1)+111)%n]};
}
struct Search{
    int z[q]{},where[q][4]{};
    F v[n]{};
    U total=0,nz[5]{},bases=0,pruned=0,hit=0,walk[radius+1]{},outer[radius+1]{};
    bool zero[n]{};
    int sign[n]{},changes[radius+1]{};
    Entry w0{};int c0=0,mask0=0;
    XY2 queue[radius+1][166];
    void show(int dep){
        int a[n],sum=0,H[3]{};
        for(int i=0;i<n;i++)a[i]=sign[i];
        for(int i=0;i<dep;i++){need(!zero[changes[i]]);a[changes[i]]*=-1;}
        for(int i=0;i<n;i++){sum+=a[i];H[i%3]+=a[i];}
        int e=H[0]*H[0]+H[1]*H[1]+H[2]*H[2];
        need(abs(sum)==1&&e<=446&&okenergy[e]);
        for(int s=1;s<=166;s++){
            I x=0,y=0;
            for(int j=0;j<n;j++)if(a[j]<0){x-=2*cs[j*s%n];y-=2*cs[(j*s+111)%n];}
            need((2*x+y)*(2*x+y)+3*y*y<=bounds[0]);
        }
        ++hit;
        cout<<"hit "<<w0.t<<" "<<w0.x<<" "<<w0.y<<" "<<c0<<" "<<mask0<<" "<<dep;
        for(int i=0;i<dep;i++)cout<<" "<<changes[i];
        cout<<" ";for(int i:a)cout<<(sum*i>0?'+':'-');
        cout<<endl;
    }
    I score[333],suffix[334][radius+1]{};
    I project(){
        // Choose integer directions near the outward normals, then
        // use the rounded integer support function of each ellipse.
        fill(score,score+n,I(0));
        I need_total=0;
        for(int j=0;j<166;j++){
            auto p=queue[0][j];I m=p.norm2();
            if(m<=bounds[0])continue;
            I d=(m-bounds[0])/1000000000000LL;
            int a=clamp(int(d*(2*p.x+p.y)/3000000000LL),-30,30);
            int b=clamp(int(d*(p.x+2*p.y)/3000000000LL),-30,30);
            I u=(a*a-a*b+b*b)*I(cut)*cut;
            I l=0,h=1500000000;
            while(h-l>1){
                I v=(h+l)/2;
                if(v*v>=u)h=v;
                else l=v;
            }
            need(h*h>=u);
            I gap=I(a)*p.x+I(b)*p.y-h;
            if(gap<=0)continue;
            need_total+=gap;
            auto z=transpose[j];
            for(int i=0;i<n;i++)score[i]-=I(a*z[i].u+b*z[i].v);
        }
        for(int i=n-1;i>=0;i--){
            score[i]*=zero[i]?0:sign[i];
            for(int k=1;k<=radius;k++)
                suffix[i][k]=max(suffix[i+1][k],suffix[i+1][k-1]+score[i]);
        }
        return need_total;
    }
    template<int dep>
    void visit(int lo,const int* u,I amount){
        for(int i=lo;i<n;i++){
            if(zero[i]||score[i]+suffix[i+1][radius-dep]<amount)continue;
            int h[3]={u[0],u[1],u[2]};int d=sign[i];h[i%3]-=2*d;
            if(!enough(h[0],h[1],h[2],radius-dep))continue;
            ++outer[dep];
            bool admit=true;I worst=0;
            auto* src=queue[dep-1];auto* r=queue[dep];
            for(int j=0;j<166;j++){
                auto b=src[j];auto a=delta[i][b.k];
                b.x+=d*a.u;b.y+=d*a.v;
                I m=b.norm2();
                if(m>bounds[radius-dep]){admit=false;break;}
                worst=max(worst,m);
                if constexpr(dep<radius)r[j]=b;
            }
            if(!admit)continue;
            ++walk[dep];changes[dep-1]=i;
            if(worst<=bounds[0]&&enough(h[0],h[1],h[2],0))show(dep);
            if constexpr(dep<radius)visit<dep+1>(i+1,h,amount-score[i]);
        }
    }
    void testbase(const uint8_t* b,const int* h){
        ++bases;auto r=queue[0];
        for(int k=0;k<42;k++){
            Group g{};
            const auto& p=pick[k];
            for(int j=0;j<blocks;j++)g.add(p[j][b[j]]);
            for(int j=0;j<4&&4*k+j<166;j++){
                int s=4*k+j;r[s]={g.x[j],g.y[j],s};
                if(r[s].norm2()>bounds[radius])return;
            }
        }
        ++pruned;
        for(int i=0;i<n;i++)sign[i]=1-2*(b[i/bits]>>(i%bits)&1);
        I threshold=project();
        if(suffix[0][radius]<threshold)return;
        ++walk[0];
        partial_sort(r,r+16,r+166,[](auto a,auto b){return a.norm2()>b.norm2();});
        visit<1>(0,h,threshold);
    }
    void attempt(Entry w,int c,int a,int b,int d){
        if(!good[w.t][w.d][c])return;
        total++;int r=z[c];nz[r]++;
        if(abs(a+b+d)>r+1+2*radius)return;
        bool setup=false;uint8_t base[blocks]{};
        for(int h0=0;h0<(1<<r);h0++){
            int u[3]={a,b,d};
            for(int i=0;i<r;i++)u[where[c][i]%3]+=1-2*(h0>>i&1);
            if(!enough(u[0],u[1],u[2],radius))continue;
            if(!setup){
                auto* m=minus0[c];
                for(int j=0;j<blocks;j++){
                    int l=0;
                    for(int i=0;i<bits;i++)if(j*bits+i<n)l|=m[v[j*bits+i]]<<i;
                    base[j]=l;
                }
                for(int i=0;i<r;i++)zero[where[c][i]]=true;
                setup=true;
            }
            for(int i=0;i<r;i++){
                int j=where[c][i];base[j/bits]=(base[j/bits]&~(1<<(j%bits)))|(((h0>>i)&1)<<(j%bits));
            }
            w0=w;c0=c;mask0=h0;testbase(base,u);
        }
        for(int i=0;i<r;i++)zero[where[c][i]]=false;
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
    need(argc==1||argc==2);init();setup();prepare();
    if(argc==2){
        string x;
        while(cin>>x){
            need(x.size()==n);Search a;
            uint8_t b[blocks]{};int u[3]{};
            for(int j=0;j<n;j++){
                need(x[j]=='-'||x[j]=='+');
                u[j%3]+=x[j]=='-'?-1:1;
                if(x[j]=='-')b[j/bits]|=1<<(j%bits);
            }
            a.testbase(b,u);cout<<"planted "<<a.hit<<endl;
        }
        return 0;
    }
    auto cases=entries();
    cout<<"catalogue "<<cases.size()<<endl;
    int l,r;
    while(cin>>l>>r){
        need(l>=0&&l<r&&r<=int(cases.size()));
        auto t=clock();Search a;
        for(int i=l;i<r;i++)a.solve(cases[i]);
        cout<<"range "<<l<<" "<<r<<" "<<a.total;
        for(auto z:a.nz)cout<<" "<<z;
        cout<<" "<<a.bases<<" "<<a.pruned<<" "<<a.hit;
        cout<<" "<<a.walk[0];for(int k=1;k<=radius;k++)cout<<" "<<a.outer[k]<<" "<<a.walk[k];
        cout<<endl;
        cerr<<"cpu "<<double(clock()-t)/CLOCKS_PER_SEC<<endl;
    }
    need(cin.eof());
}
