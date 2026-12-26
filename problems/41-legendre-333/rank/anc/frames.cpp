// Enumerate all frames at totals from totals.cpp. The matrix rows are trits.
// Stage counts are independently recomputed by check_frames.cpp.
#include <algorithm>
#include <map>
#include <numeric>
#include <string>
#include <set>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <vector>
using namespace std;
struct E {
    int x=0,y=0;
    bool operator<(E b)const{return x==b.x?y<b.y:x<b.x;}
    bool operator==(E b)const{return x==b.x&&y==b.y;}
    E operator+(E b)const{return {x+b.x,y+b.y};}
    E operator-(E b)const{return {x-b.x,y-b.y};}
    E operator*(E b)const{return {x*b.x-y*b.y,y*b.x+(x-y)*b.y};}
    E bar()const{return {x-y,-y};}
    int n()const{return x*x-x*y+y*y;}
    E rotate()const{return {-y,x-y};}
};
static void ok(bool b){if(!b)abort();}
using W=array<E,6>;
using A=array<int,3>;
static const E H[7]={{},{1,0},{0,1},{-1,-1},{-1,0},{0,-1},{1,1}};
static int name(E x){
    int a=abs(x.x), b=abs(x.y), c=abs(x.x-x.y);
    return min({a,b,c})*16+max({a,b,c});
}
static int span[8192];
static A tern[13];
static int cross(A a,A b,A c){
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);
}
static void begin0(){
    for(int i=0;i<13;i++)tern[i]={i%3-1,i/3%3-1,i/9-1};
    for(int i=0;i<13;i++)for(int j=i+1;j<13;j++)for(int k=j+1;k<13;k++){
        int d=abs(cross(tern[i],tern[j],tern[k]));
        span[(1<<i)|(1<<j)|(1<<k)]=d;
    }
    for(int s=1;s<8192;s++)for(int q=s;q;q&=q-1)span[s]=max(span[s],span[s^(q&-q)]);
}
using Dig=array<int,6>;
using U=uint64_t;
static map<Dig,vector<int>> classes;
static vector<W> data0;
static vector<Dig> keys;
static array<int,256> pos;
static vector<U> keys0;
static void input(){
    W z;
    while(cin>>z[0].x){
        ok(bool(cin>>z[0].y));
        Dig key{};
        for(int i=0;i<6;i++){
            if(i)ok(bool(cin>>z[i].x>>z[i].y));
            key[i]=name(z[i]);pos[key[i]]=1;
        }
        sort(key.begin(),key.end());
        classes[key].push_back(int(data0.size()));data0.push_back(z);
    }
    int k=0;
    for(int& i:pos)if(i)i=++k;
    ok(k<64);
    for(auto& a:classes){
        keys.push_back(a.first);
        U m=0;
        for(int u:a.first)m|=U(1)<<pos[u];
        keys0.push_back(m);
    }
    cout<<"input "<<k<<" "<<data0.size()<<" "<<keys.size()<<endl;
}
using B=array<int,4>;

using UV=array<W,3>;
static U steps[10]{};
static map<A,U> counts;
static A imaginary(W x,W y){
    int h=0;
    E f{};
    for(int i=0;i<6;i++){
        int j=i%3==2?i-2:i+1;
        h+=(x[i]*y[i].bar()).y;
        E b=x[j]*y[i].bar()-y[j]*x[i].bar();
        f=f+(j<i?b.rotate().rotate():b);
    }
    return {h,f.x,f.y};
}
static int rank3(A x,A y,A z){
    if(cross(x,y,z))return 3;
    A col[3];
    for(int j=0;j<3;j++)col[j]={x[j],y[j],z[j]};
    for(int j=0;j<3;j++)for(int k=j+1;k<3;k++)
        for(int r=0;r<3;r++)for(int t=r+1;t<3;t++)
            if(col[j][r]*col[k][t]!=col[k][r]*col[j][t])return 2;
    return (x!=A{} || y!=A{} || z!=A{})?1:0;
}
static bool rational(UV& v){
    E e{};
    for(int i=0;i<3;i++)for(int j=0;j<=i;j++){
        E s{};
        for(int k=0;k<6;k++){
            int h=k%3==2?k-2:k+1;
            E a=v[i][h]*v[j][k].bar()+v[j][h]*v[i][k].bar();
            s=s+(h<k?a.rotate().rotate():a);
        }
        if(!(s==e))return false;
    }
    return true;
}
static int pack(W u){
    int r=0;
    for(E p:u){int i=0;while(i<7&&!(p==H[i]))i++;ok(i<7);r=r*7+i;}
    return r;
}
static array<int,3> pivot[8192];
static int pivot_code(A x){
    int k=13+x[0]+3*x[1]+9*x[2];return min(k,26-k);
}
static void prepare(){
    for(int s=0;s<8192;s++)if(span[s]){
        bool done=false;
        for(int i=0;i<13&&!done;i++)if(s>>i&1)
        for(int j=i+1;j<13&&!done;j++)if(s>>j&1)
        for(int k=j+1;k<13&&!done;k++)if((s>>k&1)&&abs(cross(tern[i],tern[j],tern[k]))==span[s]){
            pivot[s]={i,j,k};done=true;
        }
        ok(done);
    }
}
static A arrayT(int i,const UV& v){
    A s{};
    for(int k=0;k<3;k++)s[k]=i%2?v[k][i/2].y:v[k][i/2].x;
    return s;
}
static int dot(A a,A b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
static A vec(A a,A b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
static A scale(A a,int n){return {a[0]*n,a[1]*n,a[2]*n};}
static A sum(A a,A b){return {a[0]+b[0],a[1]+b[1],a[2]+b[2]};}
static int row_mask(const UV& v){
    int m=0;
    for(int j=0;j<12;j++){
        int i=pivot_code(arrayT(j,v));
        if(i<13)m|=1<<i;
    }
    return m;
}
struct Label{W u;A num;int wt,code;};
static vector<Label> alphabet(int m,const UV& v){
    auto [i,j,k]=pivot[m];A p=tern[i],q=tern[j],r=tern[k];
    int d=cross(p,q,r);
    A a=vec(q,r),b=vec(r,p),c=vec(p,q);
    vector<Label> out;
    for(A w:tern){
        A t=sum(scale(a,w[0]),sum(scale(b,w[1]),scale(c,w[2])));
        if(d<0)t=scale(t,-1);
        if(any_of(t.begin(),t.end(),[&](int f){return abs(f)>abs(d);}))continue;
        W u;bool good=true;int n=0;
        for(int l=0;l<6;l++){
            int x=dot(t,arrayT(2*l,v)),y=dot(t,arrayT(2*l+1,v));
            if(x%d||y%d){good=false;break;}
            u[l]={x/abs(d),y/abs(d)};if(u[l].n()>1){good=false;break;}
            n+=u[l].n();
        }
        if(good)out.push_back({u,t,n,pack(u)});
    }
    ok(out.size()>=3);
    return out;
}
static vector<array<E,3>> avail[6];
static UV cur;
static int a,b,c,d;
static size_t wi;
static U okcount=0;
static void run0(int slot){
    if(slot<6){
        for(auto& r:avail[slot]){
            for(int t=0;t<3;t++)cur[t][slot]=r[t];
            run0(slot+1);
        }
        return;
    }
    steps[0]++;
    int m=row_mask(cur);
    if(!span[m])return;
    steps[1]++;
    ok(span[m]>=d);
    int g=rank3(imaginary(cur[0],cur[1]),imaginary(cur[1],cur[2]),imaginary(cur[2],cur[0]));
    bool rat=rational(cur);
    if(!rat&&g>=2)return;
    steps[2]++;
    auto F=alphabet(m,cur);
    int n=0;
    for(auto& u:F)n=max(n,u.wt);
    if(n<5)return;
    steps[3]++;
    counts[{g,int(rat),int(F.size())}]++;
    {
        cout<<wi<<" "<<a<<" "<<b<<" "<<c<<" "<<d;
        for(auto u:cur)cout<<" "<<pack(u);
        cout<<"\n";
    }
    okcount++;
    return;
}
static void tryjob(int i,int x,int y,int z,int denom){
    a=x;b=y;c=z;d=denom;
    for(int idx:classes.at(keys[i])){
        wi=idx;
        auto T=data0[idx];
        for(int j=0;j<6;j++){
            avail[j].clear();
            for(E u:H)for(E v:H)for(E w:H)if(a*u.x+b*v.x+c*w.x==d*T[j].x&&a*u.y+b*v.y+c*w.y==d*T[j].y)
                avail[j].push_back({u,v,w});
            ok(!avail[j].empty());
        }
        run0(0);
    }
}
static int run(int d,int a,int b,int c){
    int s=0;
    for(int j=0;j<13;j++){
        auto [x,y,z]=tern[j];
        int u=a*x+b*y+c*z;
        if(u%d==0 && abs(u)<=14*d)s|=1<<j;
    }
    if(span[s]<d)return 0;
    if(d==3 && span[s]!=3)return 0;

    U mask=0;
    for(E u:H)for(E v:H)for(E w:H){
        int x=a*u.x+b*v.x+c*w.x;
        int y=a*u.y+b*v.y+c*w.y;
        if(x%d||y%d)continue;
        E h{x/d,y/d};
        if(h.n()>167)continue;
        int r=name(h);
        mask|=U(1)<<pos[r];
    }

    for(int i=0;i<int(keys.size());i++)if(!(keys0[i]&~mask))tryjob(i,a,b,c,d);
    return 1;
}
int main(){
    ios::sync_with_stdio(false);begin0();prepare();input();
    ok(data0.size()==43134 && cin.eof());
    for(int D=1;D<=4;D++){
        for(int A=0;A<=37*D;A++)for(int B=max(1,A);B<=37*D;B++)
        for(int C=B;C<=37*D;C++)if(gcd(gcd(A,B),gcd(C,D))==1)run(D,A,B,C);
        cerr<<"done "<<D;for(int j=0;j<4;j++)cerr<<" "<<steps[j];
        cerr<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    for(auto [v,n]:counts)cerr<<v[0]<<" "<<v[1]<<" "<<v[2]<<" "<<n<<endl;
    ok(steps[0]==6135337 && steps[1]==6134033 && steps[2]==11448 && steps[3]==9551);
    cerr<<"out "<<okcount<<endl;
}
