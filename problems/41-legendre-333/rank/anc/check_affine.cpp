// Affine dimension three, independent enumeration in Eisenstein coordinates.
// Input: the primitive totals with their original zero-based indices.
// Canonicalize by sorting rational coordinates, with ordinary base-seven
// order to break ties. Output only frames left by the projective tests.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I=int64_t;
using Four=array<int,4>;
using Label=array<int,6>;
using Triple=array<int,3>;
static void need(bool b){if(!b)abort();}
static int dot(Triple a,Triple b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
static Triple cross(Triple a,Triple b){
    return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};
}
static int lift(int h){return (h%167+167)%167;}
static Triple sub(Triple a,Triple b){
    return {a[0]-b[0],a[1]-b[1],a[2]-b[2]};
}
static Triple add(Triple a,Triple b){
    return {a[0]+b[0],a[1]+b[1],a[2]+b[2]};
}
struct E {
    int x=0,y=0;
    E operator+(E v)const{return {x+v.x,y+v.y};}
    E operator-(E v)const{return {x-v.x,y-v.y};}
    E operator*(E v)const{return {x*v.x-y*v.y,x*v.y+y*(v.x-v.y)};}
    E star()const{return {x-y,-y};}
    int weight()const{return x*x-x*y+y*y;}
};
static constexpr E H[7]={{},{1,0},{0,1},{-1,-1},{-1,0},{0,-1},{1,1}};
using Axis=array<E,3>;
static E polar(Axis x,Axis y){
    return x[1]*y[0].star()+x[2]*y[1].star()+H[3]*x[0]*y[2].star();
}
static Axis decode(int s){return {H[s/49],H[s/7%7],H[s%7]};}
struct Terms{
    Triple sym,skew;
};
static Terms tab[343][343];
static void prepare(){
    for(int i=0;i<343;i++)for(int j=0;j<343;j++){
        Axis a=decode(i),b=decode(j);
        E h{},p=polar(a,b),q=polar(b,a);
        for(int k=0;k<3;k++)h=h+a[k]*b[k].star();
        tab[i][j]={{2*h.x-h.y,(p+q).x,(p+q).y},{h.y,(p-q).x,(p-q).y}};
    }
}
static int inner(Four v,Four w){
    return v[0]*w[0]+v[1]*w[1]+v[2]*w[2]+v[3]*w[3];
}
static bool independent(const Four* rows,int n){
    // Echelon basis over F_167. All trit minors have size at most 16.
    Four T[4]{};
    int r=0;
    for(int j=0;j<n;j++){
        Four v=rows[j];
        for(int i=0;i<4;i++)if(v[i]){
            if(!T[i][i]){
                T[i]=v;
                if(++r==4)return true;
                break;
            }
            int f=T[i][i],b=v[i];
            for(int k=i;k<4;k++)v[k]=(v[k]*f-T[i][k]*b)%167;
        }
    }
    return false;
}
static bool spans(const Four& a,const Four& b){
    Four rows[12]{};
    for(int k=0;k<4;k++)for(int t=0;t<2;t++){
        Axis v=decode(t?b[k]:a[k]);
        for(int i=0;i<3;i++){
            rows[6*t+2*i][k]=v[i].x;
            rows[6*t+2*i+1][k]=v[i].y;
        }
    }
    return independent(rows,12);
}
struct Dimension {
    Triple v{},w{};
    int r=0;
    void put(Triple t){
        if(r==0){
            if(t!=Triple{}){r=1;v=t;}
        }else if(r==1){
            Triple n=cross(v,t);
            if(n[0]%167||n[1]%167||n[2]%167){r=2;w=n;}
        }else if(dot(w,t)%167)r=3;
    }
};
static int determinant(Triple a,Triple b,Triple c){return dot(a,cross(b,c))%167;}
static bool cubic(Triple s[3][3],Triple c){
    // Interpolate determinant on the quotient by the radical. The
    // three rows of s are the polarized matrices in the ambient
    // coordinate basis, here restricted to differences.
    int k=0;
    while(!c[k])k++;
    int u=(k+1)%3,v=(k+2)%3;
    Triple a{};
    for(int h=0;h<3;h++)for(int i=0;i<3;i++)for(int j=0;j<3;j++)
        a[h]=lift(a[h]+c[i]*c[j]*s[i][j][h]);
    if(a==Triple{})return false;
    for(int t:{0,1,-1,2}){
        Triple b{},d{};
        for(int h=0;h<3;h++){
            for(int i=0;i<3;i++)b[h]=lift(b[h]+c[i]*(s[i][u][h]+t*s[i][v][h]));
            d[h]=lift(s[u][u][h]+2*t*s[u][v][h]+t*t*s[v][v][h]);
        }
        if(determinant(a,b,d))return true;
    }
    return false;
}
using ThreeRows=array<Triple,3>;
struct Packet{
    Four a;
    ThreeRows skew;
    array<Triple,6> sym;
    explicit Packet(Four b):a(b){
        int w=b[3];
        for(int j=0;j<3;j++){
            int u=b[j],v=b[(j+1)%3];
            Triple z=sub(tab[w][w].sym,tab[u][w].sym);
            sym[j]=add(z,sub(tab[u][u].sym,tab[u][w].sym));
            sym[j+3]=add(z,sub(tab[u][v].sym,tab[w][v].sym));
            skew[j]=sub(sub(tab[u][v].skew,tab[u][w].skew),tab[w][v].skew);
        }
    }
};
static I visits=0,eligible=0,actual=0;
static void test(int id,const Packet& x,const Packet& y){
    visits++;
    Dimension R,G;
    Triple skew[3];
    for(int i=0;i<3;i++){
        skew[i]=add(x.skew[i],y.skew[i]);
        G.put(skew[i]);
    }
    Triple a[3][3];
    for(int i=0;i<3;i++){
        int j=(i+1)%3;
        a[i][i]=add(x.sym[i],y.sym[i]);
        R.put(a[i][i]);
        a[i][j]=a[j][i]=add(x.sym[i+3],y.sym[i+3]);
        R.put(a[i][j]);
        if(R.r>=2&&G.r>=2)return;
    }
    eligible++;
    if(R.r==3&&G.r==1){
        Triple c{};
        for(int i=0;i<3&&c==Triple{};i++)c={skew[1][i],skew[2][i],skew[0][i]};
        need(c!=Triple{});
        if(cubic(a,c))return;
    }
    if(!spans(x.a,y.a))return;
    actual++;
    cout<<id<<" "<<G.r<<" "<<R.r;
    for(int i=0;i<4;i++)cout<<" "<<343*x.a[i]+y.a[i];
    cout<<"\n";
}
static vector<Label> sums;
static vector<Four> choices[841];
struct Slot{Four x,y,label;};
static vector<Slot> assignment;
static array<Four,81> rows;
static void setup(){
    for(int j=0;j<81;j++)for(int i=0,t=j;i<4;i++,t/=3)rows[j][i]=t%3-1;
    for(int a=0;a<2401;a++){
        Slot s{};
        for(int i=0,t=a;i<4;i++,t/=7){
            s.label[i]=t%7;
            s.x[i]=H[t%7].x;
            s.y[i]=H[t%7].y;
        }
        assignment.push_back(s);
    }
    for(;;){
        Label r;
        int a,b;
        if(!(cin>>a))break;
        for(int j=0;j<6;j++){
            if(j)cin>>a;
            cin>>b;
            need(abs(a)<=14&&abs(b)<=14);
            r[j]=(a+14)*29+14+b;
        }
        sums.push_back(r);
    }
    need(sums.size()==43134);
}
static vector<Packet> side(const Label& v,int t,int eq){
    vector<Packet> P;
    for(auto p:choices[v[t]])for(auto q:choices[v[t+1]])for(auto r:choices[v[t+2]]){
        Four x{};
        bool ok=true;
        for(int k=0;k<4;k++){
            x[k]=49*p[k]+7*q[k]+r[k];
            if(k>0&&(eq>>(k-1)&1)&&x[k]<x[k-1])ok=false;
        }
        if(ok)P.emplace_back(x);
    }
    return P;
}
static void visit(Four z,int h,int residue,int pieces){
    Four good[81];
    int n=0;
    for(auto r:rows){
        int d=inner(r,z);
        if(d%h==0&&abs(d)<=14*h)good[n++]=r;
    }
    if(n<9||!independent(good,n))return;
    for(auto& v:choices)v.clear();
    for(auto& e:assignment){
        int x=inner(e.x,z),y=inner(e.y,z);
        if(x%h||y%h||abs(x)>14*h||abs(y)>14*h)continue;
        choices[(x/h+14)*29+14+y/h].push_back(e.label);
    }
    int flags=0;
    for(int k=1;k<4;k++)if(z[k-1]==z[k])flags|=1<<(k-1);
    for(int i=residue;i<int(sums.size());i+=pieces){
        const auto& v=sums[i];
        bool ok=true;
        for(int j:v)if(choices[j].empty()){ok=false;break;}
        if(!ok)continue;
        auto a=side(v,0,flags),b=side(v,3,0);
        for(auto& x:a){
            int tie=0;
            for(int k=1;k<4;k++)if((flags>>(k-1)&1)&&x.a[k]==x.a[k-1])tie|=1<<(k-1);
            if(!tie)for(auto& y:b)test(i,x,y);
            else for(auto& y:b){
                bool keep=true;
                for(int k=1;k<4;k++)if((tie>>(k-1)&1)&&y.a[k]<=y.a[k-1])keep=false;
                if(keep)test(i,x,y);
            }
        }
    }
}
int main(int argc,char** argv){
    ios::sync_with_stdio(false);
    need(argc==3);
    int residue=atoi(argv[1]),pieces=atoi(argv[2]);
    need(residue>=0&&pieces>0&&residue<pieces);
    setup();prepare();
    for(int h=1;h<=16;h++){
        // Precompute which ordered residue patterns admit four independent
        // rows.  The fourth residue is forced by the sum.
        vector<bool> may(h*h*h);
        for(int i=0;i<h*h*h;i++){
            int a=i/(h*h),b=i/h%h,c=i%h;
            Four z{a,b,c,-a-b-c},good[81];int n=0;
            for(auto r:rows)if(inner(r,z)%h==0)good[n++]=r;
            may[i]=independent(good,n);
        }
        // z_0 <= z_1 <= z_2 <= z_3 and sum z_i = 37 h.
        for(int a=-37*h;a<=37*h/4;a++){
            int aa=(a+37*h)%h;
            for(int b=a;3*b<=37*h-a;b++){
                int bb=(b+37*h)%h,S=37*h-a-b;
                int low=max(b,S-37*h);
                for(int c=low;2*c<=S;c++){
                    if(!may[(aa*h+bb)*h+(c+37*h)%h])continue;
                    if(gcd(h,gcd(a,gcd(b,c)))==1)visit({a,b,c,S-c},h,residue,pieces);
                }
            }
        }
    }
    cout<<"counts "<<visits<<" "<<eligible<<" "<<actual<<endl;
}
