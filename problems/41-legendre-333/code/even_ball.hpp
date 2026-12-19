// Independent enumeration in the real rank-36 coordinate space.
// The quadratic form is twice the Eisenstein norm.
#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
namespace independent {
using std::array;
using std::vector;
using std::string;
using Z=std::int64_t;
using V=array<int,36>;
using P=array<int,2>;
using C=array<int,6>;
using W=array<unsigned char,18>;
using Triple=array<P,3>;
constexpr int R=32768;
inline void expect(bool v,int line){
    if(!v){std::cerr<<"reflection check failed at "<<line<<"\n";std::exit(2);}
}
#define ensure(x) expect((x),__LINE__)
inline int rem(int t){return (t%3+3)%3;}
inline int norm(int x,int y){
    return (x*x+y*y+(x-y)*(x-y))/2;
}
inline int norm(P a){return norm(a[0],a[1]);}
inline P times(P a,int k){
    switch(rem(k)){
        case 1:return {-a[1],a[0]-a[1]};
        case 2:return {a[1]-a[0],-a[0]};
        default:return a;
    }
}
inline P plus(P a,P b){return {a[0]+b[0],a[1]+b[1]};}
inline P minus(P a){return {-a[0],-a[1]};}
inline P change(P a,int q,int j){
    if(q%3==2)a={a[0]-a[1],-a[1]};
    return times(a,j);
}
inline int code(P a){
    ensure(std::max({abs(a[0]),abs(a[1]),abs(a[0]-a[1])})<=3);
    return 24+7*a[0]+a[1];
}
inline int key(Triple a){
    return (49*code(a[2])+code(a[1]))*49+code(a[0]);
}
inline P decode(int k){return {k/7-3,k%7-3};}
inline V unpack(W w){
    V v;
    for(int j=0;j<18;j++){
        v[j]=w[j]/7-3;v[j+18]=w[j]%7-3;
    }
    return v;
}
inline W encode(string s){
    ensure(s.size()==18);
    W w;
    for(int j=0;j<18;j++){w[j]=s[j]-'A';ensure(w[j]<49);}
    return w;
}
inline int energy(const V& v){
    int e=0;
    for(int i=0;i<18;i++){
        int a=v[i],b=v[i+18];ensure(abs(a)<3000&&abs(b)<3000);
        e+=norm(a,b);
    }
    return e;
}
inline Triple project(int mask){
    Triple a{};
    for(int t=0;t<3;t++)for(int h=0;h<3;h++)
        if(mask>>(t+3*h)&1)a[t]=plus(a[t],times({1,0},h));
    return a;
}
inline vector<Triple> profiles(){
    vector<Triple> p;
    for(int i=0;i<512;i++)if(__builtin_popcount(i)==3)p.push_back(project(i));
    std::sort(p.begin(),p.end());p.erase(std::unique(p.begin(),p.end()),p.end());
    ensure(p.size()==82);return p;
}
struct Margins {
    int ok[49*49*49]{};
    void init(){
        auto p=profiles();
        for(auto a:p)for(auto b:p)for(auto c:p){
            Triple x;
            for(int j=0;j<3;j++)x[j]=plus(plus(a[j],b[j]),c[j]);
            int i=key(x);ok[i]|=1;ok[49*49*49-1-i]|=2;
        }
    }
    int mask(const V& v)const{
        int m=3;
        for(int i=0;i<6;i++){
            int h=0;
            for(int j=i+12;j>=i;j-=6){
                int x=v[j],y=v[j+18];
                if(abs(x)>3||abs(y)>3||abs(x-y)>3)return 0;
                h=49*h+24+7*x+y;
            }
            int a=ok[h];
            if((i&1)&&a&&a!=3)a=3-a;
            m&=a;if(!m)return 0;
        }
        return m;
    }
};
struct Basis{
    V row[36],proj[36],gs[36]{},len;
    void read(){
        for(int j=0;j<36;j++){
            for(int& x:row[j])ensure(bool(std::cin>>x)&&abs(x)<25);
            ensure(bool(std::cin>>len[j])&&len[j]>=R&&len[j]<160*R);
            for(int i=0;i<j;i++)ensure(bool(std::cin>>gs[i][j])&&abs(gs[i][j])<=2*R);
            for(int& x:proj[j])ensure(bool(std::cin>>x)&&abs(x)<=2*R);
        }
    }
    Z coordinate(const V& v,int j)const{
        Z z=0;
        for(int i=0;i<36;i++)z+=Z(v[i])*proj[j][i];
        return z;
    }
    // Subtract lattice vectors only. No correctness depends on the quality
    // of this reduction of a shift.
    void shorten(V& v)const{
        for(int j=35;j>=0;j--){
            Z b=coordinate(v,j);
            int k=int((b+(b<0?-R/2:R/2))/R);
            ensure(abs(k)<100000);
            for(int i=0;i<36;i++)v[i]-=k*row[j][i];
        }
        for(int x:v)ensure(abs(x)<=100);
    }
};
template<class Receiver>struct Ball{
    const Basis& b;
    Receiver& use;
    V off{},coeff{};
    array<Z,36> shift{};
    Z visits=0,leaves=0;
    Ball(const Basis& a,Receiver& r):b(a),use(r){}
    void visit(int j,Z room,int error){
        if(j<0){
            ++leaves;
            V v=off;
            for(int i=0;i<36;i++)if(coeff[i])
                for(int k=0;k<36;k++)v[k]+=coeff[i]*b.row[i][k];
            use(v);return;
        }
        ++visits;
        Z center=-shift[j];
        for(int i=j+1;i<36;i++)center-=Z(b.gs[j][i])*coeff[i];
        Z sq=room*R*R/b.len[j];
        Z rad=Z(sqrt(double(sq)));
        while((rad+1)*(rad+1)<=sq)++rad;
        while(rad*rad>sq)--rad;
        Z low=center-rad-error,high=center+rad+error;
        int l=int(low>0?(low+R-1)/R:low/R),h=int(high<0?(high-R+1)/R:high/R);
        for(int t=l;t<=h;t++){
            ensure(abs(t)<3000);
            coeff[j]=t;
            Z d=std::max(Z(0),abs(center-Z(t)*R)-error);
            visit(j-1,room-d*d*b.len[j]/(Z(R)*R),error+abs(t));
        }
    }
    void run(V a,int cap){
        ensure(cap>=0&&cap<=81);
        int err=0;
        for(int x:a)err+=abs(x);
        off=a;
        for(int j=0;j<36;j++)shift[j]=b.coordinate(a,j);
        visit(35,2*Z(R)*cap,err);
    }
};
struct System{
    V checks[6];
    void read(){
        for(auto& r:checks)for(int& n:r)ensure(bool(std::cin>>n)&&n>=0&&n<167);
    }
    C value(const V& v)const{
        C c;
        for(int j=0;j<6;j++){
            int k=0;for(int i=0;i<36;i++)k+=checks[j][i]*v[i];
            c[j]=(k%167+167)%167;
        }
        return c;
    }
};
inline V expand(C c){
    V t;
    for(int j=0;j<36;j++)t[j]=3*c[(j%18)/6*2+j/18];
    return t;
}
struct Action {
    int at[18];
    unsigned char table[18][49];
    bool prepare(int k,int d,C c,int out){
        int u=(1<<k)%9;
        for(int i=0;i<18;i++){
            int r=u*(i/6)+d;
            P p=change({c[2*(i/6)],c[2*(i/6)+1]},u,r/3);
            if(p[0]!=c[2*(r%3)]||p[1]!=c[2*(r%3)+1])return false;
            int j=6*(r%3)+(i%6+k)%6;
            at[j]=i;
            int w=(i%6+k)/6;
            for(int a=0;a<49;a++){
                auto v=decode(a);
                if(abs(v[0]-v[1])>3){table[j][a]=255;continue;}
                table[j][a]=code(change(v,u,r/3+out*w));
            }
        }
        return true;
    }
    W apply(const W& x)const{
        W y;for(int j=0;j<18;j++)y[j]=table[j][x[at[j]]];
        return y;
    }
};
}
