#include "ortho.hpp"
#include <map>
#include <unordered_map>
#include <set>
#include <sstream>
#include <fstream>
#include <tuple>
// Oriented D and y for a fixed least rotation of the pure margin x.
struct Item{U d,key,xc,yc;int h;bool div;};

static const int kinds[]={0,0,1,1,2,3},centers[]={1,-5,-5,7,1,1};
static const int sums[]={2,-4,8,-10};
static int q,h,tag;
static unordered_map<int,vector<Item>> var;

struct Info{U left,right;bool div;};
static unordered_map<U,Info> targets;
static U countD=0,countRows=0,countX=0;
static const int centerD[]={2,-1,2,-1,-1,-1};
static Vec rot(Vec a,int k){
    rotate(a.begin(),a.begin()+k%12,a.begin()+12);return a;
}
static int ref(const Vec& a,bool twice){
    int w=0;
    for(int i=0;i<12;i++)w=3*w+((twice?2:1)*a[i]+12)%3;
    return w;
}
static U num(const Vec& a){
    U v=0;for(int x:a)v=v*10+(x+9)/2;
    return v;
}
static Vec vec(U v){
    Vec a;
    for(int i=12;i>=0;i--){a[i]=2*int(v%10)-9;v/=10;}
    return a;
}
static bool physical(const Vec& x,const Vec& d){
   for(int i=0;i<13;i++){
       int v=x[i]-2*d[i];if(v%3!=0)return false;
       if(abs(v)>9||abs(v+6*d[i])>9)return false;
   }
   return true;
}
static int shift(const Six& s,U k){
    for(int i=0;i<6;i++){
        U z=0;
        for(int j=0;j<6;j++)z=z*512+167+s[(i+j)%6];
        if(z==k)return i;
    }
    need(false);return -1;
}
static int ok(const Vec& x){
    int c=0;
    for(int i=0;i<=12;i++)c+=(i==12?1:3)*((x[i]-1)%4==0?1:-1);
    if(q==0){
       if(h==1)return c==1||c==13||c==-11;
       return c==5||c==-7;
    }
    if(q==1)return c==-7||(c==5&&h==-5);
    if(q==2)return c==1||c==13;
    return c==1||c==-11;
}
static U charge(U b,int k){
    if(!b)return 0;
    int t=1;for(int i=0;i<17*k;i++)t=t*19%37;
    U w=0;
    for(int i=0;i<37;i++)if(b>>i&1)w|=U(1)<<((i*t)%37);
    return w;
}
static void initd(const string& path){
    ifstream in(path);need(bool(in));
    string s;U left,right;int flag;
    while(in>>s&&s!="done"){
        U k=stoull(s);
        need(bool(in>>left>>right>>flag)&&left<=1&&(flag==0||flag==1));
        need(targets.emplace(k,Info{left,right,bool(flag)}).second);
    }
    need(s=="done");
    Source g;
    auto take=[&](const Vec& d){
        Six c;
        for(int t=0;t<6;t++)c[t]=dot(d,d,gen[t]);
        U k=key(c);
        auto it=targets.find(k);
        if(it==targets.end())return;
        ++countD;
        int base=shift(c,k);
        auto f=it->second;
        for(int i=0;i<12;i++){
            Vec z=rot(d,i);
            if(i&&z==d)break;
            int t=(12+base-i)%6;
            var[ref(z,true)].push_back({pack(z),k,f.left,charge(f.right,t),t,f.div});
        }
    };
    g.run(centerD[tag],sums[q],167,12925000,take);
}
static void fixed(const Vec& a,const Vec& b){
    if(a[12]!=h||!ok(a))return;
    int j=0;
    for(int i=1;i<12;i++)if(rot(a,i)<rot(a,j))j=i;
    Vec x=rot(a,j);
    auto it=var.find(ref(x,false));
    if(it==var.end())return;
    for(const auto& u:it->second){
        if(!u.div&&!((u.xc|u.yc)&1))continue;
        if(!physical(x,unpack(u.d)))continue;
        for(int i:{j,j+6}){
            Vec y=rot(b,i);
            cout<<"m "<<num(x)<<" "<<u.d<<" "<<u.key<<" "<<num(y)<<" "<<u.h
                <<" "<<u.div<<" "<<u.xc<<" "<<u.yc<<"\n";
            countRows++;
        }
    }
}
static void other(U id,U n,U mask){
    Vec x=vec(id);
    if(x[12]!=h||!ok(x))return;
    auto it=var.find(ref(x,false));
    if(it==var.end())return;
    for(const auto& u:it->second){
        if(!(mask&(u.xc|u.yc)))continue;
        if(!physical(x,unpack(u.d)))continue;
        need(bool(n%3)!=u.div);
        cout<<"b "<<id<<" "<<u.d<<" "<<u.key<<" "<<u.h<<" "<<u.div
            <<" "<<u.xc<<" "<<u.yc<<" "<<mask<<"\n";
        countX++;
    }
}
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    need(argc==17);prepare();tag=atoi(argv[1]);need(tag>=0&&tag<6);
    q=kinds[tag];h=centers[tag];
    initd(argv[2]);
    ifstream x(argv[3]);
    U id,n,mask;int t=0;
    while(x>>id>>n>>mask){other(id,n,mask);t++;}
    need(t==31335&&x.eof());
    int count=0;
    for(int k=4;k<17;k++){
        ifstream in(argv[k]);need(bool(in));
        Vec a,b;
        while(in>>a[12]){
            for(int i=0;i<12;i++)need(bool(in>>a[i]));
            char c;need(bool(in>>c>>b[12])&&c=='|');
            for(int i=0;i<12;i++)need(bool(in>>b[i]));
            need(mass(a)==1&&mass(b)==1);
            fixed(a,b);fixed(b,a);++count;
        }
        need(in.eof());
    }
    need(count==1777795);
    cout<<"done "<<tag<<" "<<countD<<" "<<countRows<<" "<<countX<<"\n";
}
