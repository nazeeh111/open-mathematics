// Four characters on the mixed target above a reflected H3 projection.
// Output: possible residues of the second 37-character, by whether
// N_{E/L}(V) is fixed as an ideal (a) or could break H3 symmetry (b).
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <set>
#include <map>
#include <vector>
#include <string>
#include <sstream>
#include <unordered_map>
#include <numeric>
using namespace std;
using U=uint64_t;
using Z=__uint128_t;
static void check(bool x){if(!x){cerr<<"symbol error\n";exit(2);}}
static int reduce(int a,int m){return (a%m+m)%m;}
static U powr(U u,U n,U p){
    U v=1;
    for(;n;n>>=1,u=Z(u)*u%p)if(n&1)v=Z(u)*v%p;
    return v;
}
struct Ext{U a=0,b=0;};
struct Symbol{
    U p=0,z=0,d=0;Ext s{};int c=0,r=0,b=0,f=0;
    Ext periods[6]{};
    Ext sum(Ext v,Ext w){return {(v.a+w.a)%p,(v.b+w.b)%p};}
    Ext dbl(Ext u){return {U((Z(u.a)*u.a+Z(d)*u.b*u.b+p-2)%p),U(Z(2)*u.a*u.b%p)};}
    int ray(){
       U g=0;
       for(int i=0,h=1;i<36;i++,h=h*2%37){
         U x=powr(z,h,p);
         g=(g+(i%2?p-x:x))%p;
       }
       check(powr(g,2,p)==37%p);
       auto ratio=[&](int a)->U{
           return Z((g+a)%p)*powr(p+a-g,p-2,p)%p;
       };
       U u=Z(ratio(5))*powr(ratio(6),21,p)%p;
       U w=powr(u,(p-1)/37,p);
       for(int i=0;i<37;i++)if(powr(z,i,p)==w)return i;
       check(false);return -1;
    }
    void init(){
       r=z?ray():0;
       Ext t=s;
       for(int i=0;i<18;i++){
          periods[i%6]=sum(periods[i%6],t);
          t=dbl(t);
       }
       check(t.a==s.a&&t.b==s.b);
       int q=d?int(Z(p)*p%19):p%19;
       int e=1;
       for(int k=q;k!=1;k=k*q%19)e++;
       int u=int(powr(e,17,19));
       b=b*u%19;f=f*u%19;
    }
};
static unordered_map<U,Symbol> db;
static U bit(int i){return U(1)<<reduce(i,37);}
static void readsymbols(char** argv){
    ifstream f(argv[1]),g(argv[2]);check(bool(f)&&bool(g));
    check(bool(f)&&bool(g));
    U p,t;
    while(f>>p){
       check(!db.count(p));Symbol& s=db[p];s.p=p;
       f>>s.z>>s.s.a>>t>>s.c>>s.b>>s.f;
       check(bool(f));s.init();
    }
    while(g>>p){
       check(!db.count(p));Symbol& s=db[p];s.p=p;
       g>>s.d>>s.s.a>>s.s.b>>t>>t>>s.b>>s.f;
       check(bool(g));s.init();
    }
}
using State=array<int,5>;
using List=vector<State>;
static vector<List> tables;
static U possible[3];
static List choices(const Symbol& z,int j,int e,bool allow){
    // The two coordinates are u and v. At a nonsplit prime the
    // norm of the lower element doubles the valuation in u.
    vector<pair<int,int>> ab;
    for(int a=0;a<=e;a++){
        if(!z.z)ab.push_back({0,2*a-e});
        else if(z.p%3==2)ab.push_back({2*a-e,0});
        else for(int b=0;b<=e;b++)ab.push_back({a+b-e,a-b});
    }
    int c=int(z.c*powr(2,31*j,37)%37);
    int r=int(z.r*powr(2,17*j,37)%37);
    int b=int(z.b*powr(15,j,19)%19);
    int f=int(z.f*powr(17,j,19)%19);
    int m=int(powr(15,24,19)),n=int(powr(17,24,19));
    List out;
    for(auto [u,v]:ab)for(auto [x,a]:ab)for(auto [y,d]:ab){
        int mode=(x!=u||y!=u)?2:int(a!=v||d!=v);
        if(!allow&&mode==2)continue;
        int l=x-u,k=y-u,h=a-v,t=d-v;
        out.push_back({reduce(c*(10*l+26*k),37),reduce(r*(26*l+10*k),37),
                    reduce(b*(m*h+m*m*t),19),reduce(f*(n*h+n*n*t),19),mode});
    }
    sort(out.begin(),out.end());
    out.erase(unique(out.begin(),out.end()),out.end());
    return out;
}
static void visit(size_t i,int c,int r,int b,int f,int mode){
    if(i==tables.size()){
        if(c%37==0&&b%19==0&&f%19==0)possible[mode]|=bit(r);
        return;
    }
    for(auto t:tables[i])
        visit(i+1,c+t[0],r+t[1],b+t[2],f+t[3],max(mode,t[4]));
}
static bool positions(const Symbol& z,int total,const array<int,7>& a,bool allow){
    U p=z.p;
    if(z.d){check(total%2==0);total/=2;}
    vector<int> labels;
    for(int j=0;j<(z.d?3:6);j++){
        Ext x{U((200*p+a[6])%p),0};
        for(int k=0;k<6;k++){
            Ext b=z.periods[(k+j)%6];
            U y=200*p+a[k];
            x.a=(x.a+Z(y)*b.a)%p;
            x.b=(x.b+Z(y)*b.b)%p;
        }
        if(!x.a&&!x.b)labels.push_back(j);
    }
    int count=int(labels.size());
    check(1<=count&&count<=total);
    if(count>1&&count!=total)return false;
    for(int j:labels)tables.push_back(choices(z,j,total/count,allow));
    return true;
}
static void process(const string& line,int mass){
    stringstream in(line);
    U sig,n,p;int u,v;
    check(bool(in>>sig>>u>>v>>n));
    array<int,7> a{};
    a[6]=167-mass*mass;
    U t=sig;
    for(int j=5;j>=0;j--){
        a[j]=167-int(t&511);t>>=9;
        a[6]-=6*a[j];
    }
    check(!t&&a[6]>=0&&a[6]<=163);
    map<U,int> primes;
    U rem=n;
    bool split=false,inert=false;
    while(in>>p){
        check(p>1&&rem%p==0);rem/=p;
        if(p%111==1)split=true;
        if(p%111==38)inert=true;
        if(p%37==1||p%111==73||Z(p)*p%37==36)primes[p]++;
    }
    check(in.eof()&&rem==1);
    // The preliminary u test applies only for uniform splitting
    // over the primes p=1 mod 37. Never apply it in a mixed case.
    bool allow=u>0||(split&&inert);
    tables.clear();
    fill(possible,possible+3,0);
    bool exact=true;
    for(auto [q,e]:primes){
        if(!allow&&q%111==38)continue;
        check(db.count(q));
        if(!positions(db.at(q),e,a,allow))exact=false;
    }
    check(!tables.empty()||!exact);
    if(exact)visit(0,0,0,0,0,0);
    else{possible[1]=1;possible[2]=(U(1)<<37)-1;}
    check(possible[1]<=1);
    if(possible[1]||possible[2])
        cout<<sig<<" "<<possible[1]<<" "<<possible[2]<<" "<<(n%3==0)<<"\n";
}
int main(int argc,char** argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);check(argc==4);
    readsymbols(argv);
    int m=atoi(argv[3]);
    string line;
    int n=0;
    while(getline(cin,line)&&line.rfind("done ",0)!=0){process(line,m);n++;}
    check(!line.empty()&&line.rfind("done ",0)==0);
    cout<<"done "<<n<<"\n";
}
