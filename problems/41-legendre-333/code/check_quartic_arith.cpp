// Verify the full transition from integer norms to eligible assignments.
// Input files: the spectral list, integer norms, retained factorizations,
// and the proposed lists of nonzero exponents.
#include "audit_arith.hpp"
#include <fstream>
#include <set>
#include <string>
using namespace audit;
using namespace std;
static U count0[7];
static int cls[37];
static W parse(const string& s){
    W n=0;
    for(char c:s){require(c>='0'&&c<='9');n=n*10+c-'0';require(n<(W(1)<<73));}
    return n;
}
static W readw(istream& in){
    string s;require(bool(in>>s));return parse(s);
}
static map<W,pair<W,int>> small;
static pair<W,int> get(W p){
    if(p>10000000)return character(p);
    auto a=small.find(p);
    if(a!=small.end())return a->second;
    return small.emplace(p,character(p)).first->second;
}
struct Slot { int e,step,c; };
static void one(int idx,istream& words,istream& facts,istream& assignments,const string& raw){
    int t[10];string name;
    for(auto& u:t)require(bool(words>>u)&&abs(u)<=350);
    require(bool(words>>name)&&name.size()==27);
    count0[0]++;
    if(raw=="0"||raw.front()=='-')return;
    W n=parse(raw);
    require(n%3);
    ++count0[1];
    auto ps=factor(n);
    W last=0;
    int split=0;
    for(auto [p,a]:ps)if(p!=37){
        int d=order(p);
        if(d==1)split+=a,last=p;
        int f=d/gcd(d,4);
        require(a%f==0);
        if((a/f)%2){
            int u=int(p%111),v=u;
            for(int j=0;j<36;j++,v=v*u%111)if(v==110)return;
        }
    }
    count0[2]++;
    if(!split)return;
    count0[3]++;
    if(split==1&&get(last).second)return;
    count0[4]++;
    require(readw(facts)==W(idx)&&readw(facts)==n);
    int a=0;
    for(auto x:ps)a+=x.second;
    require(readw(facts)==W(a));
    for(auto [p,e]:ps)while(e--)require(readw(facts)==p);
    for(int u:t){int v;require(bool(facts>>v)&&v==u);}
    map<pair<W,int>,Slot> slots;
    for(auto [p,e]:ps)if(p%37==1){
        auto [root,ch]=get(p);
        W g=raised(p,e,root),q=1;
        for(int i=0;i<e;i++)q*=p;
        Large m(q);
        int deg=0;
        for(int i=0,h=1;i<9;i++,h=2*h%37){
            W v=power(m,g,h),w=1,y=0;
            for(int j=0;j<37;j++,w=m.mul(w,v)){
                int b=t[cls[j]];
                y=m.add(y,m.mul(w,(q*4+b)%q));
            }
            int r=0;
            while(r<e&&y%p==0)r++,y/=p;
            if(!r)continue;
            deg+=r;
            for(int k:{h,h*6%37}){
                int c=ch;
                for(int b=0;b<31;b++)c=c*k%37;
                slots[{p,k}]={r,p%3==2?2:1,c};
            }
        }
        require(deg==e);
    }
    array<U,37> ways{};
    ways[0]=1;
    bool empty=true;
    for(auto z:slots){
        auto [e,d,c]=z.second;
        if(e%d)empty=false;
        auto prev=ways;ways.fill(0);
        for(int j=0;j<37;j++)if(prev[j])
            for(int u=-e;u<=e;u+=d)ways[(j+c*u+37*100)%37]+=prev[j];
    }
    U nopts=ways[0]-empty;
    if(!nopts)return;
    count0[5]++;
    count0[6]+=nopts;
    require(readw(assignments)==W(idx)&&readw(assignments)==nopts);
    set<vector<int>> distinct;
    for(U r=0;r<nopts;r++){
        map<pair<W,int>,int> data;
        W w=readw(assignments);
        require(0<w&&w<=slots.size());
        for(int j=0;j<int(w);j++){
            W p=readw(assignments);
            int h,b;
            require(bool(assignments>>h>>b)&&b&&slots.count({p,h})&&data.emplace(make_pair(p,h),b).second);
        }
        vector<int> v;int charsum=0;
        for(auto [loc,entry]:slots){
            int b=data[loc];
            require(abs(b)<=entry.e&&(b+entry.e)%entry.step==0);
            v.push_back(b);charsum+=b*entry.c;
        }
        require(charsum%37==0&&distinct.insert(v).second);
    }
}
int main(int argc,char** argv){
    require(argc==5);
    ifstream words(argv[1]),ns(argv[2]),facts(argv[3]),assignments(argv[4]);
    require(words&&ns&&facts&&assignments);
    for(int i=0,j=1;i<36;i++,j=2*j%37)cls[j]=i%9+1;
    string z;
    int i=0;
    while(ns>>z)one(i++,words,facts,assignments,z);
    require(ns.eof()&&!(words>>z)&&words.eof()&&!(facts>>z)&&facts.eof()
            &&!(assignments>>z)&&assignments.eof());
    cout<<"audit";
    for(auto k:count0)cout<<" "<<k;
    cout<<"\n";
}
