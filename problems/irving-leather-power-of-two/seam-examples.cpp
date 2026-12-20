// Independent checks from complete strict rankings and from order ideals.
// Uses no tables or search subroutines of the upper-bound programs.
#ifdef NDEBUG
#error Run with assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <set>
#include <vector>
using namespace std;
using A=array<int,16>;
using Choice=uint64_t;
using Bits=__uint128_t;
using Cycle=vector<int>;

int card(int s){return __builtin_popcount(s);}
int bit(int s){return __builtin_ctz(s);}
A id(){
    A z{};
    for(int i=0;i<16;i++)z[i]=i;
    return z;
}
void apply_cycle(A&p,const Cycle&c){
    int w=p[c[0]];
    for(int j=1;j<int(c.size());j++)p[c[j-1]]=p[c[j]];
    p[c.back()]=w;
}
int mask(const Cycle&c){
    int m=0;
    for(int x:c)m|=1<<x;
    return m;
}
void layer(vector<Cycle>&v,int d){
    for(int i=0;i<16;i++)if(i<(i^d))v.push_back({i,i^d});
}
Choice code(const A&p){
    Choice m=0;
    for(int i:p)m=(m<<4)|unsigned(i);
    return m;
}

struct Profile {
    A m[16]{},w[16]{};
    int keep[16][16][16]{};
    set<Choice> stable;
    long long visited=0;
    void rankings(vector<int>*men,vector<int>*women){
        for(int i=0;i<16;i++)for(int a=0;a<2;a++){
            vector<int> v=(a?women:men)[i];
            if(a)reverse(v.begin(),v.end());
            for(int j=0;j<16;j++)if(find(v.begin(),v.end(),j)==v.end())v.push_back(j);
            assert(v.size()==16);
            for(int j=0;j<16;j++)(a?w:m)[i][v[j]]=j;
        }
    }
    bool check(const A&p)const{
        int flags=0;
        for(int i=0;i<16;i++){
            flags|=1<<p[i];
            for(int j=0;j<16;j++)
                if(m[i][p[j]]<m[i][p[i]]&&w[p[j]][i]<w[p[j]][j])return false;
        }
        return flags==65535;
    }
    void enumerate(int left,A choices,A&p){
        visited++;
        if(!left){
            assert(check(p));
            assert(stable.insert(code(p)).second);
            return;
        }
        int x=-1,b=17;
        for(int u=left;u;u&=u-1){
            int i=bit(u),c=card(choices[i]);
            if(c<b)b=c,x=i;
        }
        if(!b)return;
        left^=1<<x;
        for(int y=choices[x];y;y&=y-1){
            int a=bit(y);
            p[x]=a;
            A next=choices;
            for(int u=left;u;u&=u-1)next[bit(u)]&=keep[x][a][bit(u)];
            enumerate(left,next,p);
        }
    }
    void solve(){
        // A partial assignment x->a rules out y->b exactly when the
        // women coincide or one of the two cross pairs would block.
        for(int x=0;x<16;x++)for(int a=0;a<16;a++)
            for(int y=0;y<16;y++)for(int b=0;b<16;b++)
                if(a!=b&&!(m[y][a]<m[y][b]&&w[a][y]<w[a][x])
                       &&!(m[x][b]<m[x][a]&&w[b][x]<w[b][y]))
                    keep[x][a][y]|=1<<b;
        A choices,p{};
        choices.fill(65535);
        enumerate(65535,choices,p);
    }
};

void ideals(const vector<Cycle>&h,const Profile&profile,int j,int banned,
            A p,set<Choice>&found){
    if(j==int(h.size())){
        assert(profile.check(p));
        assert(found.insert(code(p)).second);
        return;
    }
    int m=mask(h[j]);
    ideals(h,profile,j+1,banned|m,p,found);
    if(!(m&banned)){
        apply_cycle(p,h[j]);
        ideals(h,profile,j+1,banned,p,found);
    }
}
using Counts=array<long long,256>;
Counts omissions(const vector<int>&support){
    Counts n{};
    n[0]=1;
    for(int m:support){
        Counts q{};
        for(int i=0;i<256;i++)if(n[i]){
            q[i|m]+=n[i];
            if(!(i&m))q[i]+=n[i];
        }
        n=q;
    }
    return n;
}
Counts half(const vector<Cycle>&early,const vector<Cycle>&late,int shift,int act){
    vector<int> h,g;
    for(auto&c:early)if((mask(c)>>shift)&255)h.push_back((mask(c)>>shift)&255);
    for(auto&c:late)if((mask(c)>>shift)&255)g.push_back((mask(c)>>shift)&255);
    reverse(g.begin(),g.end());
    auto x=omissions(h),y=omissions(g);
    Counts ans{};
    for(int a=0;a<256;a++)if(x[a])
        for(int b=0;b<256;b++)if(y[b]&&!(a&b)){
            int free=act&~(a|b);
            for(int s=free;;s=(s-1)&free){
                ans[s|(a&act)]+=x[a]*y[b];
                if(!s)break;
            }
        }
    return ans;
}

pair<int,int> partitions(const vector<int>&v){
    assert(v.size()<=120);
    Bits below[16]{};
    vector<Bits> down;
    for(int s:v){
        Bits b=0;
        for(int x=s;x;x&=x-1)b|=below[bit(x)];
        for(int x=s;x;x&=x-1)below[bit(x)]=b|(Bits(1)<<down.size());
        down.push_back(b);
    }
    int any=0,full=0;
    for(int a=1;a<65536;a+=2)if(card(a)==8){
        int used=0;Bits mixed=0;
        bool pass=true;
        for(int j=0;j<int(v.size());j++)if((v[j]&a)&&(v[j]&~a)){
            if(down[j]&mixed){pass=false;break;}
            used|=v[j];mixed|=Bits(1)<<j;
        }
        if(pass){any++;full+=used==65535;}
    }
    return {any,full};
}

void verify(int test){
    A start=id();
    vector<Cycle> early,mixed,late;
    int perm[8]={0,4,2,6,1,5,3,7};
    if(test<=8){
        for(int&x:start)x^=3;
        for(int d:{1,3,1})layer(early,d);
        for(int i=0;i<test;i++)mixed.push_back({i,8+perm[i]});
        for(int d:{4,1,3,1})layer(late,d);
    }else if(test==9){
        layer(early,1);
        mixed.push_back({0,4,8});
        for(int d:{2,1})layer(late,d);
    }else{
        for(int&x:start)x^=7;
        for(int d:{1,3,1,7,1,3,1})layer(early,d);
        layer(mixed,8);
        for(int d:{1,3,1,7,1,3,1})layer(late,d);
    }
    int active=0;
    for(auto&c:mixed){
        int s=mask(c);
        assert((s&255)&&(s>>8)&&!(active&s));active|=s;
    }
    auto l=half(early,late,0,active&255),r=half(early,late,8,active>>8);
    long long z=0,nl=0,nr=0;
    for(int a=0;a<256;a++)nl+=l[a]*l[a],nr+=r[a]*r[a];
    for(int a=0;a<(1<<mixed.size());a++){
        int s=0;
        for(int i=a;i;i&=i-1)s|=mask(mixed[bit(i)]);
        z+=l[s&255]*r[s>>8];
    }
    assert(2*z<=nl+nr);
    if(active!=65535)assert(nl<=190110&&nr<=190110);
    vector<Cycle> word=early;
    word.insert(word.end(),mixed.begin(),mixed.end());
    word.insert(word.end(),late.begin(),late.end());
    A p=start;
    vector<int> men[16],women[16],ms,ws;
    for(int i=0;i<16;i++)men[i].push_back(p[i]),women[p[i]].push_back(i);
    int cost=0;
    for(auto&c:word){
        int w=0;
        for(int i:c)w|=1<<p[i];
        ms.push_back(mask(c));ws.push_back(w);
        apply_cycle(p,c);
        for(int i:c){
            cost++;
            assert(find(men[i].begin(),men[i].end(),p[i])==men[i].end());
            men[i].push_back(p[i]);women[p[i]].push_back(i);
        }
    }
    auto [ma,mf]=partitions(ms);auto [wa,wf]=partitions(ws);
    Profile profile;
    profile.rankings(men,women);
    profile.solve();
    set<Choice> found;
    ideals(word,profile,0,0,start,found);
    assert(found==profile.stable&&static_cast<long long>(found.size())==z);
    if(test==10)assert(z==195472);
    printf("%2d %d %d %3d %7lld %7lld %7lld %3d %3d %3d %3d %lld\n",test,
        card(active&255),card(active>>8),cost,nl,nr,z,ma,mf,wa,wf,profile.visited);
    fflush(stdout);
}
int main(){
    puts("id L R cost N-left N-right stable male full female full nodes");
    for(int i=0;i<=10;i++)verify(i);
    return 0;
}
