// Checks of the cutoff identity and the equality cases. C++17, no inputs.
// The orbit generator below is shared with branch-histories.cpp.
// Current events are ordered cycles on men, with the first entry
// receiving the second man's partner. Relabeling acts simultaneously
// on the two starting sets. Stabilizers fix every event individually.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <numeric>
#include <vector>
#include <cstdint>
using namespace std;

using Perm=array<int,5>;
int n;
struct Move {
    vector<int> order;
    int men=0;
    void run(Perm& w)const{
        int first=w[order.front()];
        for(int j=1;j<int(order.size());++j)w[order[j-1]]=w[order[j]];
        w[order.back()]=first;
    }
};
vector<Move> events;
vector<Perm> group;
int image[120][120];
using Word=vector<Move>;
int pop(int a){return __builtin_popcount(unsigned(a));}
int bit(int j){return 1<<j;}
int fact(int p){return p?p*fact(p-1):1;}

void build(){
    group.clear();events.clear();
    Perm a{0,1,2,3,4};
    do{group.push_back(a);}while(next_permutation(a.begin(),a.begin()+n));
    for(int m=0;m<bit(n);++m)if(pop(m)>=2){
        vector<int> b;
        for(int i=0;i<n;i++)if(m&bit(i))b.push_back(i);
        do{events.push_back({b,m});}while(next_permutation(b.begin()+1,b.end()));
    }
    for(int i=0;i<int(group.size());i++)for(int j=0;j<int(events.size());j++){
        auto v=events[j].order;
        for(int&x:v)x=group[i][x];
        rotate(v.begin(),min_element(v.begin(),v.end()),v.end());
        int k=0;
        while(k<int(events.size())&&events[k].order!=v)++k;
        assert(k<int(events.size()));
        image[i][j]=k;
    }
}


using Mask=uint64_t;
Mask mark(int i){assert(i>=0&&i<64);return Mask(1)<<i;}
int mass(Mask m){return __builtin_popcountll(m);}
struct Pair {
    int x,y,i,j,u,v,s;
};
struct Test {
    static constexpr int L=64;
    int m,len[2*L]{};
    Mask reach[2*L][L]{},seen[2*L][L]{};
    vector<Pair> pairs;
    vector<vector<pair<int,int>>> steps;
    explicit Test(int width,const Word&w):m(width){
        assert(m>=1&&m<=L);
        int partner[L];
        iota(partner,partner+m,0);
        for(int i=0;i<2*m;i++)reach[i][0]=seen[i][0]=mark(i%m);
        for(const auto&e:w){
            int k=int(e.order.size());
            assert(k>=2);
            vector<int> out(k);
            Mask S=0,actors=0;
            for(int r=0;r<k;r++){
                int x=e.order[r],y=partner[x]+m;
                assert(x<m&&!(actors&mark(x)));actors|=mark(x);
                out[r]=partner[e.order[(r+1)%k]];
                assert(reach[x][len[x]]==reach[y][len[y]]);
                S|=reach[x][len[x]];
            }
            steps.emplace_back();
            auto add=[&](int x,int y){
                int i=++len[x];
                assert(i<m&&!(seen[x][i-1]&mark(y%m)));
                seen[x][i]=seen[x][i-1]|mark(y%m);
                reach[x][i]=S;
                assert(!(seen[x][i]&~S));
                steps.back().emplace_back(x,i);
                int u=0;
                while(!(reach[x][u]&mark(y%m)))++u;
                assert(0<u&&u<=i);
                return u;
            };
            for(int r=0;r<k;r++){
                int x=e.order[r],y=m+out[r];
                partner[x]=out[r];
                int u=add(x,y),v=add(y,x);
                assert(u+v<=mass(S));
                pairs.push_back({x,y,len[x],len[y],u,v,mass(S)});
            }
        }
    }
    // Test the block condition directly from partner lists. No supports,
    // meeting times or inequality values are used in this test.
    bool binary(int h)const{
        for(const auto&e:steps){
            auto band=[&](int i){
                int a=0;
                if(i<h)while(i)i/=2,++a;
                return a;
            };
            int b=band(e.front().second);
            for(auto p:e)if(b!=band(p.second))return false;
        }
        for(int x=0;x<2*m;x++){
            int t=min(len[x]+1,h);
            if(t&(t-1))return false;
            for(int a=2;a<=t;a*=2){
                Mask A=seen[x][a-1];
                for(int y=0;y<2*m;y++)if(A&mark(y%m)){
                    if(len[y]+1<a||seen[y][a-1]!=A)return false;
                }
            }
        }
        return true;
    }
    struct Result{int debt,unused,slack;};
    Result check(const int*h)const{
        int left=0,miss=0,slack=0;
        for(int x=0;x<2*m;x++){
            int b=min(h[x],len[x]+1);
            left-=2*(b*b-1);
            for(int i=1;i<b;i++){
                left+=3*mass(reach[x][i]);
                miss+=mass(reach[x][i]&~seen[x][len[x]]);
            }
        }
        for(auto p:pairs){
            int a=h[p.x],b=h[p.y];assert(min(a,b)>=1&&max(a,b)<=min(a,b)+1);
            int A=p.i<a,B=p.j<b;
            int D=min(p.i,a)-min(p.u,a),E=min(p.j,b)-min(p.v,b);
            int z=(A+B)*p.s+2*(D+E-A*p.i-B*p.j);
            assert(z>=0);
            if(A!=B&&a==b)assert(z>=1);
            slack+=z;
        }
        assert(left==2*miss+slack);
        return {left,miss,slack};
    }
    Result constant(int h)const{
        int limits[2*L];fill_n(limits,2*m,h);
        Result r=check(limits);
        assert((r.debt==0)==binary(h));
        return r;
    }
};
long long words,orbits,checks,numEqual[65];
void visit(Word&w,Perm partner,Perm used,const vector<int>&fix){
    int z=fact(n)/int(fix.size());
    ++orbits;words+=z;
    Test t(n,w);
    for(int h=1;h<=n;h++){
        if(!t.constant(h).debt)numEqual[h]+=z;
        ++checks;
        // Adjacent thresholds are independently chosen on each line.
        // Exhaust the binary choices up to n=3 and sample above that.
        int masks=bit(2*n);
        int count=n<=3?masks:8;
        for(int j=0;j<count;j++){
            int a[10];
            int mask=n<=3?j:int((orbits*593+197*j+439*h)%masks);
            for(int i=0;i<2*n;i++)a[i]=h+((mask>>i)&1);
            t.check(a);
            ++checks;
        }
    }
    for(int j=0;j<int(events.size());j++){
        bool canonical=true;
        for(int k:fix)if(image[k][j]<j){canonical=false;break;}
        if(!canonical)continue;
        auto&e=events[j];
        Perm p=partner,v=used;
        e.run(p);
        bool legal=true;
        for(int i:e.order){
            if(v[i]&bit(p[i])){legal=false;break;}
            v[i]|=bit(p[i]);
        }
        if(!legal)continue;
        vector<int> stab;
        for(int k:fix)if(image[k][j]==j)stab.push_back(k);
        assert(!stab.empty());
        w.push_back(e);visit(w,p,v,stab);w.pop_back();
    }
}

Word xorWord(int m){
    Word w;
    for(int j=1;j<m;j++)for(int i=0;i<m;i++){
        int x=i^j^(j-1);
        if(i<x)w.push_back({{i,x}});
    }
    return w;
}
int main(){
    for(n=1;n<=5;n++){
        build();Word w;
        vector<int> all(fact(n));iota(all.begin(),all.end(),0);
        words=orbits=checks=0;fill_n(numEqual,65,0);
        visit(w,{0,1,2,3,4},{1,2,4,8,16},all);
        printf("%d couples  %lld orbits  %lld histories  %lld tests  equality",
               n,orbits,words,checks);
        for(int h=1;h<=n;h++)printf(" %lld",numEqual[h]);
        puts("");fflush(stdout);
    }
    Word q={{{0,1}},{{0,2}},{{1,3}},{{0,1}}};
    auto r=Test(4,q).constant(4);
    assert(r.slack==0&&r.unused>0);
    printf("four-swap control  pair slack %d  unused %d  difference %d\n",
           r.slack,r.unused,r.debt);
    // An asynchronous saturated join. In the second exchange of
    // the join the men move at two different personal ranks.
    Word w=xorWord(4);
    for(auto e:xorWord(4)){
        for(int&x:e.order)x+=4;
        w.push_back(e);
    }
    Word join={{{0,4}},{{1,0,5}},{{2,6}},{{3,7}},
               {{0,2}},{{1,3}},{{1,2}},{{0,2,3}},{{1,3}}};
    w.insert(w.end(),join.begin(),join.end());
    for(auto e:xorWord(4)){
        for(int&x:e.order)x+=4;
        w.push_back(e);
    }
    Test a(8,w);
    for(int i=0;i<16;i++)assert(a.len[i]==7);
    assert(!a.constant(8).debt);
    Word reverseWord(w.rbegin(),w.rend());
    for(auto&e:reverseWord)reverse(e.order.begin()+1,e.order.end());
    Test b(8,reverseWord);
    printf("asynchronous join  difference forward %d  reverse %d\n",
           a.constant(8).debt,b.constant(8).debt);
    for(int m:{8,16,32,64}){
        Test t(m,xorWord(m));
        printf("XOR %d  equality at",m);
        for(int h=1;h<=m;h++){
            auto a=t.constant(h);
            assert((a.debt==0)==((h&(h-1))==0));
            if(!a.debt)printf(" %d",h);
        }
        puts("");
    }
}
