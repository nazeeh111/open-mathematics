// Independent checks on short histories. C++17, no inputs.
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

struct Side {
    int len;
    int support[11]{},past[11]{},first[5]{},men[11]{};
    vector<int> line[10];
    int linkCount[11][11]{};
    explicit Side(const Word&w):len(int(w.size())){
        fill_n(first,n,-1);
        Perm partner{0,1,2,3,4};
        for(int j=0;j<len;j++){
            const auto&e=w[j];
            men[j]=e.men;
            support[j]=e.men;
            past[j]=bit(j);
            for(int u=0;u<j;u++)if(men[u]&men[j]){
                support[j]|=support[u];
                past[j]|=past[u];
            }
            e.run(partner);
            for(int x:e.order)if(first[x]<0)first[x]=j;
            for(int x:e.order){
                int y=partner[x];
                line[x].push_back(j);
                line[n+y].push_back(j);
                int s=pop(support[j]);
                auto seen=[&](int a,int b){
                    int t=0;
                    for(int q:line[a]){++t;if(support[q]&bit(b))return t;}
                    assert(false);return 0;
                };
                int u=seen(x,y),v=seen(n+y,x);
                assert(u+v<=s);
                if(s>=3&&pop(support[first[x]])==2)assert(v<=s-2);
                if(s>=3&&pop(support[first[y]])==2)assert(u<=s-2);
            }
        }
        for(int i=0;i<n;i++){
            assert(first[i]==(line[n+i].empty()?-1:line[n+i].front()));
            int byEvents=0;
            for(int j=0;j<len;j++)if(support[j]&bit(i))byEvents|=bit(j);
            for(int j=0;j<len;j++)
                assert(bool(byEvents&bit(j))==(first[i]>=0&&bool(past[j]&bit(first[i]))));
        }
        // A second movement on four labels with two initial swaps
        // must match the same number of outputs on the other swap.
        int assigned[11]{},size[11]{};
        for(int i=0;i<n;i++)if(first[i]>=0)size[first[i]]++;
        for(int i=0;i<n;i++){
            int a=first[i];if(a<0)continue;
            int r=pop(support[a]);
            if(r==3&&size[a]==1){
                assert(pop(men[a])==2 && pop(past[a])==2);
                for(int x:{i,n+i})if(line[x].size()>=2)
                    assert(pop(support[line[x][1]])>=4);
            }
            if(r!=2||line[i].size()<2)continue;
            int e=line[i][1],s=pop(support[e]);
            assert(s>=3);
            if(s==3)assert(size[e]==1&&pop(men[e])==2);
            if(s!=4)continue;
            int b=-1,newGroup=-1;
            for(int j=0;j<len;j++)if(past[e]&bit(j)){
                if(pop(support[j])==2&&j!=a)b=j;
                if(size[j]&&support[j]==support[e])newGroup=j;
            }
            if(b<0){
                assert(newGroup>=0 && size[newGroup]<=2);
                assigned[newGroup]++;
            }else{
                linkCount[a][b]++;
                int count[2]{};
                for(int x=0;x<n;x++)if(line[x].size()>=2&&line[x][1]==e){
                    if(first[x]==a)count[0]++;
                    if(first[x]==b)count[1]++;
                }
                assert(count[0]==count[1]);
            }
        }
        for(int j=0;j<len;j++)assert(assigned[j]<=size[j]);
        for(int x=0;x<2*n;x++)if(line[x].size()>=3){
            int a=line[x][0],e=line[x][1];
            if(pop(support[a])==2&&pop(support[e])==4){
                for(int b=0;b<len;b++)if(linkCount[a][b]==1&&(past[e]&bit(b))){
                    assert(linkCount[b][a]==1);
                    assert(pop(support[line[x][2]])>=5);
                }
            }
        }
    }
    int idealCount()const{
        vector<int> masks{0};
        for(int j=0;j<len;j++){
            int old=int(masks.size()),need=past[j]^bit(j);
            for(int i=0;i<old;i++)if((masks[i]&need)==need)
                masks.push_back(masks[i]|bit(j));
        }
        return int(masks.size());
    }
};

int stableCount(const Word&w){
    // Men rank the visited partners chronologically and women in
    // reverse order. Each appends the unvisited names in index order.
    int rank[10][5]{},count[10]{};
    Perm a{0,1,2,3,4};
    auto add=[&](int i){
        int j=a[i];
        assert(!rank[i][j]&&!rank[n+j][i]);
        rank[i][j]=++count[i];rank[n+j][i]=++count[n+j];
    };
    for(int i=0;i<n;i++)add(i);
    for(auto&e:w){e.run(a);for(int i:e.order)add(i);}
    for(int i=0;i<2*n;i++){
        int len=count[i];
        for(int j=0;j<n;j++){
            if(!rank[i][j])rank[i][j]=++count[i];
            else if(i>=n)rank[i][j]=len+1-rank[i][j];
        }
        assert(count[i]==n);
    }
    int stable=0;
    for(auto&p:group){
        bool ok=true;
        for(int i=0;i<n&&ok;i++)for(int j=0;j<n;j++)
            if(rank[i][p[j]]<rank[i][p[i]]&&rank[n+p[j]][i]<rank[n+p[j]][j]){
                ok=false;break;
            }
        stable+=ok;
    }
    return stable;
}

long long words,orbits,checks;
int peak;
void visit(Word&w,Perm partner,Perm used,const vector<int>&fix){
    ++orbits;words+=fact(n)/int(fix.size());
    Side a(w);
    Word rev(w.rbegin(),w.rend());
    for(auto&e:rev)reverse(e.order.begin()+1,e.order.end());
    Side b(rev);
    int count=a.idealCount();
    assert(b.idealCount()==count);
    assert(stableCount(w)==count);
    checks+=fact(n);peak=max(peak,count);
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
int main(){
    for(n=1;n<=5;n++){
        build();Word w;
        vector<int> all(fact(n));iota(all.begin(),all.end(),0);
        words=orbits=checks=0;peak=0;
        visit(w,{0,1,2,3,4},{1,2,4,8,16},all);
        printf("%d couples  %lld orbits  %lld histories  %lld assignments  maximum %d\n",
               n,orbits,words,checks,peak);
        fflush(stdout);
    }
}
