// Separate audit for chain-width.cpp. Search in the unused partner graph.
// Use the opposite direction around each cycle, the full list of previous
// events for the chain recurrence, and a table of integer prefix budgets.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <set>
#include <vector>

namespace {
constexpr int M=9, B=M*(M-1), L=B/2;
using Set=unsigned;
using A=std::array<int,M>;
using Counts=std::array<int,L+1>;
using Word=std::vector<Set>;
int n,goal,bound;
int room[M+1][B+1]{};
Set words[L]{};
int values[L]{},gain[L]{};
A path[L]{};
std::set<Word> found;
unsigned long long nodes=0, finishes=0;

void build(){
    for(int t=1;t<=n;++t) {
        std::fill(room[t],room[t]+B+1,-10000);
        for(int c=0;c<=t*(t-1);++c) {
            // Maximize the sum of future counts up through each size h.
            Counts last{};
            last.fill(-10000);
            last[0]=0;
            for(int h=t;h<=n;++h){
                Counts curr{};
                curr.fill(-10000);
                for(int y=0;2*y+c<=h*(h-1);++y)
                    for(int x=0;x<=y;++x)
                        if(h==t || x+y+c<=(h-1)*(h-2)+1)
                            curr[y]=std::max(curr[y],last[x]+y);
                last=curr;
            }
            room[t][c]=*std::max_element(last.begin(),last.end());
        }
    }
}

void track(int k,int score,Word& r){
    r.push_back(words[k]);
    int need=score-gain[k];
    if (need<=0) found.emplace(r.rbegin(),r.rend());
    for(int j=0;j<k;++j)
        if(values[j]>=need && (words[j]&words[k])) track(j,need,r);
    r.pop_back();
}

struct Board {
    // unused[i] contains the women available to man i, numbered by
    // their current owners. The diagonal is always zero.
    Set unused[M]{};
    int fresh=0,spent=0,top=0;
    Board(){
        for(int i=0;i<n;++i) unused[i]=((1u<<n)-1)^(1u<<i);
    }
    void close(int d,int newsize,int k,Set picked) const {
        int cost=spent+d;
        if(cost>newsize*(newsize-1))return;
        int b=n+1-newsize;
        if(top+b+room[newsize][cost]<goal)return;
        int score=b;
        for(int j=0;j<k;++j)
            if(words[j]&picked)score=std::max(score,b+values[j]);
        assert(score<=bound);
        if(std::max(top,score)+room[newsize][cost]<goal)return;
        assert(k<L);
        words[k]=picked;
        gain[k]=b;
        values[k]=score;
        if(score>=goal) {
            ++finishes;
            assert(n==7);
            Word r;
            track(k,goal,r);
        }
        Board next=*this;
        auto& order=path[k];
        for(int i=0;i<n;++i){
            Set updated=unused[i]&~picked;
            for(int a=0;a<d;++a)
                if(i!=order[a] && (unused[i]>>order[(a+1)%d]&1))
                    updated |= 1u<<order[a];
            next.unused[i]=updated;
        }
        next.fresh=newsize;
        next.spent=cost;
        next.top=std::max(top,score);
        next.search(k+1);
    }

    void walk(int k,int f,int h,Set range,Set picked) const {
        const auto& order=path[k];
        auto options=unused[order[h-1]];
        if(h>1 && (options>>order[0]&1))close(h,f,k,picked);
        if(h==n)return;
        // Possible new lengths of an extension are bounded before
        // considering which available owners will supply the edges.
        int c=spent+h+1;
        bool live=false;
        for(int t=f;t<=n;++t){
            int low=c+std::max(0,t-f-1);
            if(low<=t*(t-1)&&top+n+1-t+room[t][low]>=goal){live=true;break;}
        }
        if(!live)return;
        options &= range & ~picked & ((1u<<std::min(n,f+1))-1);
        while(options) {
            int p=__builtin_ctz(options);
            options&=options-1;
            path[k][h]=p;
            walk(k,std::max(f,p+1),h+1,range,picked|(1u<<p));
        }
    }

    void search(int k) const {
        ++nodes;
        if(k==L || top+room[std::max(fresh,1)][spent]<goal)return;
        for(int i=0;i<=fresh && i+1<n;++i){
            path[k][0]=i;
            walk(k,std::max(fresh,i+1),1,~((1u<<(i+1))-1),1u<<i);
        }
    }
};

using Shape=std::array<unsigned,7>;
Shape columns(const Word& w){
    Shape s{};
    for(auto x:w)for(int i=0;i<7;i++)s[i]=(s[i]<<1)+(x>>i&1);
    std::sort(s.begin(),s.end());
    return s;
}
void audit(){
    std::set<Shape> sig,large;
    for(auto&w:found){
        Set used=0;
        int score=0;
        for(auto x:w){used|=x;score+=8-__builtin_popcount(used);}
        assert(score>=43);
        sig.insert(columns(w));
        if(score>=44)large.insert(columns(w));
    }
    std::printf("unique prefixes %zu signatures %zu possibly heavy %zu\n",found.size(),sig.size(),large.size());
    // Direct incidence comparison on the raw words by a rolling bit code.
    int tests=0;
    for(auto& a:found){
        Set used=0;
        int score=0;
        for(auto x:a){used|=x;score+=8-__builtin_popcount(used);}
        if(score<44)continue;
        for(auto& b:found) {
            int size=std::max(a.size(),b.size());
            for(int t=size;t<=28&&t+size<=43;t++){
                int r=int(a.size()+b.size())-t;
                assert(r>0 && r<=int(a.size()) && r<=int(b.size()));
                assert(columns(Word(a.end()-r,a.end()))!=columns(Word(b.rbegin(),b.rbegin()+r)));
                ++tests;
            }
        }
    }
    std::printf("overlap tests %d\n",tests);
    assert(tests==51728);
}
}
int main(){
    for(auto [q,p]:std::vector<std::pair<int,int>>{{7,27},{8,44},{9,67},{10,98}}){
        n=q-1;bound=p;goal=q==8?43:bound+1;
        nodes=finishes=0;
        build();
        Board{}.search(0);
        std::printf("q %d score at most %d nodes %llu terminal words %llu\n",q,p,nodes,finishes);
        if(q==8)audit();
        std::fflush(stdout);
    }
    std::puts("separate prefix audit passed");
}
