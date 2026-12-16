// The marked side starts with all four distinguished swaps, possibly
// interleaved with independent events. Read off its pair coefficients.
#include "cut-chain-rank.hpp"
static_assert((chainRank==2 && MARKED_LIMIT==18) ||
              ((chainRank==3 || chainRank==4) && MARKED_LIMIT==24));
#ifdef MARKED_AUDIT
#include "marked-oracle.hpp"
#endif
std::map<std::pair<int,int>,int> high;
long long tails=0;
int signature() const {
    int marks=0,n=0;
    Word side{};
    for(int i=0;i<length;++i){
        int x=word[i].support;
        if(!(marks&x)){
            assert(x==3||x==12||x==48||x==192);
            marks|=x;
        }else side[n++]=x;
    }
    assert(marks==255);
    std::array<int,6> v{};
    int t=0;
    for(int a:{3,12,48,192})for(int b:{3,12,48,192})if(a<b){
        // Downsets confined to a,b, in the outward direction.
        int live=a|b,events[4],k=0;
        for(int j=0;j<n;++j){
            int x=side[j];
            if(x&~live)live&=~x;
            else {assert(k<4);events[k++]=x;}
        }
        for(int mask=1;mask<(1<<k);++mask){
            int free=255;bool ok=true;
            for(int j=0;j<k;++j)
                if(mask>>j&1)ok &= (events[j]&~free)==0;
                else free&=~events[j];
            v[t]+=ok;
        }
        ++t;
    }
    std::sort(v.begin(),v.end());
    int code=0;for(int x:v)code=code*10+x;
    return code;
}
void markedTail(const State &s,int remaining,int start){
    ++tails;
    int c=MARKED_LIMIT-remaining;
    const Counts &f=prefixCounts();
    int score=f[255];
    if(score>=floorScore(c)){
#ifdef MARKED_AUDIT
        validate(score,signature(),actualRank());
#endif
        auto key=std::make_pair(c,signature());
        if(score>high[key] && actualRank()==chainRank) high[key]=score;
    }
    if(remaining<2)return;
    // For any fixed nonempty tail subset its first selected event
    // requires a live pair. Bound its extensions by the largest fibre.
    int gain=0;
    for(int a=1;a<256;a*=2)for(int b=1;b<a;b*=2)gain=std::max(gain,f[255-a-b]);
    bool needed=false;
    for(int d=2;d<=remaining;++d)
        if(score+((1<<(d/2))-1)*gain>=floorScore(c+d))needed=true;
    if(!needed)return;
    for(int id:freshCycles(s,255,remaining)){
        const Move &m=moves[id];
        bool least=true;
        for(int j=length-1;j>=start && !(word[j].support&m.support);--j)
            if(word[j].support>m.support)least=false;
#ifndef MARKED_AUDIT
        if(!least)continue;
#endif
        State next=s;apply(next,m);word[length++]=m;
        markedTail(next,remaining-m.n,start);--length;
    }
}
static int floorScore(int c){
#ifdef CLASSIFY
    static_assert(chainRank==3 || chainRank==4);
    switch(c) {
    case 14:return 74;
    case 16:return 84;
    case 18:return 96;
    case 20:return 107;
    case 22:return 118;
    case 23:return 125;
    case 24:return 125;
    default:return 10000;
    }
#endif
    if(chainRank==2)return c==18?100:10000;
    switch(c){
    case 14:return 75;
    case 16:return 85;
    case 18:return 97;
    case 20:return 108;
    case 22:return 119;
    case 23:return 126;
    case 24:return 126;
    default:return 10000;
    }
}
