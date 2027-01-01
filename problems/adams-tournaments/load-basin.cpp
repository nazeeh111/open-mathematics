// Add a length variable to the transfer of score-basin-harden-all.cpp.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <cassert>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
using Big=__int128_t;
const int n=27;
using Series=array<Big,n+1>;
array<unsigned,n> rows;
bool arc(int u,int v){return rows[u]>>v&1;}
string decimal(Big x){if(x<0)return "-"+decimal(-x);if(x<10)return string(1,'0'+int(x));return decimal(x/10)+char('0'+int(x%10));}

struct Block {
    int offset,size,all;
    using Word=tuple<int,int,int>;
    vector<Word> words;
    unordered_map<unsigned,array<int,64>> byMask;
    using Local=array<int64_t,7>;
    unordered_map<uint64_t,Local> combined;
    Block(int o,int b):offset(o),size(b),all((1<<b)-1){
        auto visit=[&](auto&& self,int first,int last,int used)->void{
            words.emplace_back(first,last,used);
            for(int w=0;w<b;++w)if(!(used>>w&1) && arc(o+last,o+w))
                self(self,first,w,used|(1<<w));
        };
        for(int w=0;w<b;++w)visit(visit,w,w,1<<w);
    }
    int mask(int endpoint,bool start)const{
        if(endpoint>=3)return endpoint>=offset && endpoint<offset+size?1<<(endpoint-offset):0;
        int ans=0;
        for(int w=0;w<size;++w)if(start?arc(endpoint,offset+w):arc(offset+w,endpoint))ans|=1<<w;
        return ans;
    }
    array<int,64>& patterns(unsigned code){
        auto [it,fresh]=byMask.try_emplace(code);
        if(fresh){
            auto& p=it->second;p.fill(0);
            p[0]=code>>12;
            for(auto [a,b,s]:words)if((code>>a&1) && (code>>(6+b)&1))++p[s];
        }
        return it->second;
    }
    const Local& ways(array<unsigned,4> req,int k){
        sort(req.begin(),req.begin()+k);
        uint64_t key=1;for(int i=0;i<k;++i)key=(key<<13)|req[i];
        auto it=combined.find(key);if(it!=combined.end())return it->second;
        array<int64_t,64> dp{};dp[0]=1;
        for(int i=0;i<k;++i){
            auto& p=patterns(req[i]);array<int64_t,64> next{};
            for(int used=0;used<=all;++used)if(dp[used]){
                int free=all^used,s=free;
                for(;;){next[used|s]+=dp[used]*p[s];if(!s)break;s=(s-1)&free;}
            }
            dp=next;
        }
        Local sum{};
        for(int s=0;s<=all;s++) sum[__builtin_popcount(s)]+=dp[s];
        return combined.emplace(key,sum).first->second;
    }
};
vector<Block> blocks;
struct Step{int from,to;array<int,4> old{},now{};};
array<vector<Step>,5> steps;
void buildSteps(int k){
    int total=1;for(int i=0;i<k;++i)total*=3;
    for(int from=0;from<total;++from)for(int to=from;to<total;++to){
        Step s{from,to};int a=from,b=to;bool good=true;
        for(int i=0;i<k;++i){
            s.old[i]=a%3;s.now[i]=b%3;
            if(s.old[i]>s.now[i])good=false;a/=3;b/=3;
        }
        if(good)steps[k].push_back(s);
    }
}
Series countTemplate(const vector<int>& pts){
    int k=pts.size()-1, bound=1;for(int i=0;i<k;++i)bound*=3;
    array<Series,81> dp{}; int start=0;
    for(int v:pts) if(v<3) ++start;
    dp[0][start]=1;
    for(auto& block:blocks){
        array<Series,81> next{};
        array<int,4> starts,ends;
        for(int i=0;i<k;++i){starts[i]=block.mask(pts[i],true);ends[i]=block.mask(pts[i+1],false);}
        for(auto& step:steps[k]){
            auto& source=dp[step.from];
            if(!any_of(source.begin(),source.end(),[](Big x){return x!=0;}))continue;
            array<unsigned,4> req{};
            int nr=0;bool possible=true;
            for(int i=0;i<k;++i){
                int a=step.old[i],b=step.now[i];
                if(b==0 || a==2)continue;
                int src=a==0?starts[i]:block.all, dst=b==2?ends[i]:block.all;
                if(src==0 || dst==0){possible=false;break;}
                req[nr++]=src|(dst<<6)|((a==1 && b==1)<<12);
            }
            if(possible) {
                const auto& ways=block.ways(req,nr);
                for(int l=start;l<=n;l++) if(source[l])
                    for(int j=0;j<=block.size && j+l<=n;j++)
                        next[step.to][l+j]+=source[l]*ways[j];
            }
        }
        dp=next;
    }
    Series result{};
    for(int st=0;st<bound;++st){
        bool ok=true;int t=st;
        for(int i=0;i<k;++i){
            int a=t%3;t/=3;
            if(a==1 || (a==0 && !(pts[i]<3 && pts[i+1]<3 && arc(pts[i],pts[i+1]))))ok=false;
        }
        if(ok) for(int j=0;j<=n;j++)result[j]+=dp[st][j];
    }
    return result;
}
Series paths(int u,int v){
    vector<int> checkpoints{u};Series count{};
    auto visit=[&](auto&& self,unsigned left)->void{
        checkpoints.push_back(v);
        auto part=countTemplate(checkpoints);
        for(int i=0;i<=n;++i)count[i]+=part[i];
        checkpoints.pop_back();
        for(unsigned opts=left;opts;opts&=opts-1){
            int j=__builtin_ctz(opts);checkpoints.push_back(j);self(self,left^(1u<<j));checkpoints.pop_back();
        }
    };
    visit(visit,7u&~(1u<<u)&~(1u<<v));
    return count;
}
int main(){
    for(auto& r:rows) { cin>>r; assert(cin && r<(1u<<n)); }
    int offset=3;
    vector<int> part(n,-1);
    for(int size:{6,3,3,3,3,6}){
        blocks.emplace_back(offset,size);
        for(int j=0;j<size;j++)part[j+offset]=offset;
        offset+=size;
    }
    auto rot=[](int v){return v/3*3+(v+1)%3;};
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        assert(arc(i,j)==arc(rot(i),rot(j)));
        if(i>=3 && part[i]<part[j]) assert(arc(i,j));
    }
    for(int k=1;k<=4;k++)buildSteps(k);
    for(int i=0;i<n;i+=3)for(int j=0;j<n;j++)if(i!=j){
        Series a=paths(i,j);
        assert(!a[0] && !a[1] && a[2]==arc(i,j));
        int u=i,v=j;
        for(int s=0;s<3;s++){
            cout<<u<<' '<<v;
            for(int l=2;l<=n;l++) cout<<' '<<decimal(a[l]);
            cout<<'\n';
            u=rot(u);v=rot(v);
        }
    }
}
