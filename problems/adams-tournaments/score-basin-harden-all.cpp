// Count all ordered-endpoint paths block by block; input is an independently generated fixture.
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
array<unsigned,n> rows;
bool arc(int u,int v){return rows[u]>>v&1;}
string decimal(Big x){if(x<0)return "-"+decimal(-x);if(x<10)return string(1,'0'+int(x));return decimal(x/10)+char('0'+int(x%10));}

struct Block {
    int offset,size,all;
    using Word=tuple<int,int,int>;
    vector<Word> words;
    unordered_map<unsigned,array<int,64>> byMask;
    unordered_map<uint64_t,int64_t> combined;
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
    int64_t ways(array<unsigned,4> req,int k){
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
        auto sum=accumulate(dp.begin(),dp.end(),int64_t(0));
        combined[key]=sum;return sum;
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
Big countTemplate(const vector<int>& pts){
    int k=pts.size()-1, bound=1;for(int i=0;i<k;++i)bound*=3;
    array<Big,81> dp{};dp[0]=1;
    for(auto& block:blocks){
        array<Big,81> next{};
        array<int,4> starts,ends;
        for(int i=0;i<k;++i){starts[i]=block.mask(pts[i],true);ends[i]=block.mask(pts[i+1],false);}
        for(auto& step:steps[k])if(dp[step.from]){
            array<unsigned,4> req{};
            int nr=0;bool possible=true;
            for(int i=0;i<k;++i){
                int a=step.old[i],b=step.now[i];
                if(b==0 || a==2)continue;
                int src=a==0?starts[i]:block.all, dst=b==2?ends[i]:block.all;
                if(src==0 || dst==0){possible=false;break;}
                req[nr++]=src|(dst<<6)|((a==1 && b==1)<<12);
            }
            if(possible)next[step.to]+=dp[step.from]*block.ways(req,nr);
        }
        dp=next;
    }
    Big result=0;
    for(int st=0;st<bound;++st){
        bool ok=true;int t=st;
        for(int i=0;i<k;++i){
            int a=t%3;t/=3;
            if(a==1 || (a==0 && !(pts[i]<3 && pts[i+1]<3 && arc(pts[i],pts[i+1]))))ok=false;
        }
        if(ok)result+=dp[st];
    }
    return result;
}
Big paths(int u,int v){
    vector<int> checkpoints{u};Big count=0;
    auto visit=[&](auto&& self,unsigned left)->void{
        checkpoints.push_back(v);count+=countTemplate(checkpoints);checkpoints.pop_back();
        for(unsigned opts=left;opts;opts&=opts-1){
            int j=__builtin_ctz(opts);checkpoints.push_back(j);self(self,left^(1u<<j));checkpoints.pop_back();
        }
    };
    visit(visit,7u&~(1u<<u)&~(1u<<v));
    return count;
}
int main(){
    string token;if(!(cin>>token) || token!="rows")return 1;
    for(auto& row:rows)if(!(cin>>row))return 1;
    int offset=3;for(int b:{6,3,3,3,3,6}){blocks.emplace_back(offset,b);offset+=b;}
    for(int k=1;k<=4;++k)buildSteps(k);
    map<tuple<int,int,int>,Big> cache;int neg=0,tie=0,pos=0;
    array<unsigned,n> W{};
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(arc(i,j)){
        auto key=make_tuple(i/3,j/3,(j%3-i%3+3)%3);
        auto it=cache.find(key);
        if(it==cache.end()){
            Big a=paths(i,j),b=paths(j,i);it=cache.emplace(key,a-b-1).first;
            cout<<i<<" "<<j<<" "<<decimal(a)<<" "<<decimal(b)<<" "<<decimal(it->second)<<endl;
        }
        if(it->second<0)++neg;else{W[i]|=1u<<j;if(it->second==0)++tie;else ++pos;}
    }
    cout<<"decreasing "<<neg<<" tied "<<tie<<" increasing "<<pos<<endl;
    for(int k=0;k<n;++k)for(int i=0;i<n;++i)if(W[i]>>k&1)W[i]|=W[k];
    cout<<"root component";for(int j=0;j<n;++j)if((W[0]>>j&1) && (W[j]&1))cout<<" "<<j;cout<<endl;
}
