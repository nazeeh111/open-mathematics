// Second check of terminal subdivision. Use the same forward tables,
// but visit incoming arcs individually, without grouping, without
// reusing covers of intermediate vertices, and with a separate test.
#define main bridge_main
#include "bridge-gram.cpp"
#undef main
#include <algorithm>
namespace direct {
using I=long long;
using W=__int128;
const I B=195472LL*1024*1024;
long long tested=0,subdivisions=0,traversals=0,mat=0;
int deepest=0;
struct Pair {const Action*action;Values cap;int source;};
vector<Pair> steps;
vector<Values> yes,no;
int root;

bool interval(const Values&v,int code,int lo,int hi,int extra,int charge){
    // Scale z by a further factor of two, to include the row weights
    // as integers on each side of a Gram product.
    if(v.u[255]<lo)return true;
    I z[256]{};
    int j=min(hi,int(v.u[255]));
    z[0]=2LL*(2*71824-61504+j*j-2*charge);
    for(int S=1;S<=255;S++){
        int f=v.u[member[code][255-S]];
        if(card(S)==1){
            f=min(f,81);
            if((code&S)&&((code&(S*2))||S==128)){
                int b=min(extra,max(0,f-1));
                int inc=0;
                while(12*inc<5*b)++inc;
                f+=inc;
            }
        }
        z[S]=(I(4)*f*f)<<(2*card(S));
    }
    I total=0;
    for(I t:z){assert(t>=0&&t<(1<<22));total+=t*t;}
    if(2*total<=B)return true;
    for(int a=1;a<255;a++){
        if(card(a)>4)continue; // transpose in the unweighted case
        bool weighted=card(a)==4;
        if(!weighted&&total<=B)continue;
        auto weight=[&](int s){
            if(!weighted)return 2;
            return card(s)==1?4:(card(s)==3?1:2);
        };
        int b=255-a;
        I norm=0;
        for(int s=0;s<256;s++)norm+=z[s]*z[s]*weight(s&a);
        if(norm<=2*B)continue;
        ++mat;
        W value=0;
        // Take column scalar products, separately weighting the rows.
        // If the row set is smaller, use the transposed unweighted formula.
        if(!weighted)swap(a,b);
        for(int y=b;;y=(y-1)&b){
            for(int u=b;;u=(u-1)&b){
                I dot=0;
                for(int x=a;;x=(x-1)&a){
                    dot+=z[x|y]*z[x|u]*weight(x);
                    if(!x)break;
                }
                value+=W(dot)*dot;
                if(!u)break;
            }
            if(!y)break;
        }
        if(!weighted)swap(a,b);
        if(value>W(4)*B*B)return false;
    }
    return true;
}
bool good(const Values&v,int code){
    ++tested;
    return interval(v,code,1,148,30,8725)&&interval(v,code,149,215,30,6544)
        &&interval(v,code,216,226,20,4259)&&interval(v,code,227,230,15,3155)
        &&interval(v,code,231,236,8,1654);
}
bool covers(const Values&a,const Values&b){
    for(int z:graph[root].coords)if(a.u[z]<b.u[z])return false;
    return true;
}
bool accepts(Values v){
    ++traversals;
    for(auto k=steps.rbegin();k!=steps.rend();++k){
        Values a=k->cap;
        for(auto&row:k->action->plans){
            int sum=0;
            for(int i=0;i<row.num;i++)
                sum+=v.u[member[k->source][row.src[i]]];
            a.u[row.dst]=min(sum,int(a.u[row.dst]));
        }
        v=a;
    }
    for(auto&h:yes)if(covers(h,v))return true;
    for(auto&h:no)if(covers(v,h))return false;
    bool ok=good(v,graph[root].code);
    assert(ok==passes(v,graph[root].code,LIMIT));
    auto&tab=ok?yes:no;
    tab.erase(remove_if(tab.begin(),tab.end(),[&](const auto&h){
        return ok?covers(v,h):covers(h,v);
    }),tab.end());
    tab.push_back(v);
    return ok;
}
void recurse(int id,int t){
    auto v=read_v(id,t);
    deepest=max(deepest,int(steps.size()));
    if(accepts(v))return;
    if(steps.empty()){
        printf("direct root %d\n",root);fflush(stdout);
    }
    ++subdivisions;
    auto&n=graph[id];
    if(id==0){
        Values start{};fill_n(start.u,256,1);
        assert(accepts(start));
    }
    bool child=false;
    for(auto a:n.in){
        auto&x=graph[a.index];
        const auto&e=cache[x.code][a.action];
        if(x.birth>t-e.units)continue;
        child=true;
        assert(advance(x.key,e)&&dst==n.key);
        steps.push_back({&e,v,x.code});
        recurse(a.index,t-e.units);
        steps.pop_back();
    }
    assert(child||id==0);
}
void run(){
    prepare_small();trim_ends();
    for(root=0;root<int(graph.size());root++){
        auto&h=graph[root];int count=0;
        for(int s=1;s<=128;s*=2)if((h.code&s)&&((h.code&(s*2))||s==128))count++;
        assert((count!=0)==singleton(h.code));
        if(!count)continue;
        yes.clear();no.clear();
        recurse(root,LIMIT);
    }
    printf("direct tests %lld matrices %lld subdivisions %lld paths %lld depth %d\n",
          tested,mat,subdivisions,traversals,deepest);
    puts("direct comparisons verified");
}
}
int main(){
    small();graphs();build();direct::run();
}
