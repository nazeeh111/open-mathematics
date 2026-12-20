// Upper products for supports on one or two lines omitted by the
// crossing layer. Reuse the complete, unrestricted forward tables.
// C++20 and signed 128-bit arithmetic, with assertions enabled.
#define main gram_program
#include "bridge-gram.cpp"
#undef main

namespace seam {
using LL=long long;
using Row=array<int,128>;
constexpr int ix[]={0,1,8,29,64,99,120,127,128};
constexpr int off[]={0,1,7,22,42,57,63,64};
constexpr int caps[]={1,1,2,3,10,20,48,96,268};

// For one free line x the two numbers being multiplied have
// sum at most q, and the first is known or at most p.
Row singleton_prices(const Vertex&n,const Values&v,int x,bool crude){
    Row a{};
    int ptr[8];copy_n(ix,8,ptr);
    for(int u=0;u<255;u++)if(!(u&x)&&u&&u!=(255^x)){
        int i=member[n.code][u],j=member[n.code][u|x];
        int p=v.u[i],q=v.u[j];
        if(crude&&card(i)>4)p=caps[card(i)];
        if(crude&&card(j)>4)q=caps[card(j)];
        int k=card(u),pos=ptr[k]++;
        if(i==j)continue;
        if(card(i)>4)p=min(p,q/2);
        a[pos]=p*max(0,q-p);
    }
    for(int k=1;k<7;k++){
        assert(ptr[k]==ix[k+1]);
        sort(a.begin()+ix[k],a.begin()+ix[k+1],greater<int>());
    }
    return a;
}

LL one(const Row&a,const Row&b){
    LL z=0;
    for(int k=1;k<=6;k++)for(int i=0;i<ix[k+1]-ix[k];i++)
        z+=LL(a[ix[k]+i])*b[ix[7-k]+i];
    return z;
}
LL two(const Row&a,const Row&b){
    LL z=0;
    for(int k=0;k<=6;k++)for(int j=0;j<off[k+1]-off[k];j++)
        for(int start:{0,64})z+=LL(a[start+off[k]+j])*b[start+off[6-k]+j];
    return z;
}
bool le(const Row&a,const Row&b){
    for(int j:{63,0,1,7,22,42,57,65,71,86,106,121,29,64,99,120})
        if(a[j]>b[j])return false;
    for(int i=0;i<128;i++)if(a[i]>b[i])return false;
    return true;
}
struct Front {
    int supplied=0;
    vector<Row> list;
    void add(const Row&a){
        ++supplied;
        for(auto&b:list)if(le(a,b))return;
        for(int j=int(list.size())-1;j>=0;j--)if(le(list[j],a)){
            swap(list[j],list.back());list.pop_back();
        }
        list.push_back(a);
    }
    void report(const char*tag){
        printf("list %s candidates %d retained %zu\n",tag,supplied,list.size());
    }
};
// Upper bounds on two numbers and on their sum.
int product(int a,int b,int q){
    assert(a>=0&&b>=0&&q>=0);
    if(a>b)swap(a,b);
    int x=min(q/2,a),y=min(b,q-x);
    return x*y;
}
// Two distinguished lines. Entries at 0..63 are P_empty P_both,
// and those at 64..127 are P_x P_y, grouped by domain size.
Row pair_prices(const Vertex&n,const Values&v,int x,int y,const int*low){
    Row a{};
    int ptr[7];copy_n(off,7,ptr);
    int act=255^x^y;
    const auto*c=member[n.code];
    for(int s=act;;s=(s-1)&act){
        int pos=ptr[card(s)]++;
        int m=c[s],u=c[s|x],w=c[s|y],d=c[s|x|y];
        int p=v.u[m],q=v.u[d],lo=low[m],l1=low[u]-lo,l2=low[w]-lo;
        assert(lo<=p&&p<=q&&l1>=0&&l2>=0);
        if((d&x)&&(d&y)){
            int left=q-l1-l2;
            int h=(card(m)<=4?p:max(lo,min(left/2,p)));
            a[pos]=h*max(0,left-h);
        }
        if((u&x)&&(w&y))a[64+pos]=product(v.u[u]-lo,v.u[w]-lo,q-lo);
        if(!s)break;
    }
    for(int k=1;k<=5;k++)for(int st:{0,64})
        sort(a.begin()+st+off[k],a.begin()+st+off[k+1],greater<int>());
    return a;
}

// In a history extended by the common end swap, maximize p(q-2p).
Row joined(const Vertex&n,const Values&v,int mask){
    int act=255-mask;
    int loc[7];copy_n(off,7,loc);
    Row p{};
    for(int s=(act-1)&act;s;s=(s-1)&act){
        auto a=member[n.code][s],b=member[n.code][s|mask];
        int q=v.u[b],w=v.u[a];
        if(card(a)>4)w=min(w,(q+2)/4);
        p[loc[card(s)]++]=w*max(0,q-2*w);
    }
    for(int k=1;k<=5;k++)sort(p.begin()+off[k],p.begin()+off[k+1],greater<int>());
    return p;
}


template<class Function>
LL largest(const Front&X,const Front&Y,Function f){
    LL best=0;
    for(auto&a:X.list)for(auto&b:Y.list)best=max(best,2*f(a,b));
    return best;
}

void collect(){
    Front raw,single,pair_all,pair189,pair221,pair247,end_swap;
    for(int id=0;id<int(graph.size());id++){
        auto&n=graph[id];
        assert(n.birth+8<=LIMIT); // all actions have been generated
        auto v=read_v(id,54);
        assert(v.u[255]<=248);
        assert(read_v(id,53).u[255]<=238&&read_v(id,51).u[255]<=224);
        int low[256];for(int d=0;d<256;d++)low[d]=n.raw.u[d];
        int top=v.u[255];
        for(int x=1;x<256;x*=2)if(n.code&x){
            raw.add(singleton_prices(n,v,x,true));
            single.add(singleton_prices(n,v,x,false));
            if(x<=64&&v.u[3*x]>1)end_swap.add(joined(n,v,3*x));
        }
        // Replacing an upper entry by a larger one is safe. This
        // also handles unattainable keys in the subtraction tests.
        for(int d:n.coords){
            v.u[d]=max<int>(v.u[d],low[d]);
            for(int z=d;z;z&=z-1)
                v.u[d]=max(v.u[d],v.u[member[n.code][d^(z&-z)]]);
            assert(v.u[d]<=268);
        }
        for(int x=1;x<=128;x*=2)if(n.code&x)
            for(int y=2*x;y<=128;y*=2)if((n.code&y)||y==2*x){
                Row a=pair_prices(n,v,x,y,low);
                if(a[0])continue;
                pair_all.add(a);
                if(top>=189)pair189.add(a);
                if(top>=221)pair221.add(a);
                if(top>=247)pair247.add(a);
            }
    }
    raw.report("crude");
    single.report("single");
    pair_all.report("two");
    pair189.report("two-189");
    pair221.report("two-221");
    pair247.report("two-247");
    end_swap.report("joined");
    fflush(stdout);

    LL u=largest(raw,raw,one),a=largest(single,single,one),b=largest(pair_all,pair_all,two);
    LL c=largest(pair189,pair221,two),d=largest(pair189,pair247,two);
    LL k=largest(end_swap,end_swap,two);
    printf("single %lld crude %lld pair %lld %lld %lld joined %lld\n",a,u,b,c,d,k);
    assert(u<=20062&&a<=9130&&b<=9960&&c<=8824&&d<=5228&&k<=10576);
}
}
int main(){
    small();graphs();build();prepare_small();
    seam::collect();
    puts("separate and common idle positions verified");
    return 0;
}
