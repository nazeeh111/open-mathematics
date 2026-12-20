// Independent enumeration of the cases of orders 16 through 23 without an induced hexagon.
// The labelling convention is common to both enumerations. This reader
// reconstructs the initial multisets, generates neighbour counts in twin
// classes, and tests forced hexagons by opposite vertex pairs.
#include "partition.hpp"
#include <fstream>
#include <iostream>
#include <map>
#include <set>
using namespace std;
using namespace partition_check;
using Mask=uint32_t;
using Seed=vector<int>;
constexpr int N=23;
int order=N;
constexpr Mask bit(int x){return 1u<<x;}
int pop(Mask x){return __builtin_popcount(x);}
int lowest(Mask x){return __builtin_ctz(x);}
map<string,uint64_t> proofs;
long long leaves=0;

int score(const Seed& v) {
    int t=0;
    for(int z:v)t+=pop(z)*(pop(z)-1)/2;
    return t;
}
void rootTypes(set<Seed>& types,int mask,array<int,4> slots,Seed& v) {
    if(mask==0) {
        if(slots!=array<int,4>{} || score(v)<4)return;
        array<int,4> p={1,2,4,8};
        Seed best;
        do {
            Seed permuted;
            for(int z:v) {
                int value=0;
                for(int i=0;i<4;i++)if(z&bit(i))value+=p[i];
                permuted.push_back(value);
            }
            sort(permuted.begin(),permuted.end(),greater<int>());
            best=max(best,permuted);
        }while(next_permutation(p.begin(),p.end()));
        types.insert(best);
        return;
    }
    int copies=3;
    for(int i=0;i<4;i++)if(mask&bit(i))copies=min(copies,slots[i]);
    for(int count=0;count<=copies;++count) {
        auto r=slots;
        for(int i=0;i<4;i++)if(mask&bit(i))r[i]-=count;
        v.insert(v.end(),count,mask);
        rootTypes(types,mask-1,r,v);
        v.resize(v.size()-count);
    }
}
struct State {
    Mask adj[N]{};
    // At 23 count a square exactly when the last of its edges is inserted.
    int squares[N]{};
    int maximum=0;
    void add(int a,int b) {
        if(order==23) {
            for(Mask q=adj[a];q;q&=q-1) {
                int x=lowest(q);
                for(Mask r=adj[b]&adj[x];r;r&=r-1) {
                    int y=lowest(r);
                    maximum=max(maximum,++squares[a]);maximum=max(maximum,++squares[b]);
                    maximum=max(maximum,++squares[x]);maximum=max(maximum,++squares[y]);
                }
            }
        }
        adj[a]|=bit(b);adj[b]|=bit(a);
    }
    bool smallShore(int k)const {
        // At most 17 vertices have been exposed in an initial graph.
        for(Mask s=1;s<bit(k);s+=2) {
            if(pop(s)<3 || pop(s)>order-3)continue;
            int deg=0;
            for(Mask t=s;t;t&=t-1)deg+=pop(adj[lowest(t)]&s);
            if(4*pop(s)-deg<8)return true;
        }
        return false;
    }
    void certify()const {
        string key(1,char(63+order));
        Edges e;
        int block=0,k=0;
        for(int b=1;b<order;++b)for(int a=0;a<b;++a) {
            bool present=adj[a]&bit(b);
            if(present)e.emplace_back(a,b);
            block=2*block+present;
            if(++k==6){key+=char(63+block);k=0;block=0;}
        }
        if(k)key+=char(63+(block<<(6-k)));
        auto it=proofs.find(key);
        insist(it!=proofs.end(),"no proof for "+key);
        Partition part(order,e,it->second);
        for(auto c:part.cycles)insist(!(c.length&1),"odd cycle");
        proofs.erase(it);
        ++leaves;
    }
    bool forbidden(const Mask* open,Mask active,Mask modified)const {
        // For opposite vertices i,j the three possible diagonals must be
        // absent and already impossible. Look for two independent edges
        // between N(i) and N(j) whose two cross edges are unavailable.
        // Any newly forced hexagon meets the ends of some added edge,
        // either on the hexagon or at a newly unavailable diagonal.
        for(Mask m=active&modified;m;m&=m-1) {
            int i=lowest(m);
            if(pop(adj[i])<2)continue;
            Mask candidates=order==23?(active^bit(i)):(m&(m-1));
            for(Mask p=candidates&~(adj[i]|open[i]);p;p&=p-1) {
                int j=lowest(p);
                Mask r=adj[j]&~adj[i];
                if(pop(r)<2)continue;
                Mask prev=0;
                for(Mask l=adj[i]&~adj[j];l;l&=l-1) {
                    int a=lowest(l);Mask ar=adj[a]&r;
                    if(!ar)continue;
                    for(Mask bset=prev;bset;bset&=bset-1) {
                        int b=lowest(bset);
                        if((ar&~(adj[b]|open[b])) &&
                           (r&adj[b]&~(adj[a]|open[a])))return true;
                    }
                    prev|=bit(a);
                }
            }
        }
        return false;
    }
    void extend(const vector<Mask>& groups,size_t pos,int v,int deficit,Mask chosen,int cap)const {
        if(!deficit) {
            State next=*this;
            for(Mask q=chosen;q;q&=q-1)next.add(v,lowest(q));
            next.visit(cap,order==23?(bit(v)|chosen):~Mask(0));
        } else if(pos<groups.size()) {
            Mask group=groups[pos];
            extend(groups,pos+1,v,deficit,chosen,cap);
            while(group && deficit) {
                int w=lowest(group);group&=group-1;
                if(adj[w]&chosen)break;
                --deficit;chosen|=bit(w);
                extend(groups,pos+1,v,deficit,chosen,cap);
            }
        }
    }
    void visit(int cap,Mask modified=~Mask(0))const {
        if(maximum>cap)return;
        Mask active=0,unfinished=0;
        for(int i=0;i<order;i++) {
            if(adj[i])active|=bit(i);
            if(pop(adj[i])<4)unfinished|=bit(i);
        }
        Mask open[N]{};
        int choice=-1,priority=1000;
        for(Mask a=unfinished;a;a&=a-1) {
            int i=lowest(a);
            Mask others=unfinished&~(bit(i)|adj[i]);
            for(Mask j=others;j;j&=j-1) {
                int k=lowest(j);
                if(!(adj[k]&adj[i]))open[i]|=bit(k);
            }
            int d=4-pop(adj[i]);
            if(pop(open[i])<d)return;
            int key=(pop(open[i])==d)?0:100*d+pop(open[i]&active);
            if(adj[i] && key<priority){choice=i;priority=key;}
        }
        if(order!=23)for(Mask a=active;a;a&=a-1) {
            int i=lowest(a);
            if(pop(adj[i])<2)continue;
            int s=0;
            for(Mask b=active&~(bit(i)|adj[i]);b;b&=b-1) {
                int k=pop(adj[i]&adj[lowest(b)]);
                s+=k*(k-1)/2;
            }
            if(s>cap)return;
        }
        if(forbidden(open,active,modified))return;
        if(!unfinished){certify();return;}
        if(choice<0)return;
        vector<Mask> groups;
        for(Mask u=open[choice];u;u&=u-1) {
            int j=lowest(u);size_t k=0;
            while(k<groups.size() && adj[lowest(groups[k])]!=adj[j])++k;
            if(k==groups.size())groups.push_back(0);
            groups[k]|=bit(j);
        }
        extend(groups,0,choice,4-pop(adj[choice]),0,cap);
    }
};
int main(int argc,char**argv)try{
    insist(argc==3 || argc==4,"usage: nohex-replay order certificate [root index]");
    const int pick=argc==4?stoi(argv[3]):-1;
    insist(argc==3 || pick>=0,"root index");
    order=stoi(argv[1]);insist(16<=order && order<=23,"requested order");
    ifstream input(argv[2]);string key;uint64_t w;
    insist(bool(input),"missing proof");
    while(input>>key) {
        insist(bool(input>>w),"invalid proof");
        insist(proofs.emplace(key,w).second,"duplicate row");
    }
    insist(input.eof(),"read failure");
    set<Seed> types;Seed v;
    rootTypes(types,15,{3,3,3,3},v);
    int count=0,index=int(types.size());
    for(auto& s:types) {
        --index;
        if(pick>=0 && index!=pick)continue;
        State g;
        for(int v=1;v<=4;v++)g.add(v,0);
        int k=5;
        for(int t:s) {
            for(int j=1;j<=4;j++)if(t&bit(j-1))g.add(k,j);
            ++k;
        }
        if(g.smallShore(k))continue;
        ++count;g.visit(score(s));
    }
    insist(proofs.empty(),"unused rows");
    if(pick>=0)insist(count==1,"not a retained root type");
    cout<<types.size()<<" root types, "<<count<<" retained, "<<leaves
        <<" labelled completions checked"<<endl;
    return 0;
}catch(const exception& e){cerr<<"nohex-replay: "<<e.what()<<endl;return 1;}
