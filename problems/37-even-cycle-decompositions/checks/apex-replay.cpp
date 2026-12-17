// Independent replay of the small configurations for an ordinary signing
// and for a signing with the two positive edges 01 and 02.
#include "partition.hpp"
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
using namespace std;
using namespace partition_check;
using Bits = unsigned;
int wt(Bits a){return __builtin_popcount(a);}
int first(Bits a){return __builtin_ctz(a);}
Bits bit(int a){return 1u<<a;}
struct Adjacency {
    Bits row[19]{};
    void add(int a,int b){
        insist(a!=b && !(row[a]&bit(b)),"loop or repeated edge");
        row[a]|=bit(b);row[b]|=bit(a);
    }
    bool free(int a,int b)const{
        return a!=b && !(row[a]&bit(b)) && (!a || !b || !(row[a]&row[b]&~1u));
    }
    void insert(const Adjacency& g,int start,int n){
        for(int i=0;i<n;i++)row[start+i]=g.row[i]<<start;
    }
    int size(int n)const{
        int sum=0;for(int v=0;v<n;v++)sum+=wt(row[v]);return sum/2;
    }
    int degree(int n)const{
        int d=4;for(int v=0;v<n;v++)d=min(d,wt(row[v]));return d;
    }
    // A labelled adjacency triangle in an invariant order. Omit interchangeable
    // twins among the unused vertices of a cell, trying every other choice.
    uint64_t canonical(int n)const{
        int color[9]{},perm[9]{};
        for(int i=0;i<n;i++){
            color[i]=int(wt(row[i]))<<16;
            for(Bits j=row[i];j;j&=j-1)color[i]+=1<<(3*wt(row[first(j)]));
        }
        uint64_t best=~uint64_t(0);
        auto visit=[&](auto&& self,int k,Bits rest,uint64_t code)->void{
            if(!rest){best=min(best,code);return;}
            int cell=1<<29;
            for(Bits t=rest;t;t&=t-1)cell=min(cell,color[first(t)]);
            for(Bits t=rest;t;t&=t-1){
                int v=first(t);
                if(color[v]!=cell)continue;
                bool same=false;
                for(int u=0;u<v;u++)if((bit(u)&rest) && row[u]==row[v])same=true;
                if(same)continue;
                uint64_t next=code;
                for(int j=0;j<k;j++)next=next*2+((row[v]>>perm[j])&1);
                perm[k]=v;self(self,k+1,rest^bit(v),next);
            }
        };
        visit(visit,0,bit(n)-1,0);return best;
    }
};
using Key=pair<int,int>;
const Key five{5,6},seven{7,10},tight{7,11},nine{9,15};
map<Key,vector<Adjacency>> graphs;
void catalogue(const char* path){
    map<uint64_t,Adjacency> level;
    level[0]=Adjacency{};
    map<Key,set<uint64_t>> needed;
    for(Key key:{five,seven,tight,nine})needed[key]={};
    for(int n=0;n<=9;++n){
        map<uint64_t,Adjacency> next;
        for(const auto& [code,g]:level){
            Key key={n,g.size(n)};
            if(needed.count(key) && g.degree(n)>=(key==seven?1:2))needed[key].insert(code);
            if(n==9)continue;
            for(Bits neighbours=0;neighbours<bit(n);neighbours++){
                if(wt(neighbours)>4)continue;
                bool ok=true;
                Adjacency h=g;
                for(Bits b=neighbours;b;b&=b-1){
                    int v=first(b);
                    if(wt(g.row[v])==4 || (g.row[v]&neighbours)){ok=false;break;}
                    h.add(n,v);
                }
                if(ok)next.emplace(h.canonical(n+1),h);
            }
        }
        level.swap(next);
    }
    ifstream in(path);string key;
    while(getline(in,key)){
        int n=key.at(0)-63;
        insist((n==5 || n==7 || n==9) && int(key.size())==1+(n*(n-1)+11)/12,"bad catalogue key");
        Adjacency g;
        int pos=0;
        for(int j=0;j<n;j++)for(int i=0;i<j;i++,pos++)
            if((int(key[1+pos/6])-63)&(32>>(pos%6)))g.add(i,j);
        for(int i=0;i<n;i++)insist(wt(g.row[i])<=4,"catalogue degree");
        Key k={n,g.size(n)};
        insist(needed[k].erase(g.canonical(n))==1,"unexpected catalogue row");
        graphs[k].push_back(g);
    }
    insist(in.eof(),"catalogue read");
    for(const auto& [k,records]:needed)insist(records.empty(),"missing interior");
}

map<string,array<uint64_t,2>> proofs;
uint64_t accepted=0;
void check(const Adjacency& g){
    Edges e;string key(1,char(82));
    int digit=0,width=0;
    for(int b=0;b<19;b++)for(int a=0;a<b;a++){
        bool present=g.row[b]&bit(a);
        if(present)e.emplace_back(a,b);
        digit=digit*2+present;
        if(++width==6){key+=char(63+digit);width=digit=0;}
    }
    if(width)key+=char(63+(digit<<(6-width)));
    auto it=proofs.find(key);
    insist(it!=proofs.end(),"missing transition record for "+key);
    Partition usual(19,e,it->second[0]);
    for(auto c:usual.cycles)insist(c.length%2==0,"odd orbit");
    Partition p(19,e,it->second[1]);
    // Edges 01 and 02 are the first two positions at 0. They are on
    // different cycles exactly when the trit at that vertex is nonzero.
    for(auto cycle:p.cycles){
        bool odd=(cycle.sites&1) && p.trit[0]!=0;
        insist((cycle.length%2)==odd,"unbalanced orbit");
    }
    proofs.erase(it);++accepted;
}

// Fill the missing edges at each original interior vertex. Capacity at each
// connector is fixed. When needed, add the two direct edges between parts.
void extend(const Adjacency& g,int v,int f,int end,const array<int,9>& quota,int cross){
    if(v==19){
        if(cross)return;
        for(int i=0;i<f;++i)if(wt(g.row[i])!=4 || quota[i])return;
        check(g);return;
    }
    int need=4-wt(g.row[v]);
    if(need<0)return;
    Bits possible=0;
    for(int i=0;i<f;i++)if(quota[i]>0 && g.free(i,v))possible|=bit(i);
    if(v<end && cross)for(int i=end;i<19;i++)
        if(wt(g.row[i])<4 && g.free(i,v))possible|=bit(i);
    auto choose=[&](auto&& self,const Adjacency& h,Bits opts,int missing,
                    array<int,9> limits,int left)->void{
        if(!missing){
            if(v+1==end){
                if(left)return;
                for(int i=0;i<f;i++){
                    if(limits[i])return;
                    limits[i]=4-wt(h.row[i]);
                }
            }
            extend(h,v+1,f,end,limits,left);return;
        }
        for(Bits t=opts;wt(t)>=missing;t&=t-1){
            int i=first(t);
            if(!h.free(i,v))continue;
            int rest=left;
            auto next=limits;
            if(i<f)--next[i];
            else if(--rest<0)continue;
            Adjacency s=h;s.add(i,v);
            self(self,s,t&(t-1),missing-1,next,rest);
        }
    };
    choose(choose,g,possible,need,quota,cross);
}
void enumerate(int k){
    int f=(k==1 || k==4)?5:k==5?9:7;
    Key x=k==4?tight:five;
    Key y=k==1?nine:k==2?seven:k==5?five:tight;
    int cross=k==4?2:0;
    Adjacency base;
    base.add(0,1);base.add(0,2);base.add(1,2);
    if(k!=1){base.add(0,3);base.add(0,4);base.add(3,4);}
    // For the three internally marked trails with four visits, exactly
    // one trail has length three. Select the internal edge of that trail.
    vector<Adjacency> shapes;
    if(k==3){
        for(int u=1;u<f;u++)for(int v=u+1;v<f;v++)if(base.free(u,v)){
            Adjacency h=base;h.add(u,v);shapes.push_back(h);
        }
    }else if(k==5){
        // Classify by the number of shared vertices and, for two, their
        // relative position on the square. The two triangles are exchangeable.
        for(int common=0;common<=2;common++)
            for(int gap=1;gap<=(common==2?2:1);gap++){
                int r[4],fresh=5;
                for(int i=0;i<4;i++){
                    if(i==0 && common)r[i]=1;
                    else if(i==gap && common==2)r[i]=3;
                    else r[i]=fresh++;
                }
                Adjacency h=base;
                for(int i=0;i<4;i++)h.add(r[i],r[(i+1)%4]);
                shapes.push_back(h);
            }
    }else shapes.push_back(base);
    for(auto shape:shapes)for(Bits a=0;a<bit(f);a++){
        if(wt(a)!=(k==4?2:4))continue;
        array<int,9> quota{};
        bool ok=true;
        for(int i=0;i<f;i++){
            quota[i]=(a&bit(i))?2:0;
            int d=4-wt(shape.row[i])-quota[i];
            if(d<0 || d>2)ok=false;
            if(k==3){
                int extra=wt(shape.row[i])-wt(base.row[i]);
                if((d==1)!=(extra==1))ok=false;
            }else if(d%2)ok=false;
        }
        if(!ok)continue;
        for(const auto& u:graphs.at(x))for(const auto& v:graphs.at(y)){
            Adjacency g=shape;
            g.insert(u,f,x.first);g.insert(v,f+x.first,y.first);
            extend(g,f,f,f+x.first,quota,cross);
        }
    }
}
int main(int argc,char** argv)try{
    insist(argc==3,"usage: apex-replay interiors words");
    catalogue(argv[1]);
    ifstream in(argv[2]);string line;
    while(getline(in,line)){
        istringstream row(line);string key,extra;array<uint64_t,2> words;
        insist(bool(row>>key>>words[0]>>words[1]) && !(row>>extra),"transition syntax");
        insist(proofs.emplace(key,words).second,"duplicate key");
    }
    insist(in.eof(),"certificate read");
    cout<<"pattern records\n";
    for(int k=1;k<=5;++k){
        auto start=accepted;
        enumerate(k);cout<<k<<' '<<accepted-start<<endl;
    }
    insist(proofs.empty(),"extra transition");
    return 0;
}catch(const exception& e){cerr<<"apex: "<<e.what()<<endl;return 1;}
