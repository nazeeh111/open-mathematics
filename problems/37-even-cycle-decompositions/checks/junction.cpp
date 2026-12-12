// Exhaust the interiors of the two distinguished vertices in the signed
// reduction. Independent vertex augmentation and positive transition replay.
#include "partition.hpp"
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
using namespace std;
using namespace partition_check;
using Map=array<int,11>;
using Classes=map<Map,Map>;
int wt(int z){return __builtin_popcount(z);}
int bit(int j){return 1<<j;}
int countEdges(const Map& a,int t) {
    int deg=0;
    for(int j=0;j<11;++j)if(t&bit(j))deg+=wt(a[j]&t);
    return deg/2;
}
bool valid(const Map& a,int n) {
    for(int i=0;i<n;++i) {
        if(wt(a[i])>4)return false;
        for(int j=0;j<i;++j)if((a[j]&bit(i)) && (a[i]&a[j]))return false;
    }
    for(int t=1;t<bit(n);++t)if(wt(t)>=3 && countEdges(a,t)>2*wt(t)-4)
        return false;
    return true;
}

// Order vertices by degree and the multiset of degrees in the first
// neighbourhood. Minimize over permutations within cells, omitting exchanges
// of genuine twins. No fixed names survive the calculation.
Map canonical(const Map& a,int n) {
    array<int,11> key{},sorted{},perm{};
    for(int i=0;i<n;++i) {
        key[i]=wt(a[i])<<20;
        for(int j=0;j<n;++j)if(a[i]&bit(j))key[i]+=1<<(4*wt(a[j]));
    }
    sorted=key;sort(sorted.begin(),sorted.begin()+n);
    Map best{},row{};best.fill(2048);
    auto rec=[&](auto&& self,int pos,int left)->void {
        if(!left){best=min(row,best);return;}
        for(int t=left;t;t&=t-1) {
            int i=__builtin_ctz(t);
            if(key[i]!=sorted[pos])continue;
            bool twin=false;
            for(int j=0;j<i;++j)if((left&bit(j)) && a[i]==a[j])twin=true;
            if(twin)continue;
            int mask=0;
            for(int j=0;j<pos;++j)if(a[i]&bit(perm[j]))mask|=bit(j);
            row[pos]=mask;perm[pos]=i;
            self(self,pos+1,left^bit(i));
        }
    };
    rec(rec,0,bit(n)-1);
    return best;
}
array<set<Map>,12> expected() {
    array<set<Map>,12> need;
    Classes reps;
    reps[Map{}]=Map{};
    for(int n=0;n<=11;++n) {
        Classes next;
        for(auto& [code,a]:reps) {
            if(n<3 || countEdges(a,bit(n)-1)==2*n-4)need[n].insert(code);
            if(n==11)continue;
            for(int z=0;z<bit(n);++z) {
                if(wt(z)>4)continue;
                Map b=a;
                b[n]=z;
                for(int j=0;j<n;j++)if(z&bit(j))b[j]|=bit(n);
                if(valid(b,n+1))next.emplace(canonical(b,n+1),b);
            }
        }
        reps.swap(next);
    }
    return need;
}
bool connected(int n,const Edges& e) {
    for(int t=1;t<bit(n-1);++t) {
        int k=0;
        for(auto [i,j]:e)k+=((t>>i)^(t>>j))&1;
        if(k<4)return false;
    }
    return true;
}
int main(int argc,char**argv)try{
    insist(argc==3,"usage: junction ordinary-graphs certificates");
    ifstream file(argv[1]),proof(argv[2]);
    insist(file&&proof,"missing file");
    auto need=expected();
    map<Edges,int> tasks;int count[12]{};
    string row;
    while(getline(file,row)) {
        int n=row.at(0)-63;
        insist(0<=n && n<=11 && int(row.size())==1+(n*(n-1)+11)/12,"graph6");
        Map a{};int q=0;
        Edges original;
        for(int j=0;j<n;++j)for(int i=0;i<j;++i,++q)
            if((row[1+q/6]-63)&(32>>(q%6))) {
                a[i]|=bit(j);a[j]|=bit(i);original.emplace_back(i+2,j+2);
            }
        if(!valid(a,n))continue;
        insist(need[n].erase(canonical(a,n))==1,"unexpected or duplicate interior");
        int links=int(original.size())-2*n+4;
        insist(0<=links && links<=4,"number of links");
        for(int i=0;i<links;i++)original.emplace_back(0,1);
        // Number of edges from each vertex to the first distinguished
        // vertex is chosen independently, then both final degrees checked.
        int radix=1;
        for(int i=0;i<n;i++)radix*=5-wt(a[i]);
        for(int b=0;b<radix;++b) {
            Edges e=original;
            int x=b,t=links,r=links;
            for(int j=0;j<n;++j) {
                int miss=4-wt(a[j]);
                int first=x%(miss+1);x/=miss+1;
                t+=first;r+=miss-first;
                for(int k=0;k<miss;k++)e.emplace_back(int(k>=first),j+2);
            }
            if(t!=4 || r!=4 || !connected(n+2,e))continue;
            insist(tasks.emplace(e,n+2).second,"duplicate assignment");
            ++count[n];
        }
    }
    insist(file.eof(),"read error");
    for(auto& row:need)insist(row.empty(),"omitted interior");
    while(getline(proof,row)) {
        istringstream line(row);int n;
        insist(bool(line>>n)&&2<=n && n<=13,"order");
        Edges e(2*n);
        for(auto& [a,b]:e)insist(bool(line>>a>>b),"edge parse");
        insist(tasks.erase(e)==1,"unexpected proof");
        for(int k=0;k<9;++k) {
            uint64_t word;
            insist(bool(line>>word),"missing word");
            Partition part(n,e,word);
            insist(part.trit[0]!=k%3 && part.trit[1]!=k/3,"forbidden pairing");
            bool link=false;
            int sums[2]{};
            for(auto c:part.cycles) {
                int touch=c.sites&3;
                insist(touch || !(c.length%2),"odd outside cycle");
                if(touch==3)link=true;
                for(int j=0;j<2;j++)if(touch&bit(j))sums[j]+=c.length;
            }
            insist(link || (sums[0]%2 && sums[1]%2),"wrong parity for separate visits");
        }
        string rest;insist(!(line>>rest),"extra proof");
    }
    insist(proof.eof() && tasks.empty(),"missing assignments");
    cout<<"ordinary assignments transitions"<<endl;
    for(int i=0;i<=11;++i)cout<<i<<' '<<count[i]<<' '<<9*count[i]<<endl;
    return 0;
}catch(const exception& ex){cerr<<"junction: "<<ex.what()<<endl;return 1;}
