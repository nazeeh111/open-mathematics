#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <vector>

using Row=std::array<int,8>;
using Word=std::array<unsigned char,28>;
using Mask=std::uint32_t;
using Table=std::array<Row,8>;

struct Change {int e,f; unsigned char first,second; int erased,added;};
struct Trace {
    Word word;
    std::array<Mask,28> past{},future{};
    std::array<Row,28> before{};
    std::array<int,64> visits{};
    int defect=0;
    explicit Trace(const Word &input):word(input) {
        Row current{0,1,2,3,4,5,6,7}; std::array<Mask,8> latest{};
        for(int m=0;m<8;++m)++visits[8*m+m];
        for(int j=0;j<28;++j) {
            int x=word[j], a=__builtin_ctz(x), b=__builtin_ctz(x&(x-1));
            assert(__builtin_popcount(x)==2);
            before[j]=current;past[j]=(Mask{1}<<j)|latest[a]|latest[b];
            latest[a]=latest[b]=past[j];
            std::swap(current[a],current[b]);++visits[8*a+current[a]];++visits[8*b+current[b]];
        }
        for(int j=0;j<28;++j)for(Mask p=past[j];p;p&=p-1)future[__builtin_ctz(p)]|=Mask{1}<<j;
        for(int v:visits)defect+=(v==0);
    }
    Word canonical() const {
        Word result;Mask done=0;
        for(int j=0;j<28;++j){
            int best=-1;
            for(int i=0;i<28;++i) if(!(done&(Mask{1}<<i)) && (past[i]&~done)==(Mask{1}<<i))
                if(best<0 || word[i]<word[best])best=i;
            assert(best>=0);done|=Mask{1}<<best;result[j]=word[best];
        }
        return result;
    }
    template<class F> void changes(F apply) const {
        Row last;last.fill(-1);
        for(int f=0;f<28;++f)for(int bits=word[f];bits;bits&=bits-1) {
            int b=__builtin_ctz(bits),e=last[b];last[b]=f;
            if(e<0 || word[e]==word[f])continue;
            if((future[e]&past[f])!=((Mask{1}<<e)|(Mask{1}<<f)))continue;
            int a=__builtin_ctz(word[e]^(1<<b)), c=__builtin_ctz(word[f]^(1<<b));
            auto ac=static_cast<unsigned char>((1<<a)|(1<<c));
            int erase=8*b+before[e][a];
            apply(Change{e,f,ac,word[e],erase,8*a+before[f][c]});
            apply(Change{e,f,word[f],ac,erase,8*c+before[e][b]});
        }
    }
    Word change(const Change &m) const {
        Word altered;int n=0;
        Mask pair=(Mask{1}<<m.e)|(Mask{1}<<m.f);
        Mask preceding=past[m.f]&~pair;
        for(int i=0;i<28;++i)if(preceding&(Mask{1}<<i))altered[n++]=word[i];
        altered[n++]=m.first;altered[n++]=m.second;
        for(int i=0;i<28;++i)if(!((preceding|pair)&(Mask{1}<<i)))altered[n++]=word[i];
        assert(n==28);
        return Trace(altered).canonical();
    }
    int newDefect(const Change &m) const {
        assert(m.erased!=m.added && visits[m.erased]>0);
        return defect+(visits[m.erased]==1)-(visits[m.added]==0);
    }
    bool complementary() const {
        Row m{},w{},p{0,1,2,3,4,5,6,7};
        for(int x:word) {
            int a=__builtin_ctz(x),b=__builtin_ctz(x&(x-1));std::swap(p[a],p[b]);
            if(++m[a]!=++w[p[a]] || ++m[b]!=++w[p[b]]) return false;
        }
        return true;
    }
    int directCount() const {
        Table mr{},wr{};Row mt{},wt{};
        Row p{0,1,2,3,4,5,6,7};
        auto add=[&](int m){int w=p[m];mr[m][w]=mt[m]++;wr[w][m]=7-wt[w]++;};
        for(int m=0;m<8;++m)add(m);
        for(int x:word){
            int a=__builtin_ctz(x),b=__builtin_ctz(x&(x-1));
            std::swap(p[a],p[b]);add(a);add(b);
        }
        for(int i=0;i<8;++i)assert(mt[i]==8 && wt[i]==8);
        int allow[8][8][8]{};
        for(int i=0;i<8;++i)for(int w=0;w<8;++w)
            for(int j=i+1;j<8;++j)for(int v=0;v<8;++v) {
                if(w==v)continue;
                if(mr[i][v]<mr[i][w] && wr[v][i]<wr[v][j])continue;
                if(mr[j][w]<mr[j][v] && wr[w][j]<wr[w][i])continue;
                allow[i][w][j]|=1<<v;
            }
        auto go=[&](auto &&self,int i,const Row &options)->int{
            if(i==8)return 1;
            int result=0;
            for(int bits=options[i];bits;bits&=bits-1){
                int w=__builtin_ctz(bits);Row next=options; bool valid=true;
                for(int j=i+1;j<8;++j){next[j]&=allow[i][w][j];if(!next[j]){valid=false;break;}}
                if(valid)result+=self(self,i+1,next);
            }
            return result;
        };
        Row options;options.fill(255);
        return go(go,0,options);
    }
    int score() const {
        std::array<int,256> v;v.fill(1);
        for(int x:word){
            std::array<int,256> next;
            for(int s=0;s<256;++s)next[s]=v[s&~x]+((s&x)==x?v[s]:0);
            v=next;
        }
        int stable=directCount();if(stable!=v[255])std::abort();
        return stable;
    }
};

Word readSchedule(std::istringstream &fields) {
    Table rounds;
    for(auto &r:rounds){std::string s;fields>>s;assert(s.size()==8);for(int i=0;i<8;++i)r[i]=s[i]-'0';}
    Row identity{0,1,2,3,4,5,6,7};assert(rounds[0]==identity);
    Word trace;int n=0;
    for(int t=1;t<8;++t)for(int i=0;i<8;++i){
        int j=std::find(rounds[t-1].begin(),rounds[t-1].end(),rounds[t][i])-rounds[t-1].begin();
        assert(j!=i && j<8 && rounds[t-1][i]==rounds[t][j]);
        if(i<j)trace[n++]=(1<<i)|(1<<j);
    }
    assert(n==28);return Trace(trace).canonical();
}

void printTrace(int value,const Word &w,std::string tag) {
    std::cout<<tag<<" "<<value<<" supports";
    for(int x:w)std::cout<<" "<<x;
    std::cout<<std::endl;
}

int main(int argc,char **argv) {
    std::ofstream exported;
    if(argc>=3 && std::string(argv[argc-2])=="--export") {
        exported.exceptions(std::ios::badbit | std::ios::failbit);
        exported.open(argv[argc-1]); argc-=2;
    }
    auto exportHistory=[&](const Word &w) {
        if(!exported.is_open())return;
        exported<<"history "<<w.size();
        for(int x:w)exported<<" "<<x;
        exported<<'\n';
    };
    std::ifstream input("latin-maximizers.txt");assert(input);
    std::map<int,std::vector<Word>,std::greater<int>> seeds;
    std::string line;int value=0;
    while(std::getline(input,line)){
        std::istringstream fields(line);std::string tag;fields>>tag;
        if(tag=="count")fields>>value;
        if(tag=="schedule")seeds[value].push_back(readSchedule(fields));
    }
    assert(seeds[268].size()==6 && seeds[254].size()==32);
    if(argc>1 && std::string(argv[1])=="radius") {
        int radius=argc>2?std::atoi(argv[2]):4;
        std::set<Word> seen,original;
        std::vector<Word> frontier;
        for(const auto &[v,batch]:seeds)if(argc<4 || v==std::atoi(argv[3]))for(const Word &w:batch){seen.insert(w);original.insert(w);frontier.push_back(w);exportHistory(w);}
        int best=0,total=0,outside=0;Word witness{}, outsideWord{};
        for(int d=1;d<=radius;++d){
            std::vector<Word> next;int repaired=0;
            for(const Word &w:frontier){
                Trace tr(w);
                tr.changes([&](Change m){
                    int defect=tr.newDefect(m);if(defect>radius-d)return;
                    Word v=tr.change(m);
                    if(!seen.insert(v).second)return;
                    next.push_back(v);
                    if(!defect){
                        ++repaired;Trace check(v);assert(check.defect==0);exportHistory(v);
                        int score=check.score();
                        if(score>best){best=score;witness=v;}
                        if(score>outside && !check.complementary()){outside=score;outsideWord=v;}
                    }
                });
            }
            total+=repaired;frontier=std::move(next);
            std::cout<<"depth "<<d<<" retained "<<frontier.size()<<" new_saturated "<<repaired<<std::endl;
        }
        std::cout<<"radius "<<radius<<" seeds "<<original.size()<<" new_saturated "<<total<<std::endl;
        if(best)printTrace(best,witness,"best_new");
        if(outside)printTrace(outside,outsideWord,"best_noncomplementary");
        return 0;
    }
    if(argc>1 && std::string(argv[1])=="corridor") {
        int cap=argc>2?std::atoi(argv[2]):30000;
        std::set<Word> visited,original,saturated;
        struct Link{int parent,seedScore,seedIndex;Change move;};
        struct Pending{Word w;int depth,id;};
        std::vector<Link> history;std::deque<Pending> queue;int bestId=-1,outsideId=-1;
        for(const auto &[score,batch]:seeds) for(int i=0;i<(int)batch.size();++i) {
            const Word &w=batch[i];int id=history.size();history.push_back({-1,score,i+1,{}});
            visited.insert(w);original.insert(w);saturated.insert(w);queue.push_back({w,0,id});exportHistory(w);
        }
        int expanded=0,best=0,depth=0,outside=0;Word witness{},outsideWord{};
        while(!queue.empty() && expanded<cap) {
            auto item=queue.front();const Word w=item.w;depth=item.depth;queue.pop_front();Trace tr(w);++expanded;
            tr.changes([&](Change m){
                int defect=tr.newDefect(m);
                if(defect>1)return;
                Word next=tr.change(m);
                if(!visited.insert(next).second)return;
                int id=history.size();history.push_back({item.id,0,0,m});
                queue.push_back({next,depth+1,id});
                if(!defect){
                    Trace result(next);assert(result.defect==0);
                    saturated.insert(next);exportHistory(next);int v=result.score();
                    if(v>best && !original.count(next)){best=v;witness=next;bestId=id;}
                    if(v>outside && !result.complementary()){outside=v;outsideWord=next;outsideId=id;}
                }
            });
        }
        std::cout<<"expanded "<<expanded<<" discovered "<<visited.size()<<" remaining "<<queue.size()
                 <<" last_depth "<<depth<<" saturated "<<saturated.size()<<" new "<<saturated.size()-original.size()<<std::endl;
        if(best)printTrace(best,witness,"best_new");
        if(outside)printTrace(outside,outsideWord,"best_noncomplementary");
        auto route=[&](int id,const char *name){
            if(id<0)return;
            std::vector<Change> steps;
            while(history[id].parent>=0){steps.push_back(history[id].move);id=history[id].parent;}
            std::cout<<name<<" "<<history[id].seedScore<<" "<<history[id].seedIndex;
            for(auto it=steps.rbegin();it!=steps.rend();++it)
                std::cout<<" "<<it->e<<","<<it->f<<","<<int(it->first)<<","<<int(it->second);
            std::cout<<std::endl;
        };
        route(bestId,"route_new");route(outsideId,"route_noncomplementary");
        return 0;
    }

    std::set<Word> combined,original;
    for(const auto &[score,batch]:seeds)for(const Word &w:batch)original.insert(w);
    int bestNovel=0;Word witness{};
    for(const auto &[score,batch]:seeds) {
        int index=0;
        for(const Word &w:batch) {
            Trace initial(w);assert(!initial.defect && initial.score()==score);
            std::set<Word> first,second;
            initial.changes([&](Change m){first.insert(initial.change(m));});
            for(const Word &v:first) {
                Trace tr(v);assert(tr.defect==1);
                tr.changes([&](Change m){
                    if(tr.newDefect(m)==0)second.insert(tr.change(m));
                });
            }
            int best=0,novel=0;
            for(const Word &v:second) {
                combined.insert(v);Trace tr(v);assert(!tr.defect);
                int x=tr.score();best=std::max(best,x);
                if(!original.count(v)){++novel;if(x>bestNovel){bestNovel=x;witness=v;}}
            }
            std::cout<<score<<" "<<++index<<" "<<first.size()<<" "<<second.size()<<" "<<novel<<" "<<best<<'\n';
        }
    }
    std::cout<<"distinct_repaired "<<combined.size()<<std::endl;
    if(bestNovel)printTrace(bestNovel,witness,"best_new");
    return 0;
}
