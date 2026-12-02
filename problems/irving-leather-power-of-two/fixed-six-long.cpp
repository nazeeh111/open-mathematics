#include "fixed-xor-graph.hpp"
using namespace fixedxor;
struct Long {
    int other, target, best=0,offBest=0; bool offMode=false; long long nodes=0, terminals=0, cap;
    std::vector<int> word;
    std::vector<Row> path,witness; std::array<Row,8> offMen{},offWomen{};
    Long(int d,int length,long long budget):other(d),target(length),cap(budget){}
    void inspectOff(int value) {
        if(!offMode || value<=offBest) return;
        std::array<Row,8> men{},women{};
        for(int i=0;i<8;++i)for(int r=0;r<8;++r)men[i][r]=i^r;
        for(int i:{0,other}) {
            int used=0,n=0,last=-1;bool inversion=false;
            for(auto &q:path)if(!(used&(1<<q[i]))) {
                used|=1<<q[i];int rank=i^q[i];inversion|=rank<last;last=rank;
                men[i][n++]=q[i];
            }
            if(!inversion)return;
            for(int w=0;w<8;++w)if(!(used&(1<<w)))men[i][n++]=w;
        }
        Row used{},lengths{};
        for(auto it=path.rbegin();it!=path.rend();++it)for(int i=0;i<8;++i){
            int w=(*it)[i];
            if(!(used[w]&(1<<i))){used[w]|=1<<i;women[w][lengths[w]++]=i;}
        }
        for(int w=0;w<8;++w)for(int i=0;i<8;++i)if(!(used[w]&(1<<i)))women[w][lengths[w]++]=i;
        bool outside=false;
        for(int i=0;i<8;++i)for(int r=0;r<8;++r)outside|=(women[men[i][r]][7-r]!=i);
        if(outside){offBest=value;offMen=men;offWomen=women;}
    }
    void search(const Row &p,const Row &ranks,int used0,int used1,int slack){
        if(++nodes>cap)return;
        if((int)word.size()>=target){
            Bound counts;counts.fill(1);
            for(int moved:word){
                Bound after;for(int s=0;s<256;++s)after[s]=update(counts,s,moved);
                counts=after;
            }
            ++terminals; inspectOff(counts[255]);
            if(counts[255]>best){best=counts[255];witness=path;}
        }
        Row choices{};
        for(int i=0;i<8;++i)for(int j=0;j<8;++j)if(i!=j){
            if(i==0){if(!(used0&(1<<p[j])))choices[i]|=1<<j;}
            else if(i==other){if(!(used1&(1<<p[j])))choices[i]|=1<<j;}
            else {
                int skip=(i^p[j])-ranks[i]-1;
                if(skip>=0 && skip<=slack)choices[i]|=1<<j;
            }
        }
        Row q=p;
        auto shiftCost=[&](int i,int w){return (i==0 || i==other)?0:(i^w)-ranks[i]-1;};
        for(int root=0;root<7 && nodes<=cap;++root){
            auto extend=[&](auto &&self,int last,int moved,int charges,int length)->void{
                if(choices[last]&(1<<root)){
                    int cost=charges+shiftCost(last,p[root])+length-2;
                    if(cost<=slack){
                        bool least=true;
                        for(auto it=word.rbegin();it!=word.rend();++it){
                            if(*it&moved)break;
                            if(*it>moved){least=false;break;}
                        }
                        if(least){
                            q[last]=p[root]; Row next=q;
                            Row nextRanks; for(int k=0;k<8;++k)nextRanks[k]=k^next[k];
                            word.push_back(moved);path.push_back(next);
                            search(next,nextRanks,used0|(1<<next[0]),used1|(1<<next[other]),slack-cost);
                            path.pop_back();word.pop_back();q[last]=p[last];
                        }
                    }
                }
                if(length>=2+slack-charges || nodes>cap)return;
                int opts=choices[last]&~moved&~((2<<root)-1);
                while(opts && nodes<=cap){
                    int i=__builtin_ctz((unsigned)opts);opts&=opts-1;
                    int cost=charges+shiftCost(last,p[i]);
                    if(cost+length-1>slack)continue;
                    q[last]=p[i];
                    self(self,i,moved|(1<<i),cost,length+1);
                    q[last]=p[last];
                }
            };
            extend(extend,root,1<<root,0,1);
        }
    }
    void run(){
        Row initial{0,1,2,3,4,5,6,7};
        do{
            Row ranks;int cost=0;
            for(int i=0;i<8;++i){ranks[i]=i^initial[i]; if(i!=0 && i!=other)cost+=ranks[i];}
            if(cost>56-2*target)continue;
            path={initial};
            search(initial,ranks,1<<initial[0],1<<initial[other],56-2*target-cost);
            if(nodes>cap)break;
        }while(std::next_permutation(initial.begin(),initial.end()));
        std::cout<<"difference "<<other<<" min_events "<<target<<" complete "<<(nodes<=cap)<<" prefixes "<<nodes
                 <<" scored "<<terminals<<" max "<<best<<std::endl;
        if(offMode) {
            std::cout<<"both_inverted_path_max "<<offBest<<std::endl;
            if(offBest)for(auto &table:{offMen,offWomen}) {
                std::cout<<"rankings";for(const Row &r:table){std::cout<<' ';for(int x:r)std::cout<<x;}
                std::cout<<std::endl;
            }
        }
        if(best>268){
            std::cout<<"chronological";
            for(auto &r:witness){std::cout<<' ';for(int w:r)std::cout<<w;}
            std::cout<<std::endl;
        }
    }
};
int main(int argc,char **argv){
    Long s(argc>1?std::atoi(argv[1]):1,argc>2?std::atoi(argv[2]):27,argc>3?std::atoll(argv[3]):3000000);
    s.offMode=(argc>4 && std::string(argv[4])=="outside");
    s.run();return 0;
}
