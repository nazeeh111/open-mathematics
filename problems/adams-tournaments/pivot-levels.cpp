// Count stable attachments on each degree level for each unlabelled base.
#include "tournament_canonical.hpp"
#include <iostream>
#include <set>
#include <cstdlib>

bool uniqueLevels(const Graph& rows, int n) {
    int paths[9][9]{}, cut[512]{}, seen[10]{};
    unsigned full=(1u<<n)-1;
    auto walk=[&](auto&& self,int start,int last,unsigned free)->void {
        for(unsigned opt=rows[last]&free;opt;opt&=opt-1) {
            int next=__builtin_ctz(opt);
            ++paths[start][next];
            self(self,start,next,free^(1u<<next));
        }
    };
    for(int i=0;i<n;++i) walk(walk,i,i,full^(1u<<i));
    for(unsigned s=1;s<=full;++s) {
        int i=__builtin_ctz(s);
        unsigned rest=s&(s-1);
        cut[s]=cut[rest];
        for(int j=0;j<n;++j)
            cut[s]+=rest&(1u<<j) ? -paths[j][i] : paths[i][j];
    }
    for(unsigned s=0;s<=full;++s) {
        bool stable=true;
        for(int i=0;i<n && stable;++i) stable=cut[s]<=cut[s^(1u<<i)];
        if(stable && ++seen[pop(s)]>1) return false;
    }
    return true;
}

int main(int argc,char** argv) {
    int limit=argc==2 ? std::atoi(argv[1]) : 9;
    if(limit<1 || limit>9) return 2;
    std::vector<Graph> parents(1);
    for(int n=1;n<=limit;++n) {
        std::set<std::uint64_t> seen;
        std::vector<Graph> next;
        for(const auto& parent:parents) for(unsigned s=0;s<(1u<<(n-1));++s) {
            Graph rows=parent;
            rows[n-1]=s;
            for(int j=0;j<n-1;++j) if(!(s&(1u<<j))) rows[j]|=1u<<(n-1);
            if(!seen.insert(canonical(rows,n)).second) continue;
            if(!uniqueLevels(rows,n)) {
                std::cout<<"failure";
                for(int j=0;j<n;++j) std::cout<<' '<<rows[j];
                std::cout<<std::endl;
                return 1;
            }
            next.push_back(rows);
        }
        parents.swap(next);
        std::cout<<n<<' '<<parents.size()<<" verified"<<std::endl;
    }
}
