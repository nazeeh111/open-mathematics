// Enumerate half sets in projective space, modulo fractional linear maps and complement.
// Checkpoints are append-only hints. Final coverage is checked from the list of
// canonical masks alone. Requires a C++17 compiler and a 64-bit target.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using M=std::uint64_t;
using Perm=std::array<M,40>;
using std::vector;
constexpr M one=1;
M bit(int i){return one<<i;}
M choose(int n,int k){
    M a=1;
    for (int i=1;i<=k;i++) a=a*(n+1-i)/i;
    return a;
}
void need(bool b,const char* msg){if(!b)throw std::runtime_error(msg);}
struct Charts {
    int p,n,m;
    M flag,all,group;
    vector<Perm> map;
    vector<M> high;
    M cutoff;
    int id(int a,int b,int c)const{return (a*n+b)*n+c;}
    explicit Charts(int q):p(q),n(p+1),m(n/2),flag(bit(p)|3),all(bit(n)-1),
                           group(2*M(p-1)*p*(p+1)),map(n*n*n){
        int count=0;
        cutoff=flag|(bit(std::min(29,p))-1);
        std::array<int,40> inverse{};
        for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inverse[i]=j;
        // Enumerate fractional linear maps, store indexed by the preimages of infinity,0,1.
        for(int c=0;c<=1;c++)for(int d=(c?0:1);d<(c?p:2);d++)
        for(int a=0;a<p;a++)for(int b=0;b<p;b++){
            if ((a*d-b*c)%p==0)continue;
            int l=-1,u=-1,v=-1;
            Perm r{};
            M seen=0;
            for(int z=0;z<n;z++){
                int i=z==p?a:(a*z+b)%p, j=z==p?c:(c*z+d)%p;
                int y=j==0?p:i*inverse[j]%p;
                seen|=r[z]=bit(y);
                if(y==p)l=z;
                if(y==0)u=z;
                if(y==1)v=z;
            }
            need(seen==all && l>=0 && u>=0 && v>=0,"bad permutation");
            auto &f=map[id(l,u,v)];
            need(!f[0],"duplicate map");
            f=r;
            count++;
        }
        need(2*M(count)==group,"group size");
        high=excluded(cutoff);
    }
    // Exclude a triple as soon as one of its images would be outside the
    // current window. Every stabilizing map passes this filter when its
    // target set lies in the window. For verification use only a window
    // containing every flagged mask less than or equal to the representative.
    vector<M> excluded(M window)const{
        vector<M> data(map.size());
        for(std::size_t l=0;l<map.size();l++)for(int j=0;j<n;j++)
            if(map[l][j]&~window)data[l]|=bit(j);
        return data;
    }
    template<class F> void images(M s,F visit,const M *skip=nullptr)const{
        for(M t:{s,s^all}){
            std::array<int,20> pts{};
            int len=0;
            for(M v=t;v;v&=v-1)pts[len++]=__builtin_ctzll(v);
            for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(i!=j)
            for(int k=0;k<m;k++)if(k!=i && k!=j){
                int idx=id(pts[i],pts[j],pts[k]);
                if(skip && (t&skip[idx]))continue;
                const auto &f=map[idx];
                M image=0;
                for(int a=0;a<m;a++)image|=f[pts[a]];
                visit(image);
            }
        }
    }
    M verify_one(M s)const{
        need(s<=all && (s&flag)==flag && __builtin_popcountll(s)==m,"invalid mask");
        int stab=0;
        images(s,[&](M t){need(t>=s,"not minimal");stab+=(s==t);},(s&~cutoff)?nullptr:high.data());
        need(stab>0 && group%stab==0,"invalid stabilizer");
        return group/stab;
    }
};

int main(int argc,char **argv)try{
    need(argc==4,"usage: projective PRIME scan|check FILE");
    int p=std::stoi(argv[1]);
    need(p==5 || p==13 || p==17 || p==29 || p==37,"supported primes 5,13,17,29,37");
    Charts g(p);
    M target=choose(g.n,g.m), total=0;
    std::string op(argv[2]);
    std::unordered_map<M,M> sizes;
    {
        std::ifstream in(argv[3]);
        if(in){
            M s=0;
            while(in>>s){
                need(!sizes.count(s),"duplicate mask");
                M size=g.verify_one(s);
                total+=size;
                sizes.emplace(s,size);
            }
            need(in.eof(),"invalid checkpoint");
        }
    }
    if(op=="scan" && total<target){
        std::ofstream file(argv[3],std::ios::app);
        need(file.good(),"output file");
        // Enumerate subsets of a window of free vertices. Move the window by
        // deterministic shuffles. The final orbit count is the stopping rule.
        const int width=std::min(p-2,27);
        std::mt19937 rng(730031);
        vector<int> free;
        for(int i=2;i<p;i++)free.push_back(i);
        for(int trial=0;trial<128 && total<target;++trial){
            if(trial)std::shuffle(free.begin(),free.end(),rng);
            M window=g.flag;
            Perm pos{};
            for(int i=0;i<width;i++){
                window|=bit(free[i]);
                pos[free[i]]=bit(i);
            }
            vector<bool> seen(bit(width));
            auto skip=g.excluded(window);
            auto mark=[&](M t){
                if(t&~window)return;
                M a=0;
                if(!trial)a=(t^g.flag)>>2;
                else for(M v=t^g.flag;v;v&=v-1)a|=pos[__builtin_ctzll(v)];
                seen[a]=true;
            };
            if(!sizes.empty())for(auto [key,val]:sizes)g.images(key,mark,skip.data());
            M w=bit(g.m-3)-1;
            while(w<bit(width) && total<target){
                if(!seen[w]){
                    M s=g.flag;
                    for(M v=w;v;v&=v-1)s|=bit(free[__builtin_ctzll(v)]);
                    M best=s;int stab=0;
                    g.images(s,[&](M t){
                        if(t<best)best=t;
                        if(t==s)stab++;
                        mark(t);
                    },trial?nullptr:skip.data());
                    need(stab>0 && g.group%stab==0,"invalid discovered stabilizer");
                    need(!sizes.count(best),"collision");
                    sizes[best]=g.group/stab;
                    total+=g.group/stab;
                    file<<best<<'\n';
                    if(sizes.size()%10000==0){
                        file.flush();
                        need(file.good(),"checkpoint write");
                        std::cerr<<sizes.size()<<" orbits / "<<total<<" subsets\n";
                    }
                }
                if(!w)break;
                M u=w&-w, v=w+u;
                w=v|(((v^w)>>2)/u);
            }
            file.flush();
            need(file.good(),"checkpoint close");
            std::cerr<<"window "<<trial<<" total "<<total<<" remaining "<<target-total<<"\n";
        }
    }else need(op=="scan" || op=="check","unknown mode");
    std::cout<<p<<" "<<sizes.size()<<" orbits, mass "<<total<<" / "<<target<<"\n";
    need(total==target,"incomplete coverage");
    return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
