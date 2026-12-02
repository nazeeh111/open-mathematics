#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using Row=std::array<int,8>;
using Schedule=std::array<Row,8>;
using Mask=std::uint64_t;
constexpr int values=9, all=(1<<values)-1;

struct Constraints {
    Row unary;
    // pair[j][i][g] is a mask of j's values when the earlier variable i is g.
    int pair[8][8][values]{};
    Constraints() {
        unary.fill(all);
        for (int j=1;j<8;++j) for (int i=0;i<j;++i)
            std::fill_n(pair[j][i],values,all);
    }
    bool prune() {
        bool changed;
        do {
            changed=false;
            for (int j=1;j<8;++j) for (int i=0;i<j;++i) {
                int permitI=0, permitJ=0;
                for (int g=0;g<values;++g) if (unary[i]&(1<<g)) {
                    int partners=pair[j][i][g]&unary[j];
                    if (partners) {permitI|=1<<g; permitJ|=partners;}
                }
                if (!permitI || !permitJ) return false;
                changed |= unary[i]!=permitI || unary[j]!=permitJ;
                unary[i]=permitI; unary[j]=permitJ;
            }
        } while (changed);
        return true;
    }
};

struct Search {
    Row missing, owner;
    std::array<Row,8> male, female;
    std::vector<Constraints> candidates;
    using Bits=std::vector<Mask>;
    Bits unary[8][values], pair[8][8][values][values];
    std::vector<int> relevant[8];
    std::array<Bits,9> level;
    Row gaps{}, winner{}, mixedWinner{}, outsideWinner{};
    long long nodes=0, leaves=0;
    int best=0, mixedBest=0, outsideBest=0, omitted, candidateCount=0;

    Search(const Schedule &schedule,int omit):missing(schedule[omit]),omitted(omit) {
        for (int i=0;i<8;++i) owner[missing[i]]=i;
        int rank=0;
        for (int t=0;t<8;++t) if (t!=omit) {
            for (int i=0;i<8;++i) {
                int w=schedule[t][i];
                male[i][w]=2*rank+1; female[w][i]=-(2*rank+1);
            }
            ++rank;
        }
        Row p; std::iota(p.begin(),p.end(),0);
        do {
            Constraints c;
            if (constraints(p,c) && c.prune()) candidates.push_back(c);
        } while (std::next_permutation(p.begin(),p.end()));
        candidateCount=candidates.size();
        int words=(candidateCount+63)/64;
        for (auto &bits:level) bits.assign(words,0);
        for (int j=0;j<8;++j) {
            for (int x=0;x<values;++x) unary[j][x].assign(words,0);
            for (int i=0;i<j;++i) for (int x=0;x<values;++x) for (int y=0;y<values;++y)
                pair[j][i][x][y].assign(words,0);
        }
        bool restricted[8][8]{};
        for (int k=0;k<candidateCount;++k) {
            const auto &c=candidates[k];
            Mask bit=Mask{1}<<(k%64); int word=k/64;
            level[0][word]|=bit;
            for (int j=0;j<8;++j) for (int y=0;y<values;++y) {
                if (c.unary[j]&(1<<y)) unary[j][y][word]|=bit;
                for (int i=0;i<j;++i) for (int x=0;x<values;++x) {
                    if (c.pair[j][i][x]&(1<<y)) pair[j][i][x][y][word]|=bit;
                    else if ((c.unary[i]&(1<<x)) && (c.unary[j]&(1<<y))) restricted[j][i]=true;
                }
            }
        }
        for (int j=0;j<8;++j) for (int i=0;i<j;++i) if (restricted[j][i]) relevant[j].push_back(i);
    }

    bool constraints(const Row &p, Constraints &c) const {
        Row inv;
        for (int i=0;i<8;++i) inv[p[i]]=i;
        for (int i=0;i<8;++i) for (int w=0;w<8;++w) {
            if (p[i]==w) continue;
            bool proposed=missing[i]==w, manAssigned=p[i]==missing[i], womanAssigned=inv[w]==owner[w];
            int a=(proposed || manAssigned) ? i : -1;
            int b=(proposed || womanAssigned) ? owner[w] : -1;
            // x is gap of i and y is gap of owner[w]; value 8 puts this edge last for both.
            auto blocks=[&](int x,int y) {
                int m1=proposed ? 2*x : male[i][w];
                int m2=manAssigned ? 2*x : male[i][p[i]];
                int f1=proposed ? (y==8 ? 16 : -2*y) : female[w][i];
                int f2=womanAssigned ? (y==8 ? 16 : -2*y) : female[w][inv[w]];
                return m1<m2 && f1<f2;
            };
            if (a<0 && b<0) {
                if (blocks(0,0)) return false;
            } else if (a<0 || b<0 || a==b) {
                int var=std::max(a,b);
                for (int g=0;g<values;++g) if (blocks(g,g)) c.unary[var]&=~(1<<g);
                if (!c.unary[var]) return false;
            } else {
                for (int x=0;x<values;++x) for (int y=0;y<values;++y) if (blocks(x,y)) {
                    if (a<b) c.pair[b][a][x]&=~(1<<y);
                    else c.pair[a][b][y]&=~(1<<x);
                }
            }
        }
        return true;
    }

    int extend(int j,int g) {
        auto &dst=level[j+1];
        for (size_t w=0;w<dst.size();++w) dst[w]=level[j][w]&unary[j][g][w];
        for (int i:relevant[j]) {
            auto &test=pair[j][i][gaps[i]][g];
            for (size_t w=0;w<dst.size();++w) dst[w]&=test[w];
        }
        gaps[j]=g;
        int count=0;
        for (Mask word:dst) count+=__builtin_popcountll(word);
        return count;
    }
    bool complementary() const {
        if (std::find(gaps.begin(),gaps.end(),8)!=gaps.end()) return false;
        for (int i=0;i<8;++i) for (int w=0;w<8;++w) if (w!=missing[i]) {
            int t=male[i][w]/2;
            if ((gaps[i]<=t)!=(gaps[owner[w]]<=t)) return false;
        }
        return true;
    }
    void branch(int j,bool translations) {
        ++nodes;
        for (int g=0;g<values;++g) {
            // XOR translations act transitively on men while preserving the canonical schedule.
            if (j>0 && translations && g<gaps[0]) continue;
            int count=extend(j,g);
            if (count<=std::min(outsideBest,mixedBest)) continue;
            if (j==7) {
                ++leaves;
                if (count>best) {best=count; winner=gaps;}
                if (count>outsideBest && !complementary()) {outsideBest=count; outsideWinner=gaps;}
                if (count>mixedBest && !std::all_of(gaps.begin()+1,gaps.end(),[&](int x){return x==gaps[0];})) {
                    mixedBest=count; mixedWinner=gaps;
                }
            }
            else branch(j+1,translations);
        }
    }
    void run(bool translations) {
        for (int j=0;j<8;++j) best=extend(j,omitted);
        winner=gaps;
        branch(0,translations);
        std::cout<<omitted<<" "<<candidateCount<<" "<<nodes<<" "<<leaves<<" "<<best<<" ";
        for(int g:winner) std::cout<<g;
        std::cout<<" "<<mixedBest<<" ";
        for(int g:mixedWinner) std::cout<<g;
        std::cout<<" "<<outsideBest<<" ";
        for(int g:outsideWinner) std::cout<<g;
        std::cout<<std::endl;
    }
};

int main(int argc,char **argv) {
    Schedule s; bool xorSeed=(argc==1);
    if (xorSeed) {
        for (int t=0;t<8;++t) for (int m=0;m<8;++m) s[t][m]=m^t;
    } else {
        std::ifstream file(argv[1]); std::string line; int t=0;
        while (std::getline(file,line)) if (line.size()==8 && std::isdigit(line[0])) {
            assert(t<8);
            for (int i=0;i<8;++i) s[t][i]=line[i]-'0';
            ++t;
        }
        assert(t==8);
    }
    for (int omit=0;omit<8;++omit) Search(s,omit).run(xorSeed);
}
