#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>

using Row=std::array<int,8>;
using Mask=std::uint64_t;
using Signature=std::array<unsigned char,16>;
struct Factor { Row p, inverse; Mask edges; };

struct Partition {
    std::vector<int> atom;
    std::vector<int> unite;
    std::array<int,256> inside{}, firstCount{};
    explicit Partition(std::vector<int> blocks):atom(blocks),unite{0} {
        for (int block:atom) {
            int n=unite.size();
            for (int i=0;i<n;++i) unite.push_back(unite[i]|block);
        }
        for (int s=0;s<256;++s) {
            for (int i=0;i<(int)atom.size();++i)
                if ((s & atom[i])==atom[i]) inside[s]|=1<<i;
            firstCount[s]=1<<__builtin_popcount((unsigned)inside[s]);
        }
    }
};
std::vector<Partition> partitions;
std::map<std::vector<int>,int> partitionNumbers;

int partitionOf(const Factor &a,const Factor &b) {
    int unseen=255;
    std::vector<int> parts;
    while (unseen) {
        int m=__builtin_ctz((unsigned)unseen), block=0;
        while (!(block & (1<<m))) {
            block|=1<<m;
            m=a.inverse[b.p[m]];
        }
        assert(__builtin_popcount((unsigned)block)>=2);
        parts.push_back(block);
        unseen ^= block;
    }
    auto [it,inserted]=partitionNumbers.emplace(parts,partitions.size());
    if (inserted) partitions.emplace_back(parts);
    return it->second;
}

struct HalfCount {
    int partition;
    Signature values{};
    bool operator<(const HalfCount &other) const {
        return std::tie(partition,values)<std::tie(other.partition,other.values);
    }
    bool operator==(const HalfCount &other) const {
        return partition==other.partition && values==other.values;
    }
    int get(int s) const { return values[partitions[partition].inside[s]]; }
};

// Compute B for three layers; the final partition gives at most 16 subset states.
HalfCount transform(int i,int j,int k) {
    const Partition &a=partitions[i], &b=partitions[j], &c=partitions[k];
    HalfCount result{k,{}};
    for (int t=0;t<(int)c.unite.size();++t) {
        int allowed=b.inside[c.unite[t]], sum=0;
        for (int u=allowed;;u=(u-1)&allowed) {
            sum+=a.firstCount[b.unite[u]];
            if (!u) break;
        }
        result.values[t]=sum;
    }
    for (int bit=1;bit<(int)c.unite.size();bit*=2)
        for (int t=0;t<(int)c.unite.size();++t)
            if (t&bit) {
                int value=result.values[t]+result.values[t^bit];
                assert(value<=255);
                result.values[t]=value;
            }
    return result;
}

using Envelope=std::array<int,256>;
struct Boundary {
    std::vector<HalfCount> profiles;
    Envelope upper{};
    std::map<int,std::vector<Signature>> frontiers;

    void finalize() {
        std::sort(profiles.begin(),profiles.end());
        profiles.erase(std::unique(profiles.begin(),profiles.end()),profiles.end());
        for (const auto &pr:profiles)
            for (int s=0;s<256;++s) upper[s]=std::max(upper[s],pr.get(s));
    }
    const std::vector<Signature> &frontier(int central) {
        auto [it,inserted]=frontiers.try_emplace(central);
        auto &front=it->second;
        if (!inserted) return front;
        const auto &subsets=partitions[central].unite;
        for (const auto &profile:profiles) {
            Signature v{};
            for (int i=0;i<(int)subsets.size();++i) v[i]=profile.get(subsets[i]);
            auto dominates=[&](const Signature &x,const Signature &y) {
                for (int i=0;i<(int)subsets.size();++i) if (x[i]<y[i]) return false;
                return true;
            };
            if (std::any_of(front.begin(),front.end(),[&](const auto &x){return dominates(x,v);})) continue;
            front.erase(std::remove_if(front.begin(),front.end(),[&](const auto &x){return dominates(v,x);}),front.end());
            front.push_back(v);
        }
        return front;
    }
};

struct Side {
    std::vector<Factor> factors;
    std::vector<Boundary> ends;
    long long ordered=0;

    explicit Side(Mask graph) {
        Row p; std::iota(p.begin(),p.end(),0);
        do {
            Factor f{p,{},0};
            for (int i=0;i<8;++i) { f.inverse[p[i]]=i; f.edges|=Mask{1}<<(8*i+p[i]); }
            if ((f.edges & graph)==f.edges) factors.push_back(f);
        } while (std::next_permutation(p.begin(),p.end()));
        int n=factors.size();
        ends.resize(n);
        std::map<Mask,int> factorByEdges;
        std::vector<std::vector<int>> layers(n,std::vector<int>(n,-1)), neighbors(n);
        for (int i=0;i<n;++i) {
            factorByEdges[factors[i].edges]=i;
            for (int j=0;j<n;++j)
                if ((factors[i].edges & factors[j].edges)==0) {
                    neighbors[i].push_back(j);
                    layers[i][j]=partitionOf(factors[i],factors[j]);
                }
        }
        for (int i=0;i<n;++i)
            for (int j:neighbors[i])
                for (int k:neighbors[j]) {
                    if (layers[i][k]<0) continue;
                    auto it=factorByEdges.find(graph^factors[i].edges^factors[j].edges^factors[k].edges);
                    if (it==factorByEdges.end()) continue;
                    int l=it->second;
                    ends[l].profiles.push_back(transform(layers[i][j],layers[j][k],layers[k][l]));
                    ++ordered;
                }
        for (auto &end:ends) end.finalize();
    }
};

int main() {
    int id=0; Row graphRows;
    std::uint64_t tested=0, refined=0;
    // Start with the count of the canonical XOR profile (known feasible).
    int record=268;
    while (std::cin>>graphRows[0]) {
        Mask graph=graphRows[0];
        for (int i=1;i<8;++i) { std::cin>>graphRows[i]; graph|=Mask(graphRows[i])<<(8*i); }
        Side left(graph), right(~graph);
        int upperPeak=0, refinedPairs=0;
        for (int i=0;i<(int)left.factors.size();++i)
            for (int j=0;j<(int)right.factors.size();++j) {
                int k=partitionOf(left.factors[i],right.factors[j]);
                const auto &sets=partitions[k].unite;
                auto &a=left.ends[i], &b=right.ends[j];
                int bound=0;
                for (int s:sets) bound+=a.upper[s]*b.upper[255^s];
                upperPeak=std::max(upperPeak,bound);
                ++tested;
                if (bound<=record) continue;
                ++refined; ++refinedPairs;
                auto &leftProfiles=a.frontier(k), &rightProfiles=b.frontier(k);
                int all=sets.size()-1;
                for (const auto &x:leftProfiles) for (const auto &y:rightProfiles) {
                    int count=0;
                    for (int t=0;t<=all;++t) count+=x[t]*y[t^all];
                    record=std::max(record,count);
                }
            }
        std::cout<<++id<<" "<<left.ordered<<" "<<right.ordered<<" "<<upperPeak<<" "<<refinedPairs<<" "<<record<<std::endl;
    }
    std::cerr<<"graphs "<<id<<" endpoint_pairs "<<tested<<" refined "<<refined<<" record "<<record<<std::endl;
}
