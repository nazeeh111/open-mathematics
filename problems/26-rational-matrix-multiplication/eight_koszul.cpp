// Exact finite-field certificates for census exceptions of a 48-term scheme.
// F3 uses primitive projective representatives only for rank-one-locus minors;
// F5 uses the original rational factors, reduced without changing term scales.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>

using Vector = std::array<int,16>;
using Factors = std::array<std::array<Vector,3>,48>;
using Matrix = std::vector<std::vector<int>>;
Factors factors3, factors5;

int rank5(Matrix matrix) {
    int rank = 0;
    if (matrix.empty()) return 0;
    int columns = int(matrix[0].size());
    const int inverse[5] = {0,1,3,2,4};
    for (int column=0; column<columns && rank<int(matrix.size()); ++column) {
        int pivot=rank;
        while (pivot<int(matrix.size()) && !matrix[pivot][column]) ++pivot;
        if (pivot==int(matrix.size())) continue;
        std::swap(matrix[rank],matrix[pivot]);
        int scale=inverse[matrix[rank][column]];
        for (int j=column;j<columns;++j) matrix[rank][j]=matrix[rank][j]*scale%5;
        for (int i=rank+1;i<int(matrix.size());++i) {
            int coefficient=matrix[i][column];
            if (!coefficient) continue;
            for (int j=column;j<columns;++j)
                matrix[i][j]=(matrix[i][j]+5-coefficient*matrix[rank][j]%5)%5;
        }
        ++rank;
    }
    return rank;
}

// Coordinate projection is injective on the selected factor span.
std::vector<int> coordinates(const std::vector<int>& subset,int axis) {
    Matrix rows;
    for(int term:subset) rows.emplace_back(factors5[term][axis].begin(),factors5[term][axis].end());
    std::vector<int> pivots;
    const int inverse[5]={0,1,3,2,4};
    int rank=0;
    for(int column=0;column<16 && rank<int(rows.size());++column) {
        int pivot=rank;
        while(pivot<int(rows.size())&&!rows[pivot][column]) ++pivot;
        if(pivot==int(rows.size())) continue;
        std::swap(rows[rank],rows[pivot]);
        int scale=inverse[rows[rank][column]];
        for(int j=column;j<16;++j) rows[rank][j]=rows[rank][j]*scale%5;
        for(int i=rank+1;i<int(rows.size());++i) {
            int coefficient=rows[i][column];
            for(int j=column;j<16;++j)
                rows[i][j]=(rows[i][j]+5-coefficient*rows[rank][j]%5)%5;
        }
        pivots.push_back(column); ++rank;
    }
    return pivots;
}

// Bit-plane F3 elimination, independently checking all 1128 exterior products.
struct Ternary {
    std::vector<std::uint64_t> one,two;
    explicit Ternary(int words):one(words),two(words){}
    void subtract(const Ternary& y) {
        for(std::size_t i=0;i<one.size();++i) {
            auto a=one[i],b=two[i],c=y.two[i],d=y.one[i];
            one[i]=(a&~(c|d))|(c&~(a|b))|(b&d);
            two[i]=(b&~(c|d))|(d&~(a|b))|(a&c);
        }
    }
    int pivot() const {
        for(int i=int(one.size())-1;i>=0;--i) {
            auto bits=one[i]|two[i];
            if(bits) return 64*i+63-__builtin_clzll(bits);
        }
        return -1;
    }
};
int exterior_rank(int axis) {
    constexpr int words=(14400+63)/64;
    std::map<int,Ternary> basis;
    for(int r=0;r<48;++r) for(int s=r+1;s<48;++s) {
        std::array<std::array<int,120>,2> wedges{};
        for(int mode=0;mode<2;++mode) {
            int q=0,a=(axis+mode+1)%3;
            for(int i=0;i<16;++i) for(int j=i+1;j<16;++j)
                wedges[mode][q++]=(factors3[r][a][i]*factors3[s][a][j]
                                  -factors3[r][a][j]*factors3[s][a][i]+9)%3;
        }
        Ternary row(words);
        for(int i=0;i<120;++i) for(int j=0;j<120;++j) {
            int value=wedges[0][i]*wedges[1][j]%3,bit=120*i+j;
            if(value==1) row.one[bit/64]|=std::uint64_t(1)<<(bit%64);
            if(value==2) row.two[bit/64]|=std::uint64_t(1)<<(bit%64);
        }
        while(true) {
            int pivot=row.pivot();
            if(pivot<0) break;
            if(row.two[pivot/64]>>(pivot%64)&1) std::swap(row.one,row.two);
            auto previous=basis.find(pivot);
            if(previous==basis.end()) {basis.emplace(pivot,std::move(row));break;}
            row.subtract(previous->second);
        }
    }
    return int(basis.size());
}

std::uint32_t random_step(std::uint32_t& state) {
    state^=state<<13;state^=state>>17;state^=state<<5;return state;
}

// u wedge - : Lambda^p(F5^m) -> Lambda^(p+1)(F5^m), m=3 or5.
int koszul(const std::vector<int>& subset,int axis,int degree,
           const std::vector<Vector>& projection,
           const std::array<std::vector<int>,3>& coords) {
    int m=int(projection.size());
    std::vector<int> domain,codomain;
    for(int mask=0;mask<(1<<m);++mask) {
        if(__builtin_popcount(unsigned(mask))==degree) domain.push_back(mask);
        if(__builtin_popcount(unsigned(mask))==degree+1) codomain.push_back(mask);
    }
    const auto& bcoords=coords[(axis+1)%3];
    const auto& ccoords=coords[(axis+2)%3];
    int rows=int(codomain.size()*ccoords.size()),columns=int(domain.size()*bcoords.size());
    Matrix matrix(rows,std::vector<int>(columns));
    for(int term:subset) {
        std::vector<int> u(m);
        for(int h=0;h<m;++h) for(int k=0;k<16;++k)
            u[h]=(u[h]+projection[h][k]*factors5[term][axis][k])%5;
        for(int column=0;column<int(domain.size());++column) for(int k=0;k<m;++k) {
            if(domain[column]>>k&1) continue;
            int mask=domain[column]|(1<<k);
            int row=int(std::find(codomain.begin(),codomain.end(),mask)-codomain.begin());
            int sign=(__builtin_popcount(unsigned(domain[column]&((1<<k)-1)))%2)?4:1;
            int scalar=u[k]*sign%5;
            if(!scalar) continue;
            for(int i=0;i<int(ccoords.size());++i) for(int j=0;j<int(bcoords.size());++j) {
                int& entry=matrix[row*ccoords.size()+i][column*bcoords.size()+j];
                entry=(entry+scalar*factors5[term][(axis+2)%3][ccoords[i]]
                       *factors5[term][(axis+1)%3][bcoords[j]])%5;
            }
        }
    }
    return rank5(matrix);
}

int main(int argc,char**argv) {
    if(argc!=4) {std::cerr<<"usage: checker census certificates survivors\n";return 1;}
    int size;
    if(!(std::cin>>size)||size<2||size>16) return 1;
    for(int r=0;r<48;++r) for(int a=0;a<3;++a) for(int i=0;i<16;++i)
        if(!(std::cin>>factors3[r][a][i]>>factors5[r][a][i])) return 1;
    std::array<int,3> locus{};
    for(int a=0;a<3;++a) {
        locus[a]=exterior_rank(a);
        std::cerr<<"Axis "<<a<<" exterior rank "<<locus[a]<<"\n";
        if(locus[a]!=1128) return 2;
    }
    std::ifstream census(argv[1]);std::ofstream certificates(argv[2]),survivors(argv[3]);
    if(!census||!certificates||!survivors) return 1;
    certificates<<"# mask method axis trial rank [projection entries; rows then coordinates]\n";
    std::map<std::string,std::uint64_t> methods;
    std::map<int,std::uint64_t> ranks;
    std::uint64_t total=0,unresolved=0;
    std::string line;
    while(std::getline(census,line)) {
        std::istringstream input(line);std::vector<int> subset;int term;
        while(input>>term) subset.push_back(term);
        if(int(subset.size())!=size || !std::is_sorted(subset.begin(),subset.end()) ||
           std::adjacent_find(subset.begin(),subset.end())!=subset.end() || subset.front()<0 || subset.back()>=48) return 3;
        std::uint64_t mask=0;for(int x:subset) mask|=std::uint64_t(1)<<x;
        std::array<std::vector<int>,3> coords;
        for(int a=0;a<3;++a) coords[a]=coordinates(subset,a);
        int axis=-1,score=0,trial=-1;std::string method;
        for(int a=0;a<3;++a) if(int(coords[a].size())>=size-1) {
            axis=a;score=int(coords[a].size());method=score>=size?"flattening":"paired-locus";break;
        }
        std::vector<Vector> witness;
        if(method.empty()) {
            std::uint32_t state=std::uint32_t(mask)^std::uint32_t(mask>>32)^0x9e3779b9u;
            if(!state) state=1;
            for(int degree=1;degree<=2 && method.empty();++degree) {
                int count=degree==1?120:60,m=degree==1?3:5,contribution=degree==1?2:6;
                for(int t=0;t<count;++t) {
                    std::vector<Vector> projection(m);
                    for(auto& row:projection) for(int& x:row) x=random_step(state)%5;
                    int a=t%3,r=koszul(subset,a,degree,projection,coords);
                    if(r>=contribution*(size-1)+1) {
                        method=degree==1?"koszul-p1":"koszul-p2";axis=a;score=r;trial=t;witness=projection;break;
                    }
                }
            }
        }
        if(method.empty()) {
            ++unresolved;method="unresolved";
            for(int x:subset) survivors<<x<<' ';
            survivors<<"# factor-ranks "<<coords[0].size()<<' '<<coords[1].size()<<' '<<coords[2].size()<<'\n';
        }
        ++total;++methods[method];++ranks[score];
        certificates<<mask<<' '<<method<<' '<<axis<<' '<<trial<<' '<<score;
        for(const auto& row:witness) for(int x:row) certificates<<' '<<x;
        certificates<<'\n';
    }
    std::cout<<"{\"subsets\":"<<total<<",\"unresolved\":"<<unresolved<<",\"exterior_ranks\":[1128,1128,1128],\"methods\":{";
    bool first=true;for(auto [name,count]:methods){if(!first)std::cout<<',';first=false;std::cout<<'\"'<<name<<"\":"<<count;}
    std::cout<<"},\"ranks\":{";first=true;
    for(auto [rank,count]:ranks){if(!first)std::cout<<',';first=false;std::cout<<'\"'<<rank<<"\":"<<count;}
    std::cout<<"}}\n";
    return 0; // Explicit survivors are a valid search result, never a certificate of success.
}
