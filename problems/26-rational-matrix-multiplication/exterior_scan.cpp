// Projected order-one Koszul flattenings. All matrix entries live in F3.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>

struct Row {
    std::uint64_t one=0, two=0;
    Row negative() const {return {two,one};}
    Row operator+(Row y) const {
        return {(one&~(y.one|y.two))|(y.one&~(one|two))|(two&y.two),
                (two&~(y.one|y.two))|(y.two&~(one|two))|(one&y.one)};
    }
};
using Matrix=std::array<Row,48>;
using Vector=std::array<unsigned,16>;
using Term=std::array<Vector,3>;
using Bank=std::array<Matrix,48>;

int rank(Matrix matrix) {
    Matrix basis{};
    int count=0;
    for(Row row:matrix) {
        while(row.one|row.two) {
            int p=63-__builtin_clzll(row.one|row.two);
            if(row.two>>p) row=row.negative();
            if(!(basis[p].one|basis[p].two)) {
                basis[p]=row;
                ++count;
                break;
            }
            row=row+basis[p].negative();
        }
    }
    return count;
}

Bank prepare(const std::array<Term,48>& terms,int axis,std::uint32_t& state) {
    std::array<Vector,3> projection;
    for(auto& row:projection) for(auto& x:row) {
        state=1664525u*state+1013904223u;
        x=state%3;
    }
    Bank bank{};
    for(int t=0;t<48;++t) {
        unsigned a[3]={};
        for(int i=0;i<3;++i)
            for(int j=0;j<16;++j) a[i]+=projection[i][j]*terms[t][axis][j];
        const auto& u=terms[t][(axis+1)%3];
        const auto& v=terms[t][(axis+2)%3];
        const unsigned skew[3][3]={{0,2*a[2],a[1]},{a[2],0,2*a[0]},{2*a[1],a[0],0}};
        for(int i=0;i<48;++i) for(int j=0;j<48;++j) {
            auto value=skew[i/16][j/16]*v[i%16]*u[j%16]%3;
            if(value==1) bank[t][i].one |= std::uint64_t(1)<<(j%48);
            if(value==2) bank[t][i].two |= std::uint64_t(1)<<(j%48);
        }
    }
    return bank;
}

int main(int argc,char** argv) {
    if(argc!=4) return 1;
    int k=std::stoi(argv[1]),trials=std::stoi(argv[2]);
    if(k<2 || k>24 || trials<1) return 1;
    std::ifstream supports(argv[3]);
    if(!supports) return 1;
    std::array<Term,48> terms;
    for(auto& f:terms) for(auto& v:f) for(auto& x:v) if(!(std::cin>>x)||x>2) return 1;
    std::uint32_t state=79183;
    std::vector<Bank> banks;
    for(int t=0;t<trials;++t) banks.push_back(prepare(terms,t%3,state));
    std::string line;
    std::map<int,int> counts;
    while(std::getline(supports,line)) {
        std::istringstream input(line);
        std::vector<int> indices;
        int idx;
        while(input>>idx) {
            if(idx<0||idx>=48||(!indices.empty()&&idx<=indices.back())) return 2;
            indices.push_back(idx);
        }
        if(int(indices.size())!=k) return 2;
        int best=0;
        for(const auto& bank:banks) {
            Matrix matrix{};
            for(int t:indices) for(int i=0;i<48;++i) matrix[i]=matrix[i]+bank[t][i];
            best=std::max(best,rank(matrix));
            if(best>=2*k-1) break;
        }
        if(best<2*k-1) std::cout<<line<<'\n';
        ++counts[best];
    }
    for(auto [score,count]:counts) std::cerr<<score<<' '<<count<<'\n';
}
