// Bounded forward echelon scan of descending sparse GF(4) vectors.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Row = std::vector<std::uint32_t>;
const unsigned mul[4][4]={{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
constexpr std::size_t MaxCapacityBytes=128u*1024u*1024u;
constexpr std::size_t MaxWidth=16384;
constexpr unsigned MaxSeconds=120;

bool read_word(std::uint32_t &x) {
    unsigned char raw[4];
    if (!std::cin.read(reinterpret_cast<char*>(raw),4)) {
        if (std::cin.eof() && std::cin.gcount()==0) return false;
        throw std::runtime_error("truncated input");
    }
    x=std::uint32_t(raw[0])|(std::uint32_t(raw[1])<<8)|(std::uint32_t(raw[2])<<16)|(std::uint32_t(raw[3])<<24);
    return true;
}

bool read_row(Row &r,std::uint32_t columns) {
    std::uint32_t n=0;
    if(!read_word(n))return false;
    if(n>columns)throw std::runtime_error("invalid row size");
    r.clear();
    std::uint32_t previous=columns;
    for(unsigned i=0;i<n;i++){
        std::uint32_t x=0;
        if(!read_word(x) || (x>>2)>=previous || !(x&3))
            throw std::runtime_error("invalid sparse vector");
        previous=x>>2;
        r.push_back(x);
    }
    return true;
}

struct Echelon {
    std::vector<Row> piv;
    std::size_t used=0,rank=0,width=0,nnz=0;
    explicit Echelon(std::size_t n):piv(n) {}
    // Return 0 when dependent, 1 when independent, or 2 at a fill limit.
    unsigned reduce(Row row,bool insert) {
        Row tmp;
        while(!row.empty()){
            width=std::max(width,row.size());
            if(row.size()>MaxWidth)return 2;
            unsigned k=row.front()>>2, a=row.front()&3;
            const Row &other=piv[k];
            if(other.empty()){
                if(!insert)return 1;
                if(used+row.size()*sizeof(std::uint32_t)>MaxCapacityBytes)return 2;
                Row normalized;normalized.reserve(row.size());
                unsigned inverse=mul[a][a];
                for(auto x:row)normalized.push_back((x&~3u)|mul[inverse][x&3]);
                used+=normalized.capacity()*sizeof(std::uint32_t);
                nnz+=normalized.size();
                piv[k].swap(normalized);rank++;return 1;
            }
            tmp.clear();tmp.reserve(row.size()+other.size());
            std::size_t i=0,j=0;
            while(i<row.size() || j<other.size()){
                auto first=i<row.size()?row[i]>>2:0;
                auto second=j<other.size()?other[j]>>2:0;
                if(j==other.size() || (i<row.size() && first>second)){
                    tmp.push_back(row[i++]);
                } else if(i==row.size() || second>first){
                    auto x=other[j++];tmp.push_back((x&~3u)|mul[a][x&3]);
                } else {
                    unsigned b=(row[i++]&3)^mul[a][other[j++]&3];
                    if(b)tmp.push_back((first<<2)|b);
                }
            }
            row.swap(tmp);
        }
        return 0;
    }
};

int main(int argc,char**argv) try {
    std::ios::sync_with_stdio(false);
    char header[8];
    if(!std::cin.read(header,8)||std::string(header,8)!="F4ROWS01")throw std::runtime_error("invalid header");
    std::uint32_t cols=0;
    if(!read_word(cols)||cols!=314726)throw std::runtime_error("invalid block width");
    std::size_t limit=argc>1?std::stoull(argv[1]):250000;
    Row target,row;
    if(!read_row(target,cols))throw std::runtime_error("missing target");
    Echelon basis(cols);
    std::size_t n=0;
    std::string stop="input or row limit";
    auto start=std::chrono::steady_clock::now();
    while(n<limit && read_row(row,cols)){
        if(basis.reduce(row,true)==2){stop="fill limit";break;}
        ++n;
        if(n%1000==0 && !basis.reduce(target,false)){stop="target membership";break;}
        if(std::chrono::steady_clock::now()-start>=std::chrono::seconds(MaxSeconds)){stop="time limit";break;}
    }
    std::cout<<"rows "<<n<<" rank "<<basis.rank<<" stored coefficients "<<basis.nnz
       <<" max intermediate support "<<basis.width<<" stop "<<stop<<"\n";
    unsigned result=basis.reduce(target,false);
    std::cout<<"target "<<(result==0?"in sampled span":result==1?"outside sampled span":"unverified at width limit")<<"\n";
    return 0;
} catch (const std::exception&e){std::cerr<<e.what()<<"\n";return 1;}
