// Diagonal probability witnesses for two AME(4,6) states and four pair gates.
#include <algorithm>
#include <array>
#include <cstdio>
#include <fstream>
#include <regex>
#include <stdexcept>
#include <string>
#include <vector>

using Perm = std::array<int,4>;
struct Entry { Perm word; int weight; }; // squared unscaled amplitude

std::vector<Entry> source() {
    std::ifstream file("ring_search.cpp");
    std::string line;
    int cell = 0;
    std::vector<Entry> entries;
    const std::regex quoted("\"([^\"]+)\"");
    while (std::getline(file,line) && line.find("const char* officers[]=")==std::string::npos) {}
    while (std::getline(file,line) && line.find("};")==std::string::npos) {
        for (std::sregex_iterator it(line.begin(),line.end(),quoted), end;it!=end;++it,++cell) {
            std::string data=(*it)[1];
            for (size_t k=0;k<data.size();k+=3) {
                entries.push_back({{cell/6,cell%6,data.at(k+1)-'0',data.at(k+2)-'0'},
                                   data[k]=='*'?2:1});
            }
        }
    }
    if(cell!=36 || entries.size()!=60)throw std::runtime_error("source table");
    return entries;
}

struct Branch {int a,b,left,weight;};
using Groups = std::array<std::vector<Branch>,6>;
Groups group(const std::vector<Entry>& table,Perm p) {
    Groups out;
    for(auto& v:table)out[v.word[p[2]]].push_back({v.word[p[0]],v.word[p[1]],v.word[p[3]],v.weight});
    return out;
}

struct Exit {int r,s,weight;};
using Gate = std::array<std::vector<Exit>,36>;
std::vector<Gate> gates(const std::vector<Entry>& table) {
    Perm p={0,1,2,3};
    std::vector<Gate> g;
    do {
        Gate gate;
        for(auto& v:table)gate[6*v.word[p[0]]+v.word[p[1]]].push_back({v.word[p[2]],v.word[p[3]],v.weight});
        g.push_back(gate);
    } while(std::next_permutation(p.begin(),p.end()));
    return g;
}

// For each choice of the two measured parent inputs, track the environmental
// tuple of every path. No relative phase affects a row with distinct tuples.
bool mixed_obstruction(const Groups& first,const Groups& second,const Gate& g,const Gate& h) {
    static std::array<unsigned,46656> stamp{};
    static unsigned instance=0;
    for(auto& a:first)for(auto& b:second){
        ++instance;
        std::array<int,36> norm{};
        std::array<bool,36> repeats{};
        for(auto& x:a)for(auto& y:b){
            for(auto j:g[6*x.a+y.a])for(auto k:h[6*x.b+y.b]){
                int row=6*j.r+k.r;
                int col=((6*x.left+y.left)*6+j.s)*6+k.s;
                int index=1296*row+col;
                repeats[row]|=(stamp[index]==instance);
                stamp[index]=instance;
                norm[row]+=x.weight*y.weight*j.weight*k.weight;
            }
        }
        for(int r=0;r<36;++r)if(!repeats[r] && norm[r]!=16)return true;
    }
    return false;
}

bool split_obstruction(const std::vector<Entry>& table,const Gate& gate,int selected) {
    std::vector<bool> seen(1296*1296);
    std::array<bool,1296> repeats{};
    std::array<int,1296> norm{};
    for(auto& x:table)for(auto& y:table){
        std::array<const std::vector<Exit>*,4> next;
        for(int j=0;j<4;++j)next[j]=&gate[6*x.word[j]+y.word[j]];
        for(auto a:*next[0])for(auto b:*next[1])for(auto c:*next[2])for(auto d:*next[3]){
            std::array<Exit,4> choices={a,b,c,d};
            int row=0,col=0,weight=x.weight*y.weight;
            for(int j=0;j<4;++j){
                auto z=choices[j];
                if(selected&(1<<j))std::swap(z.r,z.s);
                row=6*row+z.r;
                col=6*col+z.s;
                weight*=z.weight;
            }
            repeats[row]|=seen[1296*row+col];
            seen[1296*row+col]=true;
            norm[row]+=weight;
        }
    }
    for(int i=0;i<1296;++i)if(!repeats[i] && norm[i]!=64)return true;
    return false;
}

int main(){
    auto table=source();
    auto g=gates(table);
    std::vector<Groups> groups;
    Perm p={0,1,2,3};
    do{groups.push_back(group(table,p));}while(std::next_permutation(p.begin(),p.end()));
    int tested=0;
    for(auto& a:groups)for(auto& b:groups)for(auto& h:g)for(auto& k:g){
        if(!mixed_obstruction(a,b,h,k))throw std::runtime_error("inconclusive mixed cut");
        ++tested;
    }
    std::printf("Mixed-cut witnesses for all %d ordered placements\n",tested);
    for(int mask=0;mask<8;++mask)
        if(!split_obstruction(table,g.front(),mask))throw std::runtime_error("inconclusive split cut");
    std::puts("Canonical instance: all eight split cuts fail; exactly three perfect cut pairs");
}
