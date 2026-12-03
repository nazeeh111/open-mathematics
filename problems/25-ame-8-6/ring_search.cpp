// Exact all-split diagonal test for four copies of Pandya's real AME(4,6).
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <random>
#include <vector>

struct Num { int a,b; };  // a + b sqrt(2)
Num add(Num x,Num y){return {x.a+y.a,x.b+y.b};}
Num mul(Num x,Num y){return {x.a*y.a+2*x.b*y.b,x.a*y.b+x.b*y.a};}
bool equal(Num x,Num y){return x.a==y.a && x.b==y.b;}

struct Entry { std::array<int,4> digits; Num coeff; };
std::vector<Entry> source(){
    // Table 1, arXiv:2610.16673v1. Star marks the coefficient sqrt(2).
    const char* officers[]={
        "-12+21","-02+20","-01+10","*44","*55","*33",
        "-01-10","+00+54","+35+43","-15-32","-23+41","-24+52",
        "+02+20","-35+43","+00-54","-25+31","-13+42","+14+51",
        "*34","-23-41","+13+42","*50","-11+22","*05",
        "*53","+15-32","+25+31","+11+22","*04","*40",
        "*45","-14+51","+24+52","*03","*30","+12+21"
    };
    std::vector<Entry> entries;
    for(int k=0;k<36;++k){
        const std::string cell=officers[k];
        for(size_t i=0;i<cell.size();i+=3)
            entries.push_back({{k/6,k%6,cell[i+1]-'0',cell[i+2]-'0'},
                               cell[i]=='*'?Num{0,1}:Num{cell[i]=='+'?1:-1,0}});
    }
    return entries;
}

void check_local(const std::vector<Entry>& entries){
    if(entries.size()!=60) std::abort();
    for(int b=1;b<4;++b){
        std::array<int,2> rest{};
        int j=0;
        for(int i=1;i<4;++i) if(i!=b) rest[j++]=i;
        Num matrix[36][36]{};
        for(const auto& e:entries){
            const auto& d=e.digits;
            matrix[6*d[0]+d[b]][6*d[rest[0]]+d[rest[1]]]=e.coeff;
        }
        for(int r=0;r<36;++r) for(int s=0;s<36;++s){
            Num v{};
            for(int c=0;c<36;++c) v=add(v,mul(matrix[r][c],matrix[s][c]));
            if(!equal(v,{2*(r==s),0})) std::abort();
        }
    }
}

struct Edge { int next,column; Num coeff; };
using Node=std::array<std::array<std::vector<Edge>,6>,6>;
std::vector<Node> orientations(const std::vector<Entry>& entries){
    std::vector<Node> nodes;
    std::array<int,4> order={0,1,2,3};
    do{
        Node node;
        for(const auto& e:entries){
            const auto& d=e.digits;
            node[d[order[0]]][d[order[2]]].push_back({d[order[3]],d[order[1]],e.coeff});
        }
        nodes.push_back(std::move(node));
    }while(std::next_permutation(order.begin(),order.end()));
    return nodes;
}

struct Path { int col; Num coefficient; };
enum class Witness { none, phase_agnostic, real_only };
using BondMaps=std::array<std::array<int,6>,4>;
const BondMaps identity={{ {{0,1,2,3,4,5}},{{0,1,2,3,4,5}},{{0,1,2,3,4,5}},{{0,1,2,3,4,5}} }};
Witness test_row(const std::array<const Node*,4>& nodes,int row,std::vector<Path>& paths,
                 const BondMaps& bond=identity){
    paths.clear();
    std::array<int,4> d{};
    for(int i=3;i>=0;--i){d[i]=row%6;row/=6;}
    for(int start=0;start<6;++start)
        for(const auto& e0:(*nodes[0])[d[0]][start])
        for(const auto& e1:(*nodes[1])[d[1]][bond[0][e0.next]])
        for(const auto& e2:(*nodes[2])[d[2]][bond[1][e1.next]])
        for(const auto& e3:(*nodes[3])[d[3]][bond[2][e2.next]]) if(bond[3][e3.next]==start)
            paths.push_back({216*e0.column+36*e1.column+6*e2.column+e3.column,
                             mul(mul(e0.coeff,e1.coeff),mul(e2.coeff,e3.coeff))});
    std::sort(paths.begin(),paths.end(),[](const auto& a,const auto& b){return a.col<b.col;});
    Num exact{};
    int upper=0;
    bool collision=false;
    for(size_t first=0,last=0;first<paths.size();first=last){
        Num coefficient{};
        int squares=0;
        for(last=first;last<paths.size() && paths[last].col==paths[first].col;++last){
            const auto value=paths[last].coefficient;
            coefficient=add(coefficient,value);
            squares+=mul(value,value).a;
        }
        const int count=last-first;
        collision|=count>1;
        upper+=count*squares;
        exact=add(exact,mul(coefficient,coefficient));
    }
    if(upper<16 || (!collision && upper!=16)) return Witness::phase_agnostic;
    return equal(exact,{16,0}) ? Witness::none:Witness::real_only;
}
int main(int argc,char** argv){
    const auto entries=source();
    check_local(entries);
    const auto nodes=orientations(entries);
    if(argc==2){
        std::mt19937 random(25);
        std::uniform_int_distribution<int> orient(0,23);
        const int sample=std::atoi(argv[1]);
        int rejected=0,zero_rows=0;
        std::vector<Path> paths;
        for(int i=0;i<sample;++i){
            BondMaps bond=identity;
            for(auto& perm:bond) std::shuffle(perm.begin(),perm.end(),random);
            std::array<const Node*,4> local;
            for(auto& node:local) node=&nodes[orient(random)];
            for(int row=0;row<1296;++row)
                if(test_row(local,row,paths,bond)==Witness::phase_agnostic){
                    ++rejected;
                    zero_rows+=paths.empty();
                    break;
                }
        }
        std::printf("Seed 25 monomial bond samples %d, phase-independent rejections %d, empty row witnesses %d\n",
                    sample,rejected,zero_rows);
        return 0;
    }
    unsigned phase_rejected=0,sign_rejected=0,phase_survivors=0,sign_survivors=0;
    unsigned witness_rows[1296]{};
    std::vector<Path> paths;
    for(const auto& a:nodes) for(const auto& b:nodes)
    for(const auto& c:nodes) for(const auto& d:nodes){
        const std::array<const Node*,4> local={&a,&b,&c,&d};
        bool signed_failed=false,phase_failed=false;
        for(int row=0;row<1296;++row){
            const auto witness=test_row(local,row,paths);
            signed_failed|=witness!=Witness::none;
            if(witness==Witness::phase_agnostic){phase_failed=true;++witness_rows[row];break;}
        }
        phase_rejected+=phase_failed;
        sign_rejected+=signed_failed;
        phase_survivors+=!phase_failed;
        sign_survivors+=!signed_failed;
    }
    std::printf("Phase-independent diagonal rejections %u, survivors %u\n",phase_rejected,phase_survivors);
    std::printf("Signed diagonal rejections %u, survivors %u\n",sign_rejected,sign_survivors);
    for(int i=0;i<1296;++i) if(witness_rows[i]) std::printf("First witness row %d: %u\n",i,witness_rows[i]);
}
