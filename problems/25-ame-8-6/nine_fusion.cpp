// Test arbitrary linear fusion of two quhexes into one using untouched cuts.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <random>
#include <stdexcept>
#include <vector>

constexpr int roots[6]={1,3,2,6,4,5}; // primitive sixth root reduces to 3 mod 7
int M[4][9][9];
int phase[9][9][6][6];
using Row=std::array<unsigned char,144>;
using Basis=std::array<Row,144>;

int insert(Basis& basis, Row& v){
    constexpr int inverse[]={0,1,4,5,2,3,6};
    for(int i=0;i<144;++i){
        if(!v[i])continue;
        if(!basis[i][i]){
            int inv=inverse[v[i]];
            for(int j=i;j<144;++j)basis[i][j]=(v[j]*inv)%7;
            return 1;
        }
        const int mult=7-v[i];
        for(int j=i;j<144;++j)v[j]=(v[j]+mult*basis[i][j])%7;
    }
    return 0;
}

#include "nine_fusion_twirl.hpp"

int test(int d,int e,int limit,bool samples,int edge_i,int edge_j){
    std::array<Basis,9> basis{};
    std::array<int,9> ranks{};
    std::array<std::vector<FusionSample>,9> selected;
    std::mt19937 rng(1167+d*9+e);
    std::vector<int> loc;
    for(int i=0;i<9;++i)if(i!=d && i!=e)loc.push_back(i);
    for(int step=0;step<limit;++step){
        std::shuffle(loc.begin(),loc.end(),rng);
        const bool pinned=edge_i>=0 && ((edge_i==d || edge_i==e)!=(edge_j==d || edge_j==e));
        if(pinned){
            int partner=(edge_i==d || edge_i==e)?edge_j:edge_i;
            auto p=std::find(loc.begin(),loc.end(),partner);
            std::iter_swap(p,loc.begin());
        }
        std::array<int,4> u,v;
        for(int j=0;j<4;++j){u[j]=rng()%6;v[j]=rng()%6;}
        if(pinned){u[0]%=3;v[0]%=3;}
        if(u==v)continue;
        if(edge_i>=0){
            bool i_fused=edge_i==d || edge_i==e;
            bool j_fused=edge_j==d || edge_j==e;
            if(i_fused != j_fused){
                int k=i_fused?edge_j:edge_i;
                int pos=int(std::find(loc.begin(),loc.end(),k)-loc.begin());
                if(pos>=4 || u[pos]/3 || v[pos]/3)continue;
            }else if(!i_fused){
                int a0=int(std::find(loc.begin(),loc.end(),edge_i)-loc.begin());
                int a1=int(std::find(loc.begin(),loc.end(),edge_j)-loc.begin());
                if((a0<4)!=(a1<4)){
                    int pos=a0<4?a0:a1;
                    if(u[pos]/3!=v[pos]/3)continue;
                }
            }
        }
        int f=0;
        for(int site:{d,e}){
            int s=60;
            for(int k=0;k<4;++k){
                s+=M[3][site][loc[k]]*(u[k]%3-v[k]%3)
                   +M[1][loc[k]][site]*(u[k]/3-v[k]/3);
            }
            f=3*f+(s%3);
        }
        if(ranks[f]==144-int(f==0))continue;
        int cross[3][6]={};
        for(int n=0;n<3;++n)for(int z=0;z<6;++z)for(int k=0;k<4;++k)
            cross[n][z]+=phase[loc[k]][loc[n+4]][u[k]][z]-phase[loc[k]][loc[n+4]][v[k]][z];
        Row row{};
        for(int a=0;a<4;++a)for(int b=0;b<4;++b)for(int delta=0;delta<9;++delta){
            int x=3*(a/2)+delta/3, y=3*(a%2)+delta%3;
            int X=3*(b/2), Y=3*(b%2);
            int h=1002;
            for(int k=0;k<4;++k)h+=phase[d][loc[k]][x][u[k]]-phase[d][loc[k]][X][v[k]]
                                  +phase[e][loc[k]][y][u[k]]-phase[e][loc[k]][Y][v[k]];
            int val=roots[h%6];
            for(int n=0;n<3 && val;++n){
                int k=loc[n+4],sum=0;
                for(int z=0;z<6;++z)sum+=roots[(1002+cross[n][z]+phase[d][k][x][z]-phase[d][k][X][z]
                                                                   +phase[e][k][y][z]-phase[e][k][Y][z])%6];
                val=val*sum%7;
            }
            row[(4*a+b)*9+delta]=val;
        }
        if(!f){
            int tr=0; for(int a=0;a<4;++a)tr+=row[45*a];
            if(tr%7)throw std::runtime_error("bad trace");
        }
        if(samples && !ranks[f] && std::any_of(row.begin(),row.end(),[](int x){return x!=0;})){
            std::printf("S %d %d %d",d,e,f);
            for(int j=0;j<4;++j)std::printf(" %d",loc[j]);
            for(int x:u)std::printf(" %d",x);
            for(int x:v)std::printf(" %d",x);
            for(int x:row)std::printf(" %d",x);
            std::puts("");
        }
        if(insert(basis[f],row)){
            ++ranks[f];
            if(edge_i>=0)selected[f].push_back({loc,u,v});
        }
        int total=0;for(int r:ranks)total+=r;
        if(total==1295)break;
    }
    std::printf("%d %d",d,e);
    for(int r:ranks)std::printf(" %d",r);
    std::puts("");std::fflush(stdout);
    if(std::accumulate(ranks.begin(),ranks.end(),0)==1295)return 2;
    // A full opposite-sector pair (one suffices by Hermiticity), together
    // with scalar zero sector, makes the order-three translation twirl scalar.
    if(ranks[0]==143 && *std::max_element(ranks.begin()+1,ranks.end())==144)return 1;
    if(edge_i>=0 && twirl_certificate(d,e,basis,selected))return 1;
    return 0;
}
int main(int argc,char**argv){
    for(auto& matrix:M)for(auto& row:matrix)for(auto& v:row)if(!(std::cin>>v))return 1;
    for(int i=0;i<9;++i)for(int j=0;j<9;++j)for(int a=0;a<6;++a)for(int b=0;b<6;++b)
        phase[i][j][a][b]=(3*M[0][i][j]*(a/3)*(b/3)+2*(M[2][i][j]*(a/3)*(b/3)
                       +M[3][i][j]*(a%3)*(b%3)+M[1][i][j]*(a/3)*(b%3)+M[1][j][i]*(a%3)*(b/3)))%6;
    int limit=argc>1?std::atoi(argv[1]):300000;
    bool samples=argc>2 && std::string(argv[2])=="--samples";
    int i_edge=-1,j_edge=-1;
    if(argc==5 && std::string(argv[2])=="--edge"){
        i_edge=std::stoi(argv[3]);j_edge=std::stoi(argv[4]);
        if(i_edge<0 || j_edge>=9 || i_edge>=j_edge)throw std::runtime_error("invalid edge");
    }
    int full=0, excluded=0;
    for(int i=0;i<9;++i)for(int j=i+1;j<9;++j){
        int certificate=test(i,j,limit,samples,i_edge,j_edge);
        full+=certificate==2; excluded+=certificate!=0;
    }
    std::fprintf(stderr,"rank-1295: %d pairs; rank-six exclusions: %d pairs\n",full,excluded);
    return (i_edge>=0 ? excluded==36 : full==36)?0:2;
}
