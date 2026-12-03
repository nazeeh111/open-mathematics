// Exact one-site postselection constraints for pairwise sixth-root phase tensors.
#pragma once
#include <algorithm>
#include <array>
#include <cstdio>
#include <random>
#include <stdexcept>
#include <vector>

namespace nine_site {
using Row=std::array<int,36>;
const int root[6]={1,3,2,6,4,5}; // zeta_6 -> 3 in F_7
using Matrix = int[9][9];

inline std::array<int,9> projection_ranks(const Matrix& G, const Matrix& B,
                                          const Matrix& H, const Matrix& C,
                                          bool emit = false, int first = -1, int second = -1){
    int inter[9][9][6][6];
    std::array<int,9> ranks{};
    for(int i=0;i<9;++i)for(int k=0;k<9;++k)
    for(int u=0;u<6;++u)for(int v=0;v<6;++v){
        int x=u/3,y=u%3,t=v/3,z=v%3;
        inter[i][k][u][v]=(3*G[i][k]*x*t+2*(H[i][k]*x*t+C[i][k]*y*z+
                                                B[i][k]*x*z+B[k][i]*t*y))%6;
    }
    std::mt19937 rng(896);
    for(int site=0;site<9;++site){
        std::array<Row,36> pivots{};
        int rank=0;
        std::vector<int> loc;
        for(int i=0;i<9;++i)if(i!=site)loc.push_back(i);
        for(int step=0;step<300000 && rank<35;++step){
            std::shuffle(loc.begin(),loc.end(),rng);
            int u[4],v[4];
            bool off=false;
            for(int k=0;k<4;++k){
                u[k]=rng()%6;v[k]=rng()%6;off|=u[k]!=v[k];
            }
            if(!off)continue;
            if(first>=0){
                if(site==first || site==second){
                    int partner=site==first?second:first;
                    auto pos=std::find(loc.begin(),loc.end(),partner)-loc.begin();
                    // Pin the partner's binary digit to zero. The deformation
                    // then acts only on the chosen effect by a fixed unitary.
                    if(pos>=4 || u[pos]>=3 || v[pos]>=3)continue;
                }else{
                    auto i=std::find(loc.begin(),loc.end(),first)-loc.begin();
                    auto j=std::find(loc.begin(),loc.end(),second)-loc.begin();
                    // A gate on one side of the retained/exterior cut either
                    // cancels or multiplies the chosen row by a scalar.
                    if((i<4)!=(j<4)){
                        int inside=i<4?i:j;
                        if(u[inside]/3!=v[inside]/3)continue;
                    }
                }
            }
            int cross[4][6]={};
            for(int k=0;k<4;++k)for(int a=0;a<6;++a){
                // Internal phase for each row is handled separately below.
                for(int l=0;l<4;++l)cross[l][a]+=inter[loc[k]][loc[l+4]][u[k]][a]
                                                  -inter[loc[k]][loc[l+4]][v[k]][a];
            }
            Row row{};
            for(int a=0;a<6;++a)for(int b=0;b<6;++b){
                int e=60;
                for(int k=0;k<4;++k)e+=inter[site][loc[k]][a][u[k]]-inter[site][loc[k]][b][v[k]];
                int val=root[e%6];
                for(int l=0;l<4 && val;++l){
                    int sum=0;
                    for(int z=0;z<6;++z)sum+=root[(60+cross[l][z]+inter[site][loc[l+4]][a][z]-inter[site][loc[l+4]][b][z])%6];
                    val=val*sum%7;
                }
                row[6*a+b]=val;
            }
            int tr=0;for(int a=0;a<6;++a)tr+=row[7*a];
            if(tr%7)throw std::runtime_error("identity effect failed");
            for(int i=0;i<36;++i)if(row[i]){
                if(pivots[i][i]){
                    int scale=row[i];
                    for(int k=i;k<36;++k)row[k]=(row[k]+7*7-scale*pivots[i][k])%7;
                }else{
                    int inv=1;while(row[i]*inv%7!=1)++inv;
                    for(int k=i;k<36;++k)pivots[i][k]=row[k]*inv%7;
                    if(emit){
                        std::printf("%d",site);
                        for(int k=0;k<4;++k)std::printf(" %d",loc[k]);
                        for(int x:u)std::printf(" %d",x);
                        for(int x:v)std::printf(" %d",x);
                        std::puts("");
                    }
                    // Independently check the complex trace on each accepted row.
                    // With a=b, tracing over the measured site gives another
                    // single-site character sum, alongside the four exterior sums.
                    bool zero_trace = false;
                    constexpr int re[6] = {1,0,-1,-1,0,1};
                    constexpr int im[6] = {0,1,1,0,-1,-1};
                    for(int exterior=4;exterior<=8;++exterior){
                        const int k = exterior==8 ? site : loc[exterior];
                        int x=0,y=0;
                        for(int digit=0;digit<6;++digit){
                            int exponent=60;
                            for(int m=0;m<4;++m){
                                exponent+=inter[loc[m]][k][u[m]][digit]
                                          -inter[loc[m]][k][v[m]][digit];
                            }
                            x+=re[exponent%6];
                            y+=im[exponent%6];
                        }
                        zero_trace |= x==0 && y==0;
                    }
                    if(!zero_trace)throw std::runtime_error("nonzero complex trace");
                    ++rank;break;
                }
            }
        }
        if(rank!=35)throw std::runtime_error("rank certificate incomplete");
        ranks[site]=rank;
    }
    return ranks;
}
}  // namespace nine_site
