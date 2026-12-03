// Data from Kitamura, AME96/Data.lean, pinned in nine_projection.md.
#include <array>
#include <algorithm>
#include <cstdio>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
const int G[9][9] = {
{0, 1, 1, 1, 1, 1, 1, 1, 1},
{1, 0, 0, 0, 0, 1, 0, 1, 1},
{1, 0, 0, 0, 0, 1, 1, 1, 0},
{1, 0, 0, 0, 1, 0, 1, 0, 1},
{1, 0, 0, 1, 0, 0, 0, 1, 1},
{1, 1, 1, 0, 0, 0, 1, 1, 1},
{1, 0, 1, 1, 0, 1, 0, 0, 1},
{1, 1, 1, 0, 1, 1, 0, 0, 0},
{1, 1, 0, 1, 1, 1, 1, 0, 0}};
const int B[9][9] = {
{0, 0, 2, 1, 2, 1, 0, 0, 2},
{0, 0, 1, 0, 0, 1, 1, 1, 1},
{0, 2, 0, 1, 0, 1, 0, 1, 1},
{1, 0, 0, 0, 2, 1, 2, 0, 0},
{0, 0, 0, 0, 0, 0, 0, 0, 0},
{0, 0, 0, 0, 0, 0, 0, 0, 0},
{0, 0, 0, 0, 0, 0, 0, 0, 0},
{0, 0, 0, 0, 0, 0, 0, 0, 0},
{0, 0, 0, 0, 0, 0, 0, 0, 0}};
const int H[9][9] = {
{0, 2, 1, 0, 0, 0, 0, 0, 0},
{2, 0, 0, 1, 0, 0, 0, 0, 0},
{1, 0, 0, 1, 0, 0, 0, 0, 0},
{0, 1, 1, 0, 0, 0, 0, 0, 0},
{0, 0, 0, 0, 0, 0, 0, 0, 0},
{0, 0, 0, 0, 0, 0, 0, 0, 0},
{0, 0, 0, 0, 0, 0, 0, 0, 0},
{0, 0, 0, 0, 0, 0, 0, 0, 0},
{0, 0, 0, 0, 0, 0, 0, 0, 0}};
const int C[9][9] = {
{0, 2, 0, 0, 0, 2, 1, 2, 1},
{2, 0, 0, 2, 1, 2, 0, 1, 0},
{0, 0, 0, 0, 1, 2, 0, 1, 1},
{0, 2, 0, 0, 0, 1, 0, 1, 1},
{0, 1, 1, 0, 0, 1, 2, 2, 1},
{2, 2, 2, 1, 1, 0, 1, 2, 1},
{1, 0, 0, 0, 2, 1, 0, 1, 1},
{2, 1, 1, 1, 2, 2, 1, 0, 1},
{1, 0, 1, 1, 1, 1, 1, 1, 0}};
using Row=std::array<int,36>;
const int root[6]={1,3,2,6,4,5}; // zeta_6 -> 3 in F_7
int inter[9][9][6][6];
int main(int argc,char** argv){
    const bool emit=argc==2 && std::string(argv[1])=="--rows";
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
                    ++rank;break;
                }
            }
        }
        if(rank!=35)throw std::runtime_error("rank certificate incomplete");
        if(!emit)std::printf("site %d: rank %d\n",site,rank);
    }
}
