#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>

// Build with c++ -O2 -std=c++17 five_trit_arc.cpp -o /tmp/five_trit_arc
using Point = std::array<int,3>;
using Counts = std::array<long long,57>;
constexpr int order = 19683; // 3^9 Hermitian matrices
int add9(int x,int y){return (x%3+y%3)%3+3*((x/3+y/3)%3);}
int mul9(int x,int y){return (x%3*(y%3)+2*(x/3)*(y/3))%3+3*((x%3*(y/3)+x/3*(y%3))%3);}
int conj9(int x){return x%3+3*((2*(x/3))%3);}
int dot(Point x,Point y){int s=0;for(int i=0;i<3;++i)s=add9(s,mul9(x[i],y[i]));return s;}
std::vector<Point> points;
std::vector<std::vector<int>> lines;
std::vector<std::array<unsigned short,order>> plusH, minusH;
std::array<int,91> onLine{};
std::array<int,92> frequency{};
std::array<bool,order> frameTarget{};
std::array<Counts,3> total{}, admissible{};

// Nine ternary coordinates, three real diagonals and three complex off-diagonals.
std::array<int,9> hermitian(Point x){
    std::array<int,9> h{};int k=0;
    for(int i=0;i<3;++i)h[k++]=mul9(x[i],conj9(x[i]));
    for(int i=0;i<3;++i)for(int j=i+1;j<3;++j){
        int a=mul9(x[i],conj9(x[j]));h[k++]=a%3;h[k++]=a/3;
    }
    return h;
}
int pointId(Point x){return int(std::find(points.begin(),points.end(),x)-points.begin());}
bool normSolution(const std::array<int,4>& extra){
    std::array<int,16> sums{};int n=1;
    for(int id:extra){
        for(int i=0;i<n;++i){
            int a=sums[i];sums[i]=plusH[id][a];sums[n+i]=minusH[id][a];
        }
        n*=2;
    }
    return std::any_of(sums.begin(),sums.end(),[](int v){return frameTarget[v];});
}
void search(int depth,int start,int triples,bool repeats,std::array<int,4>& extra){
    if(depth==4){
        int type=frequency[91]?2:(repeats?1:0);
        ++total[type][triples];
        if(normSolution(extra)){
            if(type==1 && triples==8 && !admissible[type][triples]){
                std::cout<<"Repeated-column witness, four extras after frame:";
                for(int id:extra){Point x=points[id];std::cout<<" "<<x[0]<<x[1]<<x[2];}
                std::cout<<"\n";
            }
            ++admissible[type][triples];
        }
        return;
    }
    for(int id=start;id<92;++id){
        int delta=0;bool valid=true;
        for(int line:lines[id]){
            if(onLine[line]>=3){valid=false;break;}
            if(onLine[line]==2)++delta;
        }
        if(!valid)continue;
        for(int line:lines[id])++onLine[line];
        extra[depth]=id;++frequency[id];
        search(depth+1,id,triples+delta,repeats||frequency[id]>1,extra);
        --frequency[id];for(int line:lines[id])--onLine[line];
    }
}
int main(){
    for(int a=0;a<9;++a)for(int b=0;b<9;++b)for(int c=0;c<9;++c){
        if((a?a:(b?b:c))==1)points.push_back({a,b,c});
    }
    assert(points.size()==91);points.push_back({0,0,0});
    lines.resize(92);plusH.resize(92);minusH.resize(92);
    for(int id=0;id<92;++id){
        for(int j=0;j<91;++j)if(!dot(points[id],points[j]))lines[id].push_back(j);
        auto h=hermitian(points[id]);
        for(int v=0;v<order;++v){
            int a=v,p=1,s=0,t=0;
            for(int digit:h){s+=p*((a%3+digit)%3);t+=p*((a%3+2*digit)%3);a/=3;p*=3;}
            plusH[id][v]=s;minusH[id][v]=t;
        }
    }
    std::array<Point,8> seed{{{1,0,0},{0,1,0},{0,0,1},{5,4,2},{2,0,1},{0,3,7},{3,2,0},{3,2,1}}};
    auto hs=hermitian({0,0,0});
    for(auto column:seed){auto h=hermitian(column);for(int i=0;i<9;++i)hs[i]=(hs[i]+h[i])%3;}
    assert(std::all_of(hs.begin(),hs.end(),[](int a){return a==0;}));
    std::array<int,256> supported{};
    std::array<int,9> weights{};
    for(int a=0;a<9;++a)for(int b=0;b<9;++b)for(int c=0;c<9;++c){
        int mask=0;
        for(int j=0;j<8;++j)if(dot({a,b,c},seed[j]))mask|=1<<j;
        ++weights[__builtin_popcount(unsigned(mask))];
        for(int u=0;u<256;++u)if(!(mask&~u))++supported[u];
    }
    assert((weights==std::array<int,9>{1,0,0,0,0,40,104,312,272}));
    int rank27=0;
    for(int u=0;u<256;++u)if(__builtin_popcount(unsigned(u))==5){
        assert(supported[u]==1 || supported[u]==9);
        rank27+=supported[u]==9;
    }
    assert(rank27==5);
    std::cout<<"Seed weight multiplicities:";for(int w:weights)std::cout<<" "<<w;
    std::cout<<"\nSeed rank-27 five-site masks:";
    for(int u=0;u<256;++u)if(__builtin_popcount(unsigned(u))==5&&supported[u]==9)std::cout<<" "<<u;
    std::cout<<"\n";
    std::array<int,4> frame{pointId({1,0,0}),pointId({0,1,0}),pointId({0,0,1}),pointId({1,1,1})};
    for(int id:frame){++frequency[id];for(int j:lines[id])++onLine[j];}
    for(int signs=0;signs<16;++signs){
        int v=0;for(int i=0;i<4;++i)v=(signs&(1<<i))?plusH[frame[i]][v]:minusH[frame[i]][v];
        frameTarget[v]=true; // closed under negation
    }
    std::array<int,4> extra{};search(0,0,0,false,extra);
    for(int k=0;k<=56;++k){
        if(k>5)assert(admissible[0][k]==0);
        if(k!=8)assert(admissible[1][k]==0);
        assert(admissible[2][k]==0);
    }
    assert(admissible[0][5]==1080 && admissible[1][8]==270);
    std::cout<<"type triples configurations norm-compatible\n";
    for(int t=0;t<3;++t)for(int k=0;k<=56;++k)if(total[t][k])
        std::cout<<t<<" "<<k<<" "<<total[t][k]<<" "<<admissible[t][k]<<"\n";
}
