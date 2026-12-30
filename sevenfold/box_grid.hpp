#pragma once
// Exact transport on the square grid of a cuboid, shared by both censuses.
// Input is a cell count followed by distinct integer x,y pairs.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using Cell=pair<int,int>;
using Row=array<int,4>;
using Vec=array<int,3>;
inline void check(bool ok,const char*s){if(!ok)throw runtime_error(s);}
inline int rotateFrame(int p,int t){return (p&~3)|((p+t)&3);}

struct Box {
    Vec side,base;
    vector<int> east;
    int n;
    int code(int a,int c,int x,int y)const {
        int j=(a+1)%3,k=(a+2)%3;
        return base[a]+(side[j]*c+x)*side[k]+y;
    }
    static Row headings(int a,int s){
        int u=(a+1)%3+1,v=(a+2)%3+1;
        return {u,s*v,-u,-s*v};
    }
    explicit Box(Vec lengths):side(lengths),n(0) {
        for(int a=0;a<3;a++){
            base[a]=n;
            n+=2*side[(a+1)%3]*side[(a+2)%3];
        }
        east.resize(4*n,-1);
        // A state is one surface square and the directed image of paper east.
        // Paper north is 90 degrees counterclockwise in the outward orientation.
        for(int a=0;a<3;a++){
            int j=(a+1)%3,k=(a+2)%3;
            for(int c=0;c<2;c++)for(int x=0;x<side[j];x++)for(int y=0;y<side[k];y++){
                Row d=headings(a,2*c-1);
                for(int e=0;e<4;e++){
                    int m=4*code(a,c,x,y)+e,z=abs(d[e])-1,s=d[e]>0?1:-1;
                    Vec p{};
                    p[a]=c*(side[a]-1);p[j]=x;p[k]=y;p[z]+=s;
                    if(p[z]>=0 && p[z]<side[z]){
                        east[m]=4*code(a,c,p[j],p[k])+e;
                    }else{
                        int l=code(z,(s+1)/2,p[(z+1)%3],p[(z+2)%3]);
                        Row next=headings(z,s);
                        int want=(1-2*c)*(a+1);
                        int f=int(find(next.begin(),next.end(),want)-next.begin());
                        check(f<4,"inconsistent normal");
                        east[m]=4*l+f;
                    }
                }
            }
        }
        for(int i=0;i<4*n;i++)
            check(east[i]>=0&&east[i]<4*n&&step(step(i,0),2)==i,"bad transport table");
    }
    int step(int p,int d)const{return rotateFrame(east[rotateFrame(p,d)],4-d);}
};

struct Paper {
    struct Edge{int from,to,dir;bool first;};
    vector<Edge> program;
    vector<Cell> tiles;
    int n;
    void read(bool requireEven){
        check(bool(cin>>n)&&n>0&&n<=2000000,"bad cell count");
        if(requireEven && n%2)throw runtime_error("odd area cannot be a box");
        set<Cell> cells;
        for(int j=0;j<n;j++){
            int x,y;
            check(bool(cin>>x>>y)&&abs((long long)x)<100000000&&abs((long long)y)<100000000,"bad coordinates");
            check(cells.emplace(x,y).second,"duplicate paper cell");
        }
        string extra;check(!(cin>>extra),"extra input");
        map<Cell,int> id;
        auto insert=[&](Cell p){
            int j=int(tiles.size());
            id.emplace(p,j);tiles.push_back(p);return j;
        };
        insert(*next(cells.begin(),n/2));
        for(int j=0;j<tiles.size();j++){
            auto [x,y]=tiles[j];
            Cell ng[4]={{x+1,y},{x,y+1},{x-1,y},{x,y-1}};
            for(int h=0;h<4;h++)if(cells.count(ng[h])){
                auto it=id.find(ng[h]);
                bool fresh=it==id.end();
                int k=fresh?insert(ng[h]):it->second;
                if(k>j)program.push_back({j,k,h,fresh});
            }
        }
        check(tiles.size()==n,"disconnected paper");
        cout<<"Root at ("<<tiles[0].first<<","<<tiles[0].second<<"), area "<<n<<", "<<program.size()<<" joined edges."<<endl;
    }
};
