// Determine all relative positions suggested by two complementary half covers.
// Each actual joined disk must occur in this list. Additional planar checks
// can reduce the support of an individual position.
// Input is one component, in the cell format of allboxes.cpp.
// Output columns: a b c, successful first and second placements,
// complementary pairs, candidate contact edges and distinct poses.
#include "box_grid.hpp"
#include <cstdint>

struct Halves : Paper {
    using Bits=vector<uint64_t>;
    // Quarter turns after reflecting y if sign is negative, then dx,dy.
    using Pose=array<int,4>;
    using Triple=array<int,3>;
    map<Pose,vector<Triple>> supports;
    // East determines the local frame. The sign tells us where north lies.
    // A hit on a previously visited cell must match its entire frame.
    bool place(const Box& box,int seed,int sign,vector<int>& mapping,vector<int>& used){
        mapping[0]=seed;used[seed/4]=seed;
        for(auto [j,k,d,first]:program){
            int q=box.step(mapping[j],(4+sign*d)%4);
            if(first){
                if(used[q/4]==seed)return false;
                used[q/4]=seed;mapping[k]=q;
            }else if(mapping[k]!=q)return false;
        }
        return true;
    }
    Cell apply(Pose p,Cell v)const{
        int x=v.first,y=p[1]*v.second;
        for(int i=0;i<p[0];i++)swap(x,y),x=-x;
        return {p[2]+x,p[3]+y};
    }
    static Cell dir(int i){const Cell v[4]={{1,0},{0,1},{-1,0},{0,-1}};return v[i];}
    void census(Triple dims){
        Box box(dims);
        check(2*n==box.n,"wrong size");
        vector<int> a(n),b(n),seen(2*n,-1);
        map<Bits, vector<int>> known;
        int first=0,second=0;
        long long hits=0,contacts=0;
        set<Pose> local;
        Bits mask((2*n+63)/64);
        for(int t=0;t<8*n;t++)if(place(box,t,1,a,seen)){
            fill(mask.begin(),mask.end(),0);
            for(int v:a)mask[(v/4)/64]|=1ull<<((v/4)%64);
            known[mask].push_back(t);first++;
        }
        if(first)for(int sign:{1,-1}){
            fill(seen.begin(),seen.end(),-1);
            vector<int> lookup(2*n,-1),other(2*n,-1);
            for(int t=0;t<8*n;t++)if(place(box,t,sign,b,seen)){
                second++;
                fill(mask.begin(),mask.end(),~0ull);
                if((2*n)%64)mask.back()=(1ull<<((2*n)%64))-1;
                for(int v:b)mask[(v/4)/64]^=1ull<<((v/4)%64);
                // The other copy must cover the exact set complement.
                auto pos=known.find(mask);
                if(pos==known.end())continue;
                for(int h=0;h<n;h++)lookup[b[h]/4]=h;
                for(int q:pos->second){
                    check(place(box,q,1,a,other),"repeated seed failure");
                    for(int r:a)other[r/4]=-1;
                    hits++;
                    for(int i=0;i<n;i++)for(int d=0;d<4;d++){
                        int r=box.step(a[i],d),j=lookup[r/4];
                        if(j<0)continue;
                        // r crosses side d in the first copy's frame.
                        // b[j] gives the image of east in the second copy's
                        // own coordinates. Their relative turn and the sign
                        // determine the only possible lattice placement.
                        Pose p{(4+b[j]%4-r%4)%4,sign,0,0};
                        auto [x,y]=apply(p,tiles[j]);auto [dx,dy]=dir(d);
                        p[2]=tiles[i].first+dx-x;p[3]=tiles[i].second+dy-y;
                        local.insert(p);
                        contacts++;
                    }
                }
                for(int v:b)lookup[v/4]=-1;
            }
        }
        for(auto p:local)supports[p].push_back(dims);
        cout<<dims[0]<<" "<<dims[1]<<" "<<dims[2]<<" "<<first<<" "<<second<<" "<<hits<<" "<<contacts<<" "<<local.size()<<endl;
    }
    void result(){
        int high=0;map<int,int> hist;
        for(auto&[p,S]:supports){high=max(high,int(S.size()));hist[int(S.size())]++;}
        cout<<"Support";for(auto [m,k]:hist)cout<<" "<<m<<"x"<<k;cout<<endl;
        cout<<"Upper "<<high<<endl;
        for(auto&[p,S]:supports)if(S.size()==high){
            cout<<"Pose";for(int a:p)cout<<" "<<a;
            for(auto [a,b,c]:S)cout<<" | "<<a<<" "<<b<<" "<<c;
            cout<<endl;
        }
    }
};
int main(){
    try{
        Halves P;P.read(false);int m=P.n,shapes=0;
        for(int a=1;3*a*a<=m;a++)for(int b=a;b*(b+2*a)<=m;b++){
            if((m-a*b)%(a+b))continue;
            P.census({a,b,(m-a*b)/(a+b)});
            shapes++;
        }
        cout<<"Shapes "<<shapes<<endl;
        P.result();
    }catch(const exception&e){cerr<<"Rejected: "<<e.what()<<endl;return 1;}
}
