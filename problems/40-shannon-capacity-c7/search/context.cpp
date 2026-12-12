// Search one side book. For a single target-slot point x, find a large
// Cartesian product of contexts in which x can safely be installed.
// Unchanged factors are not assumed to meet a blocker at every point.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using Score=unsigned __int128;
const int P=16807, K=9;
using All=bitset<P>;
using Part=bitset<384>;
using Row=array<int,K>;
using Box=array<Part,K>;
array<vector<int>,P> adj;
int mask5[P];
struct Factor {
    vector<int> pts;
    Part full, even, odd;
    All halo,possible;
    vector<int16_t> victim;
};
int m,n,k,steps,budget;
vector<Factor> f;
vector<Row> rows;
vector<vector<Part>> clearOf;
vector<vector<uint8_t>> typeOf;
struct Move {
    Score gain=0;
    int x=-1,old=-1,t=-1;
    Box box;
};
int target, add, drop, rnum;
Move best;
vector<int> block;
long long trials=0, contexts=0, searches=0, cuts=0;
int sigma(int x){
    int a=x%7,b=x/7%7,c=x/49%7,d=x/343%7,e=x/2401;
    return a+7*((9-c)%7)+49*e+343*b+2401*((9-d)%7);
}
void prepare(){
    for(int x=0;x<P;x++){
        adj[x].push_back(0); adj[x].reserve(243);
        for(int s=1;s<P;s*=7){
            int v=x/s%7, nn=int(adj[x].size());
            for(int j=0;j<nn;j++){
                int z=adj[x][j];
                adj[x][j]=z+v*s;
                adj[x].push_back(z+(v+6)%7*s);adj[x].push_back(z+(v+1)%7*s);
            }
        }
    }
    int h[P]={};
    for(int t:{1,2,2}){
        int len;cin>>len;
        while(len--){int x;cin>>x;for(int y:adj[x])h[y]|=t;}
    }
    for(int x=0;x<P;x++){mask5[x]=h[sigma(x)];assert(mask5[x]);}
    cin>>m;f.resize(m);
    for(Factor& a:f){
        int l;cin>>l;assert(0<l && l<=384);
        a.pts.resize(l); a.victim.assign(P,-1);
        for(int j=0;j<l;j++){
            int x;cin>>x;a.pts[j]=x;
            a.full[j]=1;
            if(mask5[x]==1)a.even.set(j);
            if(mask5[x]==2)a.odd.set(j);
            for(int y:adj[x]){a.halo.set(y);a.victim[y]=a.victim[y]==-1?x:-2;}
        }
        for(int x=0;x<P;x++){
            int y=a.victim[x];
            if(y==-1 || (y>=0 && mask5[x]!=3 && mask5[x]!=mask5[y]))a.possible.set(x);
        }
    }
    cin>>n>>k;assert(n>0 && k>=3 && k<=K);rows.resize(n);
    vector<bool> used(m);
    for(auto &w:rows)for(int j=0;j<k;j++){cin>>w[j];used[w[j]]=true;}
    assert(cin);
    clearOf.assign(m,vector<Part>(m));typeOf.assign(m,vector<uint8_t>(m));
    for(int i=0;i<m;i++)if(used[i])for(int j=0;j<m;j++)if(used[j]){
        auto &a=f[i];auto &b=f[j];
        Part &z=clearOf[i][j];
        for(size_t t=0;t<a.pts.size();t++)if(!b.halo[a.pts[t]])z.set(t);
        typeOf[i][j]=z==a.full?2:z.any()?1:0;
    }
}
Score bound(const Box& box){
    Score v=1;
    for(int i=0;i<k;i++)if(i!=target)v*=box[i].count();
    return v;
}
void offer(Box box){
    contexts++;
    Score gain=bound(box)*16;
    if(drop!=-1){
        Score a[2]={1,0};
        // If both points have single parity, gains and losses have opposite
        // signs. The best product is monochromatic in each control slot.
        // If the old point meets both parities, no context can lose.
        int wanted=mask5[add]==1;
        if(mask5[drop]==3){
            for(int i=0;i<k;i++)if(i!=target){
                auto &u=f[rows[rnum][i]];
                Score e=(box[i]&u.even).count(),o=(box[i]&u.odd).count();
                Score t=a[0]*e+a[1]*o;
                a[1]=a[0]*o+a[1]*e;a[0]=t;
            }
        }else{
            int path[2]={0,0};
            for(int i=0;i<k;i++)if(i!=target){
                auto &u=f[rows[rnum][i]];
                Score e=(box[i]&u.even).count(),o=(box[i]&u.odd).count();
                Score val[2];int head[2];
                for(int j=0;j<2;j++){
                    bool odd=a[1-j]*o>a[j]*e;
                    val[j]=odd?a[1-j]*o:a[j]*e;
                    head[j]=path[j^odd]|(int(odd)<<i);
                }
                for(int j=0;j<2;j++){a[j]=val[j];path[j]=head[j];}
            }
            for(int i=0;i<k;i++)if(i!=target){
                auto &u=f[rows[rnum][i]];
                box[i]&=(path[wanted]>>i&1)?u.odd:u.even;
            }
        }
        gain=a[wanted];
    }
    if(gain>best.gain)best={gain,add,drop,target,box};
}
// Branch on which slot separates the proposed rectangle from one
// remaining blocker. Every branch removes the whole forbidden projection.
void reduce(Box& box,int start){
    if(++steps>budget){cuts++;return;}
    searches++;
    if(bound(box)*(drop<0?16:1)<=best.gain)return;
    auto &w=rows[rnum];
    int choice=-1, count=k+1;
    for(int i=start;i<(int)block.size();i++){
        auto &z=rows[block[i]];
        int c=0;
        for(int j=0;j<k;j++)if(j!=target && typeOf[w[j]][z[j]]){
            const Part &good=clearOf[w[j]][z[j]];
            const Part rem=box[j]&good;
            if(rem==box[j]){c=-1;break;}
            c+=rem.any();
        }
        if(c==-1)continue;
        if(!c)return;
        if(c<count){count=c;choice=i;if(c==1)break;}
    }
    if(choice<0){offer(box);return;}
    swap(block[start],block[choice]);
    auto &z=rows[block[start]];
    for(int j=0;j<k && steps<budget;j++)if(j!=target && typeOf[w[j]][z[j]]){
        Part old=box[j];
        box[j]&=clearOf[w[j]][z[j]];
        if(box[j].any())reduce(box,start+1);
        box[j]=old;
    }
    swap(block[start],block[choice]);
}
void process(int r,int j,const vector<int>&guards){
    auto &w=rows[r];
    const Factor &a=f[w[j]];
    All eligible=a.possible;
    vector<int> flex;
    Box full,singles;
    bool onlyAdd=false;
    for(int l=0;l<k;l++)if(l!=j){
        const Factor& b=f[w[l]];
        full[l]=b.full;
        singles[l]=b.even|b.odd;
        onlyAdd|=singles[l].none();
    }
    if(onlyAdd)eligible&=~a.halo;
    if(eligible.none())return;
    for(int id:guards){
        const auto& z=rows[id];bool partial=false;
        for(int l=0;l<k;l++)if(l!=j && typeOf[w[l]][z[l]]){partial=true;break;}
        if(partial)flex.push_back(id);
        else{
            eligible&=~f[z[j]].halo;
            if(eligible.none())return;
        }
    }
    // Split the target pool only on distinct blocker signatures.
    // Points with identical signatures, kind and mask need one search.
    vector<int> types;
    for(int id:flex)types.push_back(rows[id][j]);
    sort(types.begin(),types.end());types.erase(unique(types.begin(),types.end()),types.end());
    vector<All> parts{eligible};
    for(int u:types){
        int len=parts.size();
        for(int p=0;p<len;p++){
            All in=parts[p]&f[u].halo;
            if(in!=parts[p] && in.any()){parts[p]^=in;parts.push_back(in);}
        }
    }
    rnum=r;target=j;
    for(auto &pool:parts){
        bool seen[5]={};
        for(int offset=0;offset<P;offset+=64){
            U xbits=0;
            // Skip empty runs portably by scanning only live points.
            for(int x=offset;x<min(P,offset+64);x++)if(pool[x])xbits|=U(1)<<(x-offset);
            while(xbits){
                int x=offset+countr_zero(xbits);xbits&=xbits-1;
                int y=a.victim[x];int c=y==-1?0:mask5[x]+(mask5[y]==3?2:0);
                if(seen[c])continue;
                seen[c]=true;
                add=x;drop=y;
                block.clear();
                for(int id:flex)if(f[rows[id][j]].halo[x])block.push_back(id);
                steps=0;trials++;
                reduce(y<0?full:singles,0);
            }
            if(seen[0] && onlyAdd)break;
        }
    }
}
void output(int i){
    if(!best.gain)return;
    cout<<i<<' '<<best.t<<' '<<best.x<<' '<<best.old;
    for(int j=0;j<k;j++)if(j!=best.t){
        const Factor& a=f[rows[i][j]];
        cout<<' '<<best.box[j].count();
        for(int t=0;t<(int)a.pts.size();t++)if(best.box[j][t])cout<<' '<<a.pts[t];
    }
    cout<<'\n';
}
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    budget=argc>=2?stoi(argv[1]):5000;
    prepare();
    int first=argc>=3?stoi(argv[2]):0,end=argc>=4?min(n,stoi(argv[3])):n;
    int nw=(n+63)/64;
    // For each slot and factor, store a bit set of rows meeting that factor.
    vector<vector<vector<U>>> h(k,vector<vector<U>>(m));
    for(int j=0;j<k;j++)for(auto &w:rows)if(h[j][w[j]].empty()){
        auto &line=h[j][w[j]];
        line.resize(nw);
        for(int i=0;i<n;i++)if(typeOf[w[j]][rows[i][j]]!=2)line[i/64]|=U(1)<<(i%64);
    }
    int moves=0;long long guards=0;
    for(int r=first;r<end;r++){
        best=Move();
        array<vector<int>,K> candidate;
        for(int b=0;b<nw;b++){
            U full=~U(0),one=0;
            for(int j=0;j<k;j++){
                U t=h[j][rows[r][j]][b];
                one=(one&t)|(full&~t);full&=t;
            }
            assert(full==(b==r/64?U(1)<<(r%64):0));
            while(one){
                int t=countr_zero(one),i=64*b+t;one&=one-1;
                for(int j=0;j<k;j++)if(typeOf[rows[r][j]][rows[i][j]]==2){
                    candidate[j].push_back(i);guards++;break;
                }
            }
        }
        for(int j=0;j<k;j++)process(r,j,candidate[j]);
        output(r);
        moves+=best.gain>0;
        if((r+1)%256==0 || r+1==end){
            cout.flush();
            cerr<<r+1<<"/"<<n<<" rows "<<moves<<" wins "<<guards<<" guards "<<trials<<" classes "<<searches<<" nodes "<<cuts<<" cuts\n";
        }
    }
}
