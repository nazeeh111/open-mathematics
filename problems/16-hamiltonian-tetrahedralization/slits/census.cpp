// Exact checks for the extremal flow and the annular cut.
// Input in plantri ASCII primal rotation order or the ladders catalogue format.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Assertions are part of the checks
#endif

using namespace std;
using Mask = uint64_t;
using Triangle = array<int,3>;
Mask bit(int i) { return Mask(1) << i; }
int first(Mask v) { assert(v); return __builtin_ctzll(v); }
int sizeOf(Mask v) { return __builtin_popcountll(v); }
const int K = 32, D = 60;
struct Totals {
    long long maps=0, queries=0, turns=0, allTight=0, sufficient=0, forests=0;
    long long dominant=0, choices=0;
    void print() const {
        cout << maps << " " << queries << " " << turns << " " << allTight << " "
             << sufficient << " " << forests << " " << dominant << " " << choices << endl;
    }
};

struct Sphere {
    int n=0, d=0;
    vector<int> graph[K];
    Mask neighbors[K], border[D], sites[D], full;
    Triangle tri[D];
    int left[K][K], dual[D][D], slope[K][K], pot[K], phi[K][K];
    int root, target, sign, start, mid, lastSite;
    Mask anchored, raw, base, crossings[D], need[D];

    bool read(bool catalogue) {
        int s;
        if (!(cin >> s)) return false;
        if (!catalogue) {
            string code;
            cin >> code;
            n=s; assert(6<=n && n<=K);
            int i=0;
            for(char c:code) {
                if(c==',') { ++i; assert(i<n); }
                else { int v=c-'a'; assert(0<=v && v<n); graph[i].push_back(v); }
            }
            assert(i+1==n);
            for(i=0; i<n; i++) {
                int m=graph[i].size();
                for(int j=0; j<m; j++){
                    int u=graph[i][j], v=graph[i][(j+1)%m];
                    if (i<u && i<v) { assert(d<D); tri[d++]={i,u,v}; }
                }
            }
        } else {
            cin >> d; assert(4<=d && d<=D);
            Triangle g[D]{};
            for(int i=0; i<d; i++) for(int &v:g[i]) {
                cin >> v; assert(cin); assert(0<=v && v<d);
            }
            int side[D][D];
            for(auto &r:side) fill(begin(r),end(r),-1);
            for(int i=0; i<d; i++) for(int j:g[i]) if(side[i][j]<0) {
                int x=i,y=j;
                do {
                    assert(side[x][y]<0);
                    side[x][y]=n;
                    int a=find(g[y].begin(),g[y].end(),x)-g[y].begin();
                    assert(a<3);
                    x=y; y=g[y][(a+1)%3];
                } while(x!=i || y!=j);
                n++;
            }
            assert(6<=n && n<=K);
            for(int i=0; i<d; i++)
                for(int a=0; a<3; a++) tri[i][a]=side[i][g[i][a]];
        }
        assert(d==2*n-4);
        for(auto &r:left) fill(begin(r),end(r),-1);
        fill(begin(neighbors),end(neighbors),0);
        for(int i=0; i<d; i++){
            sites[i]=0;
            for(int a=0; a<3; a++){
                int u=tri[i][a], v=tri[i][(a+1)%3];
                assert(u!=v && left[u][v]<0);
                left[u][v]=i; sites[i]|=bit(u); neighbors[u]|=bit(v);
            }
            assert(sizeOf(sites[i])==3);
        }
        full=bit(n)-1;
        for(int i=0; i<n; i++) {
            if(!catalogue) {
                Mask m=0; for(int u:graph[i]) m|=bit(u);
                assert(m==neighbors[i] && sizeOf(m)==int(graph[i].size()));
            }
            graph[i].clear();
            for(Mask m=neighbors[i]; m; m&=m-1){
                int u=first(m);
                assert(left[u][i]>=0 && sizeOf(neighbors[i]&neighbors[u])==2);
                graph[i].push_back(u);
            }
        }
        for(int i=0; i<d; i++){
            border[i]=0;
            for(int a=0; a<3; a++){
                int x=tri[i][a], y=tri[i][(a+1)%3], j=left[y][x];
                border[i]|=bit(j); dual[i][j]=x;
            }
            assert(sizeOf(border[i])==3);
        }
        return true;
    }

    // One doubled path is the reference cochain.
    void reference(int t) {
        target=t;
        int parent[D], q[D];
        fill_n(parent,d,-1);
        int k=1; q[0]=t; parent[t]=t;
        for(int i=0; i<k; i++) for(Mask m=border[q[i]]; m; m&=m-1) {
            int j=first(m);
            if(parent[j]<0) { parent[j]=q[i]; q[k++]=j; }
        }
        assert(k==d);
        for(int i=0; i<n; i++) fill_n(phi[i],n,0);
        for(int i=root; i!=t; i=parent[i]){
            int j=parent[i], u=dual[i][j],v=dual[j][i];
            assert(left[u][v]==i);
            phi[u][v]=2; phi[v][u]=-2;
        }
    }

    Mask reverseSearch(Mask v) const {
        Mask queue=v;
        while(queue) {
            int i=first(queue); queue^=bit(i);
            for(int j:graph[i]) if(!(v&bit(j)) && slope[j][i]==1) {
                queue|=bit(j); v|=bit(j);
            }
        }
        return v;
    }

    void extremal(int b, int sg) {
        sign=sg;
        int u=tri[root][b],v=tri[root][(b+1)%3];
        start=sg==1?v:u; lastSite=sg==1?u:v; mid=tri[root][(b+2)%3];
        auto capacity=[&](int x,int y){return int((x!=u||y!=v)&&(x!=v||y!=u));};
        fill_n(pot,n,10000); pot[tri[root][0]]=0;
        for(int k=0; ; k++){
            bool changed=false;
            for(int x=0; x<n; x++) for(int y:graph[x]) {
                int bound=pot[x]+capacity(x,y)-sg*phi[x][y];
                if(pot[y]>bound){pot[y]=bound;changed=true;}
            }
            if(!changed)break;
            assert(k<n);
        }
        base=0;
        for(int x=0; x<n; x++){
            assert(abs(pot[x])<1000);
            if(pot[x]%2)base|=bit(x);
            for(int y:graph[x]){
                int w=slope[x][y]=sg*phi[x][y]+pot[y]-pot[x];
                assert(abs(w)<=capacity(x,y));
            }
        }
        int z=-1;
        for(int i=0; i<d; i++) {
            int curl=0;
            for(int a=0; a<3; a++){
                int x=tri[i][a],y=tri[i][(a+1)%3];
                curl+=slope[x][y];
                if(i==target&&!slope[x][y])z=sg==1?x:y;
            }
            assert(curl==2*sg*((i==root)-(i==target)));
        }
        assert(z>=0);
        assert(reverseSearch(bit(z))&sites[root]);
        raw=reverseSearch(sites[target]); anchored=raw|sites[root];
        for(int i=0; i<d; i++){
            if((sites[i]&anchored)==sites[i]) {
                Mask a=base&sites[i];
                assert(a && a!=sites[i]);
            }
        }
    }

    // In the residual case the component at the unmarked side has
    // exactly three sites of degree 5. Its other sites have degree 4.
    bool exceptional() const {
        Mask m=neighbors[start]&neighbors[lastSite]&~sites[root];
        assert(sizeOf(m)==1);
        int v=first(m);
        if(graph[v].size()!=5 || (anchored&m))return false;
        Mask x=m,r=0;
        while (x!=r){
            int t=first(x^r);
            r|=bit(t); x|=neighbors[t]&~anchored;
        }
        int fives=0;
        for(Mask w=x;w;w&=w-1){
            int t=first(w);
            int deg=graph[t].size(),adj=sizeOf(neighbors[t]&x);
            if(deg>5 || adj>2 || (adj==1&&deg!=5))return false;
            fives+=deg==5;
        }
        return fives==3 && sizeOf(neighbors[v]&x)==2;
    }

    bool forest() const {
        Mask q=full^anchored,seen=0;
        int edges=0,w=0;
        while(q){
            ++w;
            Mask next=q&-q;
            while(next){
                int i=first(next);next^=bit(i);q^=bit(i);
                edges+=sizeOf(neighbors[i]&(full^anchored)); seen|=bit(i);
                next|=neighbors[i]&q;
            }
        }
        assert((seen^anchored)==full);
        return edges==2*(sizeOf(seen)-w);
    }

    // Reconstruct a directed optimum from a binary partition. Check all
    // dual edges on both arcs simultaneously and integrate a new potential.
    bool witness(Mask color) {
        Mask live=0;
        for(int i=0; i<d; i++){
            Mask a=sites[i]&color;
            if(!a || a==sites[i]){
                if(border[i]&~live&(bit(i)-1)) return false;
                continue;
            }
            live|=bit(i);
            Mask out=0;
            for(Mask m=border[i]; m; m&=m-1){
                int j=first(m);
                if(((color>>dual[i][j])^(color>>dual[j][i]))&1)out|=bit(j);
            }
            crossings[i]=out;
        }
        if(!(live&bit(root)) || !(live&bit(target)))return false;
        for(int i=0; i<d; i++)need[i]=0;
        int i=root,arc=1;
        Mask seen=0;
        while(!(seen&bit(i))) {
            seen|=bit(i);
            int j=first(crossings[i]);
            if(arc==1)need[i]|=bit(j);else need[j]|=bit(i);
            crossings[j]^=bit(i);
            i=j;
            if(i==target)arc=-1;
        }
        if(live!=seen||i!=root||arc!=-1)return false;
        int dist[K], q[K]={0},k=1;
        fill_n(dist,n,10000);dist[0]=0;
        for(int j=0; j<k; j++){
            int x=q[j];
            for(int y:graph[x]){
                int a=left[x][y], b=left[y][x];
                int f=bool(need[a]&bit(b))-bool(need[b]&bit(a));
                if((anchored&bit(x))&&(anchored&bit(y))&&f*sign!=slope[x][y])return false;
                int z=dist[x]+sign*(f-phi[x][y]);
                if(dist[y]==10000){dist[y]=z;q[k++]=y;}
                else assert(dist[y]==z);
            }
        }
        assert(k==n);
        int r=tri[root][0]; bool ok=true;
        for(int x=0;x<n;x++){
            int val=dist[x]-dist[r];assert(val<=pot[x]);
            if(anchored&bit(x))ok&=val==pot[x];
        }
        return ok;
    }

    void run(bool catalogue, Totals &counts) {
        counts.maps++;
        for(root=0;root<(catalogue?d:1);root++){
            bool whole[3]={}, certified[3]={}, hasForest[3]={};
            for(int t=0; t<d; t++)if(!(sites[root]&sites[t])){
                reference(t);
                for(int a=0;a<3;a++)for(int orient:{1,-1}){
                    extremal(a,orient);
                    counts.queries++;
                    whole[a]|=anchored==full;
                    if(forest()){
                        hasForest[a]=true;
                        if(graph[mid].size()>4 || (raw&bit(mid)) || !exceptional())
                            certified[a]=true;
                    }
                    if(!catalogue){
                        Mask m=full^anchored;
                        while(true){
                            counts.choices++;
                            if(witness(base^m))break;
                            assert(m!=0);m=(m-1)&(full^anchored);
                        }
                        counts.dominant++;
                    }
                }
            }
            counts.turns+=3;
            for(int a=0;a<3;a++){
                counts.allTight+=whole[a];
                counts.sufficient+=certified[a];
                counts.forests+=hasForest[a];
            }
        }
    }
};

int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    bool catalogue=argc==2 && string(argv[1])=="catalogue";
    assert(catalogue || argc==1);
    map<int,Totals> count;
    cout << "sites maps queries turns allTight sufficient forests cycles candidates" << endl;
    while(true) {
        Sphere g;
        if(!g.read(catalogue))break;
        g.run(catalogue,count[g.n]);
    }
    for(auto &x:count){cout<<x.first<<" ";x.second.print();}
}
