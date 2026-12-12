#include <unordered_map>
#include <tuple>
// Search for a set of replacement points in a single target factor.
// Contexts are arbitrary subproducts of all the other factors.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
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
    All halo;
};
int m,n,k,steps,budget;
vector<Factor> f;
vector<Row> rows;
vector<vector<Part>> clearOf;
vector<vector<uint8_t>> typeOf;
int target, rnum;
vector<int> block;
long long cuts=0;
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
        a.pts.resize(l);
        for(int j=0;j<l;j++){
            int x;cin>>x;assert(0<=x && x<P);a.pts[j]=x;
            a.full[j]=1;
            if(mask5[x]==1)a.even.set(j);
            if(mask5[x]==2)a.odd.set(j);
            for(int y:adj[x])a.halo.set(y);
        }
    }
    cin>>n>>k;assert(n>0 && k>=3 && k<=K);rows.resize(n);
    vector<bool> used(m);
    for(auto &w:rows)for(int j=0;j<k;j++){cin>>w[j];assert(0<=w[j] && w[j]<m);used[w[j]]=true;}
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
// On deleting the target position, only the guards can obstruct a change.
// A context point in a control factor can eliminate many guards at once.
// Enumerate maximal feasible target domains, pruning dominated contexts.
using Ints=vector<int>;
using Contexts=vector<Ints>;
long long partials=0,probes=0,subcalls=0;
long long shadow=0,discarded=0;
struct Pick{
    Ints old,plus;
    int even,odd;
};
struct Candidate {
    Ints removed,added;
    Box box;
    Score value=0;
    int slot=-1;
};
Candidate champion;
struct Hash{
    size_t operator()(Ints const& z)const{
        U s=102030405;
        for(int v:z)s=s*100000007ULL+v+1;
        return s;
    }
};
struct Minimals {
    vector<Ints> data;
    void push(Ints&& cur){
        for(auto const&v:data)if(v.size()<=cur.size() && includes(cur.begin(),cur.end(),v.begin(),v.end()))return;
        for(int i=int(data.size());i-->0;)if(cur.size()<data[i].size()&&includes(data[i].begin(),data[i].end(),cur.begin(),cur.end())){
            swap(data[i],data.back());data.pop_back();
        }
        data.push_back(std::move(cur));
    }
};
vector<unordered_map<Ints,vector<Pick>,Hash>> memo;
vector<vector<short>> shortList;
int maxD=4,maxP=5000;
bool separated(int x,int y){
    for(int d=0;d<5;d++,x/=7,y/=7){int a=abs(x%7-y%7);if(a>1&&a<6)return true;}
    return false;
}
void grow_moves(const Ints &D, const Ints &allowed, size_t first, Ints &fresh,
                vector<Pick>& pairs, int &effort){
    if(--effort<0)return;
    if(fresh.size()>=D.size()&&!fresh.empty()){
        int e=0,o=0;
        for(int i:fresh){e+=mask5[i]==1;o+=mask5[i]==2;}
        for(int i:D){e-=mask5[i]==1;o-=mask5[i]==2;}
        if(fresh.size()>D.size()||e>0||o>0)pairs.push_back({D,fresh,e,o});
    }
    for(size_t i=first;i<allowed.size()&&effort>0;i++){
        if(fresh.size()+allowed.size()-i<D.size())return;
        bool ok=true;
        for(int x:fresh)if(!separated(x,allowed[i])){ok=false;break;}
        if(!ok)continue;
        fresh.push_back(allowed[i]);
        grow_moves(D,allowed,i+1,fresh,pairs,effort);
        fresh.pop_back();
    }
}
const vector<Pick>& proposals(int a,Ints&& pool){
    auto [it,added]=memo[a].try_emplace(std::move(pool));
    if(!added)return it->second;
    auto const&eligible=it->first;
    auto &picks=it->second;
    auto const&src=f[a].pts;
    unordered_map<Ints,Ints,Hash> cover;
    // Each candidate has at most maxD neighbours in the target factor.
    // Group by that exact set of neighbours, ignoring the rest of the graph.
    for(auto v:eligible){
        Ints z;
        for(int w:src)if(!separated(w,v))z.push_back(w);
        cover[z].push_back(v);
    }
    for(auto const&[D,opts]:cover){
        if(D.empty()){
            // Several orders give maximal independent subsets.
            Ints ord=opts;
            for(int mode=0;mode<4;mode++){
                if(mode==1)reverse(ord.begin(),ord.end());
                if(mode==2)stable_sort(ord.begin(),ord.end(),[](int x,int y){return mask5[x]<mask5[y];});
                if(mode==3)stable_sort(ord.begin(),ord.end(),[](int x,int y){return abs(mask5[x]-2)<abs(mask5[y]-2);});
                Ints put;int e=0,o=0;
                for(int x:ord){
                    bool ok=true;
                    for(int y:put)if(!separated(x,y)){ok=false;break;}
                    if(ok){put.push_back(x);e+=mask5[x]==1;o+=mask5[x]==2;}
                }
                sort(put.begin(),put.end());picks.push_back({{},put,e,o});
            }
            continue;
        }
        Ints choices,fresh;
        int cost=2000;
        for(int bits=1;bits<(1<<D.size());bits++){
            Ints u;
            for(int j=0;j<int(D.size());j++)if(bits>>j&1)u.push_back(D[j]);
            auto pos=cover.find(u);
            if(pos!=cover.end())choices.insert(choices.end(),pos->second.begin(),pos->second.end());
        }
        if(choices.size()>=D.size()){
            grow_moves(D,choices,0,fresh,picks,cost);
            if(cost<=0)discarded++;
        }
    }
    sort(picks.begin(),picks.end(),[](const Pick& x,const Pick& y){
        int dx=int(x.plus.size())-x.old.size(),dy=int(y.plus.size())-y.old.size();
        if(dx!=dy)return dx>dy;
        if(x.even+x.odd!=y.even+y.odd)return x.even+x.odd>y.even+y.odd;
        return tie(x.old,x.plus)<tie(y.old,y.plus);
    });
    shadow+=picks.size();return picks;
}
const Pick *edit;
void submit(const Box &cur,Score gain){
    if(gain>champion.value){
        champion={edit->old,edit->plus,cur,gain,target};
    }
}
void assess(Box box){
    int dj=int(edit->plus.size())-int(edit->old.size());
    auto&w=rows[rnum];
    Score even=1,odd=0;
    for(int i=0;i<k;i++)if(i!=target){
        Score a=(box[i]&f[w[i]].even).count(),b=(box[i]&f[w[i]].odd).count();
        Score old=even;
        even=even*a+odd*b;odd=odd*a+old*b;
    }
    if(dj>0||min(edit->even,edit->odd)>=0){
        // A net gain of at least one word offsets at most four lost
        // outside points per context in these searches.
        __int128 merit=__int128(28*dj)*bound(box)+__int128(even)*edit->odd+__int128(odd)*edit->even;
        if(merit>0)submit(box,Score(merit));
        return;
    }
    // Maximize over products of parity-homogeneous context subsets.
    Score a[2]={1,0};int flags[2]={0,0};
    for(int i=0;i<k;i++)if(i!=target){
        auto &u=f[w[i]];
        Score e=(box[i]&u.even).count(),o=(box[i]&u.odd).count();
        Score val[2];int head[2];
        for(int j=0;j<2;j++){
            bool use=a[1-j]*o>a[j]*e;
            val[j]=use?a[1-j]*o:a[j]*e;
            head[j]=flags[j^use]|(int(use)<<i);
        }
        for(int j=0;j<2;j++){a[j]=val[j];flags[j]=head[j];}
    }
    int want=edit->even>0;
    for(int j=0;j<k;j++)if(j!=target)box[j]&=(flags[want]>>j&1)?f[w[j]].odd:f[w[j]].even;
    submit(box,a[want]*max(edit->even,edit->odd));
}
Score multiple;
void release_box(Box& box,int start){
    if(++steps>budget){cuts++;return;}
    if(bound(box)*multiple<=champion.value)return;
    subcalls++;
    int choice=-1,count=k+1;
    auto &w=rows[rnum];
    for(int h=start;h<int(block.size());h++){
        int c=0;
        auto&z=rows[block[h]];
        for(int j=0;j<k;j++)if(j!=target && typeOf[w[j]][z[j]]){
            Part rem=box[j]&clearOf[w[j]][z[j]];
            if(rem==box[j]){c=-1;break;}
            c+=rem.any();
        }
        if(c==-1)continue;
        if(!c)return;
        if(c<count){count=c;choice=h;if(c==1)break;}
    }
    if(choice<0){assess(box);return;}
    swap(block[start],block[choice]);
    auto &z=rows[block[start]];
    for(int j=0;j<k&&steps<budget;j++)if(j!=target&&typeOf[w[j]][z[j]]){
        Part old=box[j];box[j]&=clearOf[w[j]][z[j]];
        if(box[j].any())release_box(box,start+1);
        box[j]=old;
    }
    swap(block[start],block[choice]);
}
void cluster(int r,int j,Ints const& guards){
    auto &w=rows[r];
    target=j;rnum=r;
    All allowed;
    allowed.set();
    Ints flex;
    for(int id:guards){
        auto &z=rows[id];
        bool loose=false;
        for(int i=0;i<k;i++)if(i!=j && typeOf[w[i]][z[i]]){loose=true;break;}
        if(loose)flex.push_back(id);
        else allowed&=~f[z[j]].halo;
    }
    int a=w[j];
    for(int x:f[a].pts)allowed.reset(x);
    if(allowed.none())return;
    // Drop control constraints which already miss the entire candidate set.
    flex.erase(remove_if(flex.begin(),flex.end(),[&](int id){return (allowed&f[rows[id][j]].halo).none();}),flex.end());
    Ints blocker;
    for(int id:flex)blocker.push_back(id);
    Contexts current{blocker};
    Box full;
    for(int i=0;i<k;i++)if(i!=j){
        auto &g=f[w[i]]; full[i]=g.full;
        vector<Part> unique{g.full};
        for(int id:flex){
            auto &mask=clearOf[w[i]][rows[id][i]];
            if(mask.none())continue;
            size_t stop=unique.size();
            for(size_t z=0;z<stop;z++){
                Part h=unique[z]&mask;
                if(h!=unique[z]&&h.any()){unique[z]^=h;unique.push_back(h);}
            }
        }
        if(unique.size()==1)continue;
        Minimals next;
        for(auto const&live:current)for(auto const&u:unique){
            Ints newest;
            for(int id:live)if((u&clearOf[w[i]][rows[id][i]]).none())newest.push_back(id);
            next.push(std::move(newest));
        }
        current=std::move(next.data);
        if(current.size()>4096){cuts++;return;}
    }
    partials+=current.size();
    if(shortList[a].empty()){
        auto &s=shortList[a];
        vector<unsigned short> z(P);
        for(int x:f[a].pts)for(int y:adj[x])z[y]++;
        for(int x=0;x<P;x++)if(z[x]<=maxD)s.push_back(x);
    }
    for(auto const&live:current){
        All domain=allowed;
        for(int id:live)domain&=~f[rows[id][j]].halo;
        if(domain.none())continue;
        Ints pool;
        for(int x:shortList[a])if(domain.test(x))pool.push_back(x);
        if(pool.empty())continue;
        auto const&picks=proposals(a,std::move(pool));
        int counter=0;
        for(auto const&move:picks){
            int delta=int(move.plus.size())-int(move.old.size());
            multiple=28*delta+max({0,move.even,move.odd});
            if(multiple*bound(full)<=champion.value)continue;
            edit=&move;
            steps=0;
            block.clear();
            for(int id:flex){
                auto const&halo=f[rows[id][j]].halo;
                for(int x:move.plus)if(halo[x]){block.push_back(id);break;}
            }
            release_box(full,0);probes++;
            if(++counter==maxP){cuts++;break;}
        }
    }
}
void show_cluster(int r){
    if(!champion.value)return;
    int j=champion.slot;
    cout<<r<<' '<<j<<' '<<champion.removed.size();
    for(int x:champion.removed)cout<<' '<<x;
    cout<<' '<<champion.added.size();for(int x:champion.added)cout<<' '<<x;
    for(int i=0;i<k;i++)if(i!=j){
        auto&pool=champion.box[i];
        cout<<' '<<pool.count();
        auto &src=f[rows[r][i]].pts;
        for(int t=0;t<int(src.size());t++)if(pool[t])cout<<' '<<src[t];
    }
    cout<<'\n';
}
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    budget=argc>=2?stoi(argv[1]):5000;
    prepare(); memo.resize(m);shortList.resize(m);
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
        champion=Candidate();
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
        for(int j=0;j<k;j++)cluster(r,j,candidate[j]);
        show_cluster(r);
        moves+=champion.value>0;
        if((r+1)%256==0 || r+1==end){
            cout.flush();
            cerr<<r+1<<"/"<<n<<" rows "<<moves<<" wins "<<guards<<" guards "<<partials<<" pools "<<probes<<" proposals "<<shadow<<" cached "<<discarded<<" skipped "<<subcalls<<" visits "<<cuts<<" cuts\n";
        }
    }
}
