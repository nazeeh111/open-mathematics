// Independent grid projection and lag test. Compile with C++17 or later.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using V = array<int,2>;
using Grid = vector<V>;
using Row = array<int,9>;
using Pack = array<int,4>;
using Triple = array<int,3>;
using Six = array<int,6>;

static void require(bool ok){
    if(!ok){cerr<<"failed arithmetic check\n";exit(2);}
}
static int det(V a,V b){return a[0]*b[1]-a[1]*b[0];}
static V diff(V a,V b){return {a[0]-b[0],a[1]-b[1]};}
static int norm(V a){return a[0]*a[0]+a[1]*a[1]-a[0]*a[1];}
static int red(int a,int p){
    if(!p)return a;
    a%=p;
    if(a>p/2)a-=p;
    if(a<-p/2)a+=p;
    return a;
}
static int fraction(int a,int b,int p){
    if(!p){
        require(12*a%b==0);
        return 12*a/b;
    }
    for(int j=0;j<p;j++)if((a-b*j)%p==0)return j;
    require(false);return 0;
}

// Every ordered frame extends to exactly one grid in these coordinates.
static set<Grid> shapes(int p){
    set<Grid> out;
    for(int mask=1;mask<512;mask++){
        Grid S;
        for(int i=0;i<9;i++)if(mask>>i&1)S.push_back({i/3-1,i%3-1});
        Grid best;
        for(V a:S)for(V b:S)for(V c:S){
            V u=diff(b,a),v=diff(c,a);
            int d=det(u,v);
            if(!red(d,p))continue;
            Grid g;
            for(V t:S)if(t!=a && t!=b && t!=c){
                V w=diff(t,a);
                g.push_back({fraction(det(w,v),d,p),fraction(det(u,w),d,p)});
            }
            sort(g.begin(),g.end());
            int z=p?1:12;
            g.insert(g.begin(),{{0,0},{z,0},{0,z}});
            if(best.empty() || g<best)best=g;
        }
        if(!best.empty())out.insert(best);
    }
    return out;
}

// Group only by mutual squared distances including the origin.
// Keep every member for the later cyclic calculation.
struct Choice {
    Grid f;
    Row a{},b{},w{};
};
struct Group {
    vector<Choice> member;
};
static vector<Group> classes(const Grid& g,int p){
    vector<Group> B;
    Grid H;
    for(int i=-1;i<=1;i++)for(int j=-1;j<=1;j++)
        if(norm({i,j})<=1)H.push_back({i,j});
    map<vector<int>,int> seen;
    int n=int(g.size());
    for(V a:H)for(V b:H)for(V c:H){
        Choice t;
        for(V s:g){
            V x{};
            bool good=true;
            for(int i=0;i<2;i++){
                int k=(b[i]-a[i])*s[0]+(c[i]-a[i])*s[1];
                if(!p && k%12)good=false;
                x[i]=red(a[i]+(p?k:k/12),p);
            }
            if(!good || norm(x)>1)break;
            t.f.push_back(x);
        }
        if(int(t.f.size())!=n)continue;
        vector<int> key;
        for(int i=0;i<n;i++){
            V x=t.f[i];
            t.a[i]=x[0];t.b[i]=x[1];t.w[i]=norm(x);
            key.push_back(norm(x));
            for(int j=0;j<i;j++)key.push_back(norm(diff(x,t.f[j])));
        }
        if(!seen.count(key)){
            seen[key]=int(B.size());
            B.push_back({{}});
        }
        B[seen.at(key)].member.push_back(t);
    }
    return B;
}

static bool third(vector<Row> rows,int n,bool affine){
    if(affine)for(auto& a:rows)for(int j=n-1;j>=0;j--)a[j]-=a[0];
    // One nonzero entry and a pivot away from its row and column suffice
    // to find a nonzero minor of size three if there is one.
    for(auto a:rows)for(int i=0;i<n;i++)if(a[i]){
        for(auto& b:rows){
            int k=b[i];for(int j=0;j<n;j++)b[j]=a[i]*b[j]-k*a[j];
        }
        for(auto b:rows)for(int h=0;h<n;h++)if(b[h]){
            for(auto c:rows)for(int j=0;j<n;j++)if(c[j]*b[h]!=b[j]*c[h])return true;
            return false;
        }
        return false;
    }
    return false;
}

// For two adjacent slots, sum products with increments 1, 4 and 7
// among the nine integer coefficients. Slot two precedes slot zero
// with a carry. Equal cyclic coefficients are exactly rationality.
static V shifts(V x,V y,bool carry){
    int r[3]={x[0]*y[0]+x[1]*y[1],x[0]*y[1],x[1]*y[0]};
    if(!carry)return {r[0]-r[1],r[1]-r[2]};
    return {r[1]-r[2],r[2]-r[0]};
}

struct Job {
    Grid g;
    int p,n;
    vector<Group> B;
    Row m{};
    Six ids{};
    struct Cell{int e,v,t;};
    vector<Cell> cells;
    int moments=0,admit=0,tested=0;
    map<Triple,set<Pack>> cache;
    vector<vector<V>> totals;
    Pack edge(int i,int h,int j,int k,bool carry)const{
        auto& s=B[i].member[h].f;
        auto& t=B[j].member[k].f;
        V e{};
        for(int l=0;l<n;l++){
            V x=shifts(s[l],t[l],carry);
            for(int u=0;u<2;u++)e[u]+=x[u]*m[l];
        }
        V x=shifts(totals[i][h],totals[j][k],carry);
        return {e[0],e[1],x[0],x[1]};
    }
    const set<Pack>& collect(Triple seq){
        sort(seq.begin(),seq.end());
        if(cache.count(seq))return cache.at(seq);
        auto& r=cache[seq];
        // Do not factor out any rotation or common unit here.
        do{
            auto [i,j,k]=seq;
            int a=int(totals[i].size()),b=int(totals[j].size()),c=int(totals[k].size());
            Pack s[12][12],t[12][12],u[12][12];
            require(max({a,b,c})<=12);
            for(int x=0;x<a;x++)for(int y=0;y<b;y++)s[x][y]=edge(i,x,j,y,false);
            for(int y=0;y<b;y++)for(int z=0;z<c;z++)t[y][z]=edge(j,y,k,z,false);
            for(int z=0;z<c;z++)for(int x=0;x<a;x++)u[z][x]=edge(k,z,i,x,true);
            for(int x=0;x<a;x++)for(int y=0;y<b;y++)for(int z=0;z<c;z++){
                Pack d;
                for(int l=0;l<4;l++)d[l]=s[x][y][l]+t[y][z][l]+u[z][x][l];
                r.insert(d);
            }
        }while(next_permutation(seq.begin(),seq.end()));
        return r;
    }
    V total(const Choice& a)const{
        V z{};
        for(int i=0;i<n;i++){
            z[0]+=a.a[i]*m[i];z[1]+=a.b[i]*m[i];
        }
        return z;
    }
    bool permit(){
        for(int i:ids)if(totals[i].empty()){
            for(auto& a:B[i].member)totals[i].push_back(total(a));
        }
        for(int s=0;s<64;s+=2){
            if(bitset<6>(s).count()!=3)continue;
            Triple a,b;int x=0,y=0;
            for(int i=0;i<6;i++)if((s>>i)&1)a[x++]=ids[i];else b[y++]=ids[i];
            auto& X=collect(a);
            auto& Y=collect(b);
            for(auto w:X)if(Y.count({-w[0],-w[1],-w[2],-w[3]}))return true;
        }
        return false;
    }
    void record(){
        vector<Row> q;
        for(int i:ids){
            auto& t=B[i].member[0];
            q.push_back(t.a);q.push_back(t.b);
        }
        if(!third(q,n,p!=0))return;
        moments++;
        if(!permit())return;
        admit++;
        cout<<"hit "<<p<<" "<<n<<" m";
        for(int j=0;j<n;j++)cout<<" "<<m[j];
        cout<<" d";
        require(!p && n==3);
        array<int,3> order{0,1,2};
        sort(order.begin(),order.end(),[&](int x,int y){return m[x]<m[y];});
        require(m[order[0]]==9 && m[order[1]]==10 && m[order[2]]==18);
        int ds[3][3]{};
        for(int j=0;j<n;j++)for(int k=j+1;k<n;k++){
            int d=0;
            for(int i:ids)d+=norm(diff(B[i].member[0].f[j],B[i].member[0].f[k]));
            ds[j][k]=ds[k][j]=d;
            cout<<" "<<d;
        }
        cout<<"\n";
        auto [x,y,z]=order;
        require(ds[x][y]==8 && ds[x][z]==16 && ds[y][z]==15);
        // Any nonzero shift of 37 positions gives a closed walk.
        // Test every possible number of the three kinds of crossings.
        int cnt=0;
        for(int i=0;i<=18;i++)for(int j=0;j<=18-i;j++)for(int k=0;k<=20-i;k++){
            if(((i+j)|(i+k)|(j+k))%2 || j+k>36)continue;
            if(8*i+16*j+15*k!=334)continue;
            cnt++;
            require(i==0 && j==4 && k==18);
        }
        require(cnt==1);
    }
    void select(int j,int l,int e,int v){
        if(e>37*(6-j) || e<0 || v<0)return;
        if(j==6){if(!v)record();return;}
        for(int h=l;h<int(cells.size());h++){
            auto r=cells[h];
            if(r.v*(6-j)>v)break;
            ids[j]=r.t;
            select(j+1,h,e-r.e,v-r.v);
        }
    }
    void count(int h,int r){
        if(h<n-1){
            for(int x=1;x<=r-(n-1-h);x++){
                m[h]=x;
                count(h+1,r-x);
            }
            return;
        }
        m[h]=r;
        cells.clear();
        for(int i=0;i<int(B.size());i++){
            auto& a=B[i].member[0];
            int v=norm(total(a));
            if(v>167)continue;
            int e=0;
            for(int k=0;k<n;k++)e+=m[k]*a.w[k];
            cells.push_back({e,v,i});
        }
        sort(cells.begin(),cells.end(),[](Cell a,Cell b){return a.v<b.v;});
        cache.clear();
        for(auto& row:totals)row.clear();
        select(0,0,167,167);
    }
    void run(Grid G,int mod){
        g=G;n=int(g.size());p=mod;
        B=classes(g,p);
        totals.resize(B.size());
        // A nonzero constant trit would already cost > 167 at W.
        vector<Row> r;
        for(auto& group:B){
            auto& a=group.member[0];
            bool ignore=false;
            for(int s=0;s<3;s++){
                auto f=[&](int i){return s==0?a.a[i]:s==1?a.b[i]:a.a[i]-a.b[i];};
                bool same=f(0)!=0;
                for(int i=1;i<n;i++)if(f(i)!=f(0))same=false;
                if(same)ignore=true;
            }
            if(!ignore){r.push_back(a.a);r.push_back(a.b);}
        }
        if(!third(r,n,p!=0))return;
        tested=1;
        count(0,37);
        cout<<"shape "<<p<<" "<<n<<" maps "<<B.size()<<" totals "<<moments<<" "<<admit<<" extra";
        for(int i=3;i<n;i++)cout<<" ("<<g[i][0]<<","<<g[i][1]<<")";
        cout<<endl;
    }
};
int main(){
    for(int p:{0,5,7,11,13}){
        auto gs=shapes(p);
        cout<<"field "<<p<<" "<<gs.size()<<endl;
        int shapes_tested=0,base=0,passed=0;
        for(auto& g:gs){
            Job v;
            v.run(g,p);
            base+=v.moments;passed+=v.admit;
            shapes_tested+=v.tested;
        }
        require(gs.size()==(p==5?39u:p==7?45u:47u));
        require(shapes_tested==(!p?9:p==5?6:p==7?1:0));
        require(base==(!p?72:p==5?686:p==7?8:0));
        require(passed==(!p?6:0));
    }
    cout<<"OK\n";
}
