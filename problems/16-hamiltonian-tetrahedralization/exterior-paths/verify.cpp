// Complete small-order audit, C++17. Point subsets are integer masks.
// A positive determinant is encoded by one. Reflection normalizes 0123 to +.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <sstream>
#include <limits>
#ifdef NDEBUG
#error Build without NDEBUG so every certificate is checked.
#endif
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using U = uint64_t;
using Flags = bitset<70>;
using Signs = array<char,256>;
using Type = pair<U,string>;

template<class T> int count1(T x){return int(bitset<64>(U(x)).count());}
template<class T> T low(T x){return x&-x;}
template<class T> int first(T x){assert(x);return count1(low(x)-1);}

vector<int> subsets(int s,int k){
    vector<int> z;
    for(int t=s;;t=(t-1)&s){
        if(count1(t)==k)z.push_back(t);
        if(!t)break;
    }
    reverse(z.begin(),z.end());return z;
}
vector<int> members(int s){
    vector<int> a;
    for(;s;s-=low(s))a.push_back(first(s));
    return a;
}

struct Data {
    int n,V,p;
    vector<int> triples,quads;
    array<int,256> it{},iq{};
    explicit Data(int k):n(k),V((1<<k)-1),p(1<<(k-1)),
        triples(subsets(V,3)),quads(subsets(V,4)){
        for(int i=0;i<int(triples.size());i++)it[triples[i]]=i;
        for(int i=0;i<int(quads.size());i++)iq[quads[i]]=i;
    }
    Signs decode(string const& x)const{
        Signs a{};
        assert(x.size() <= quads.size());
        for(int i=0;i<int(x.size());i++){
            assert(x[i]=='+' || x[i]=='-');
            a[quads[i]]=x[i]=='+';
        }
        return a;
    }
    U hull(Signs const& a)const{
        U H=0;
        for(int f:triples){
            int mask=0;
            for(int r=V^f;r;r-=low(r)){
                int i=low(r);
                int sign=a[f|i]^(count1(f&-i)&1);
                mask|=1<<sign;
            }
            if(mask!=3)H|=U(1)<<it[f];
        }
        return H;
    }
    Type canonical(Signs const& a)const{
        U H=hull(a);
        if(count1(H)!=2*n-4)return {};
        int adj[256]={},used=0;
        for(U r=H;r;r-=low(r)){
            int f=triples[first(r)];
            used|=f;
            for(int q=f;q;q-=low(q))adj[f^low(q)]|=low(q);
        }
        if(used!=V)return {};
        for(int b:adj)if(b && count1(b)!=2)return {};
        Type best={~U(0),""};
        // Root a face and order its vertices. The incident triangles
        // then canonically number the other vertices by adjacent triangles.
        for(U r=H;r;r-=low(r)){
            int f=triples[first(r)];
            vector<int> start=members(f);
            do{
                int original[8],image[8],seen=f,m=3;
                for(int i=0;i<3;i++){
                    original[i]=start[i];
                    image[start[i]]=i;
                }
                // Scan all assigned pairs for an edge with one
                // already numbered and one new opposite vertex.
                while(m<n){
                    int fresh=0;
                    for(int i=1;i<m && !fresh;i++)for(int j=0;j<i;j++){
                        int e=(1<<original[i])|(1<<original[j]);
                        int bits=adj[e]&~seen;
                        if(count1(bits)==1){fresh=bits;break;}
                    }
                    if(!fresh)break;
                    seen|=fresh;
                    image[first(fresh)]=m;original[m++]=first(fresh);
                }
                if(m<n)return {};
                U K=0;
                for(U s=H;s;s-=low(s)){
                    int e=0;
                    for(int t=triples[first(s)];t;t-=low(t))e|=1<<image[first(t)];
                    K|=U(1)<<it[e];
                }
                if(K>best.first)continue;
                string B;
                int base=0;
                for(int e:quads){
                    int t=0,par=0;
                    for(int h=e;h;h-=low(h)){
                        int bit=1<<original[first(h)];
                        par^=count1(t&-bit)&1;
                        t|=bit;
                    }
                    par^=a[t];
                    if(e==15)base=par^1;
                    B.push_back((par^base)?'+':'-');
                }
                if(K<best.first || B<best.second)best={K,B};
            }while(next_permutation(start.begin(),start.end()));
        }
        return best;
    }
};

struct Extension {
    Data const& g;
    set<Type>& out;
    Signs s;
    struct Test {U mask,bad;};
    array<vector<Test>,35> tests{};
    U& tried;
    Extension(Data const& D,set<Type>& T,Signs a,U& z):g(D),out(T),s(a),tried(z){}
    void forbid(U m,U bits){
        int j=0;for(U z=m>>1;z;z>>=1)++j;
        tests[j].push_back({m,bits});
    }
    void constraints(){
        int p=g.p;
        for(int F:subsets(p-1,4)){
            // All five-point circuits in convex position split 2:3.
            for(int b=0;b<16;b++){
                U mask=0,v=0;
                int nr=s[F],j=0;
                for(int z=F;z;z-=low(z)){
                    U bit=U(1)<<g.it[F^low(z)];
                    int x=(b>>j)&1;
                    mask|=bit;if(x)v|=bit;
                    nr+=x^(j&1);j++;
                }
                if(nr<2||nr>3)forbid(mask,v);
            }
        }
        for(int f:subsets(p-1,5)){
            int B=f|p;
            for(int ij:subsets(B,2)){
                auto y=members(B^ij);
                // Products [ijab][ijcd], -[ijac][ijbd], [ijad][ijbc].
                U M[3]={};int E[3]={0,1,0};
                auto factor=[&](int k,int u,int v){
                    int a=1<<y[u],b=1<<y[v],t=ij|a|b;
                    E[k]^=(count1(ij&-a)+count1(ij&-b))&1;
                    if(t&p)M[k]^=U(1)<<g.it[t^p];
                    else E[k]^=s[t];
                };
                factor(0,0,1);factor(0,2,3);factor(1,0,2);
                factor(1,1,3);factor(2,0,3);factor(2,1,2);
                U m=M[0]|M[1]|M[2];
                for(U x=m;;x=(x-1)&m){
                    int a=E[0]^(count1(M[0]&x)&1);
                    int b=E[1]^(count1(M[1]&x)&1);
                    int c=E[2]^(count1(M[2]&x)&1);
                    if(a==b&&b==c)forbid(m,x);
                    if(!x)break;
                }
            }
        }
    }
    void run(int j=0,U b=0){
        if(g.triples[j]>=g.p){
            ++tried;
            Type t=g.canonical(s);
            if(t.first)out.insert(t);
            return;
        }
        for(int i=0;i<2;i++){
            U x=b|(U(i)<<j);
            bool ok=true;
            for(auto w:tests[j])if((x&w.mask)==w.bad){ok=false;break;}
            if(!ok)continue;
            s[g.p|g.triples[j]]=i;
            run(j+1,x);
        }
    }
};

using Universe = map<pair<int,U>,vector<string>>;
Universe generate(ostream& log){
    Universe types;
    int sizes[9]={0,0,0,0,1,1,2,30,4788};
    set<Type> cases{{Data(4).hull(Data(4).decode("+")),"+"}};
    for(int n=4;n<=8;n++){
        Data g(n);
        U count=1;
        if(n>4){
            set<Type> seq;count=0;
            for(auto const& a:cases){
                Extension E(g,seq,g.decode(a.second),count);
                E.constraints();
                E.run();
            }
            swap(seq,cases);
        }
        set<U> shape;
        for(auto const& t:cases){
            assert(t==g.canonical(g.decode(t.second)));
            shape.insert(t.first);
            types[{n,t.first}].push_back(t.second);
        }
        assert(int(cases.size())==sizes[n]);
        log<<"n="<<n<<" extensions="<<count<<" types="<<cases.size()<<" hulls="<<shape.size()<<endl;
    }
    return types;
}
// Enumerate all completions by a triangular front.
// Here i indexes increasing masks of triples, j those of tetrahedra.
using Cells=vector<int>;
struct Front {
    Data const& d;
    U H;
    array<U,70> sides{};
    array<Flags,56> at{};
    array<Flags,70> compatible{};
    vector<Cells> answers;
    Cells path;
    Front(Data const& D,U hull,Signs const& s):d(D),H(hull){
        int m=d.quads.size();
        for(int j=0;j<m;j++){
            for(int f:subsets(d.quads[j],3)){
                int i=d.it[f];
                sides[j]|=U(1)<<i;at[i].set(j);
            }
            for(int k=0;k<m;k++)if(k!=j)compatible[j].set(k);
        }
        for(int c:subsets(d.V,5)){
            int plus=0,k=0;
            for(int r=c;r;r-=low(r),++k){
                if(s[c^low(r)]^(k&1))plus|=low(r);
            }
            assert(count1(plus)==2||count1(plus)==3);
            int minus=c^plus;
            Flags a,b;
            for(int i=0;i<m;i++){
                int t=d.quads[i];
                if((t&plus)==plus)a.set(i);
                if((t&minus)==minus)b.set(i);
            }
            for(int i=0;i<m;i++){
                if(a[i])compatible[i]&=~b;
                if(b[i])compatible[i]&=~a;
            }
        }
        Flags all;
        for(int i=0;i<m;i++)all.set(i);
        visit(H,all);
    }
    void visit(U boundary,Flags candidates){
        if(!boundary){
            Cells q=path;sort(q.begin(),q.end());answers.push_back(q);
            return;
        }
        U select=0;
        int smallest=99;
        for(U f=boundary;f;f-=low(f)){
            int choices=(at[first(f)]&candidates).count();
            if(!choices)return;
            if(choices<smallest){
                select=low(f);smallest=choices;
                if(smallest==1)break;
            }
        }
        int f=d.triples[first(select)];
        for(int v=d.V^f;v;v-=low(v)){
            int j=d.iq[f|low(v)];
            if(candidates[j]){
                path.push_back(j);
                visit(boundary^sides[j],candidates&compatible[j]);
                path.pop_back();
            }
        }
    }
};

// The Hamiltonian path test works directly on the augmented simple graph.
// External nodes start at vertex t. Distinct external pairs remain distinct
// vertices even when they have the same two neighbors.
using Pairing=vector<pair<int,int>>;
struct Mesh {
    int t=0;
    array<int,12> owner{};
    array<unsigned,24> adj{};
    vector<int> valid;
    Cells cells;
    Mesh(Cells const& q,Data const& g,U H):t(q.size()),cells(q){
        assert(1<=t && t<=15);
        for(int i=0;i<t;i++)for(int j=0;j<i;j++){
            if(count1(g.quads[q[i]]&g.quads[q[j]])==3){
                adj[i]|=1u<<j;adj[j]|=1u<<i;
            }
        }
        int k=0;
        for(U r=H;r;r-=low(r),++k){
            int f=g.triples[first(r)],id=-1;
            for(int i=0;i<t;i++)if((g.quads[q[i]]&f)==f){
                assert(id<0);id=i;
            }
            assert(id>=0);owner[k]=id;
        }
    }
};
struct Path {
    array<unsigned,24> G;
    array<int,24> solution{};
    int N;
    bool rec(int vertex,unsigned Uleft,int pos){
        solution[pos]=vertex;
        if(!Uleft)return true;
        unsigned choice=G[vertex]&Uleft;
        if(!choice)return false;
        if(!(Uleft&(Uleft-1))){solution[pos+1]=first(Uleft);return true;}
        // In the graph induced on the remaining vertices, every vertex
        // of degree one must be an end of the remaining suffix.
        unsigned leaves=0;
        for(unsigned u=Uleft;u;u-=low(u)){
            unsigned neighbors=G[first(u)]&Uleft;
            if(!neighbors)return false;
            if(!(neighbors&(neighbors-1)))leaves|=low(u);
        }
        if(count1(leaves)>=2){
            if(count1(leaves)>2)return false;
            choice&=leaves;
        }
        for(unsigned c=choice;c;c-=low(c))
            if(rec(first(c),Uleft^low(c),pos+1))return true;
        return false;
    }
    bool test(Mesh const& m,Pairing const& M){
        G=m.adj;N=m.t;
        for(auto [a,b]:M){
            int x=m.owner[a],y=m.owner[b];
            G[N]=(1u<<x)|(1u<<y);
            G[x]|=1u<<N;G[y]|=1u<<N;N++;
        }
        unsigned all=(1u<<N)-1,leaves=0;
        // An exterior vertex of degree two needs both its incidences
        // unless it is an endpoint. At most two incidences may be unused.
        int deficit=0;
        for(int i=0;i<N;i++){
            unsigned q=G[i];
            if(count1(q)==1)leaves|=1u<<i;
            if(i<m.t)deficit+=max(0,count1(q>>m.t)-2);
            else if(count1(q)==1)deficit++;
        }
        if(deficit>2 || count1(leaves)>2)return false;
        unsigned starts=leaves?low(leaves):all;
        // Test exterior starts first, then the ordinary starts.
        unsigned exterior=starts&~((1u<<m.t)-1);
        for(unsigned mask:{exterior,starts^exterior}){
            for(unsigned w=mask;w;w-=low(w))if(rec(first(w),all^low(w),0)){
                unsigned used=0;
                for(int i=0;i<N;i++){
                    int q=solution[i];used|=1u<<q;
                    if(i)assert((G[q]>>solution[i-1])&1);
                }
                assert(used==all);
                return true;
            }
        }
        return false;
    }
};

using Population=vector<U>;
struct Batch {
    Data g;
    U H;
    int f;
    vector<string> signs;
    vector<Mesh> meshes;
    vector<vector<int>> byType;
    vector<Population> coverage;
    vector<int> timeStamp;
    Pairing pairs;
    Path engine;
    const set<string>& real;
    U meshCount=0,geometricMeshes=0,requests=0,tests=0,fail=0,realFail=0;
    int geometricTypes=0;
    int stamp=0;
    ostream& failures;
    Batch(int n,U h,vector<string>const& types,const set<string>& witnesses,ostream& output):
        g(n),H(h),f(count1(h)),signs(types),byType(types.size()),real(witnesses),failures(output){}
    void setup(){
        map<Cells,int> index;
        for(int i=0;i<int(signs.size());i++){
            auto s=g.decode(signs[i]);
            Front a(g,H,s);
            assert(!a.answers.empty());
            if(real.count(signs[i])){
                geometricTypes++;
                geometricMeshes+=a.answers.size();
            }
            for(auto const& m:a.answers){
                auto [it,added]=index.emplace(m,int(meshes.size()));
                if(added)meshes.emplace_back(m,g,H);
                int j=it->second;
                assert(meshes[j].valid.empty()||meshes[j].valid.back()!=i);
                meshes[j].valid.push_back(i);
                byType[i].push_back(j);meshCount++;
            }
        }
        int words=(signs.size()+63)/64;
        coverage.assign(meshes.size(),Population(words));
        timeStamp.assign(meshes.size(),0);
        for(int j=0;j<int(meshes.size());j++){
            for(int i:meshes[j].valid)coverage[j][i/64]|=U(1)<<(i%64);
        }
        for(auto& v:byType)sort(v.begin(),v.end(),[&](int i,int j){
            auto a=meshes[i].valid.size(), b=meshes[j].valid.size();
            if(a!=b)return a>b;
            if(meshes[i].t!=meshes[j].t)return meshes[i].t<meshes[j].t;
            return i<j;
        });
    }
    void check(Population& pending){
        requests++;stamp++;
        fill(pending.begin(),pending.end(),~U(0));
        if(signs.size()%64)pending.back()=(U(1)<<(signs.size()%64))-1;

        for(int r=0;r<int(pending.size());r++)while(pending[r]){
            int i=64*r+first(pending[r]);
            bool good=false;
            for(int j:byType[i]){
                if(timeStamp[j]==stamp)continue;
                timeStamp[j]=stamp;tests++;
                if(!engine.test(meshes[j],pairs))continue;
                for(int k=r;k<int(pending.size());k++)pending[k]&=~coverage[j][k];
                good=true;break;
            }
            if(!good){
                pending[r]-=low(pending[r]);fail++;
                assert(g.n==8 && H==637735064854627ULL);
                assert((pairs==Pairing{{0,1},{2,6},{3,9},{4,7},{5,10},{8,11}}));
                if(real.count(signs[i]))realFail++;
                failures<<(real.count(signs[i])?"real ":"impossible ")<<g.n<<' '<<H<<' '<<signs[i]<<" |";
                for(auto [x,y]:pairs)failures<<' '<<x<<'-'<<y;
                failures<<" | "<<byType[i].size()<<'\n';
            }
        }

    }
    void enumerate(unsigned free,Population& pending){
        if(!free){check(pending);return;}
        int x=first(free);free^=1u<<x;
        enumerate(free,pending);
        for(unsigned b=free;b;b-=low(b)){
            pairs.emplace_back(x,first(b));
            enumerate(free^low(b),pending);
            pairs.pop_back();
        }
    }
    void run(){
        setup();
        Population pending((signs.size()+63)/64);
        enumerate((1u<<f)-1,pending);
    }
};

using Point=array<int64_t,3>;
int64_t volume(const Point& a,const Point& b,const Point& c,const Point& d){
    Point u,v,w;
    for(int i=0;i<3;i++){u[i]=b[i]-a[i];v[i]=c[i]-a[i];w[i]=d[i]-a[i];}
    return u[0]*(v[1]*w[2]-v[2]*w[1])
         + u[1]*(v[2]*w[0]-v[0]*w[2])
         + u[2]*(v[0]*w[1]-v[1]*w[0]);
}
set<string> readPoints(istream& input){
    set<string> real;
    string line;
    while(getline(input,line)){
        istringstream in(line);
        int n;
        assert(in>>n);assert(4<=n && n<=8);
        Data g(n);
        vector<Point>P(n);
        for(auto& point:P)for(auto& z:point){
            assert(in>>z);
            assert(-100000<=z && z<=100000);
        }
        string extra;
        assert(!(in>>extra));
        Signs a{};
        string s;
        for(int q:g.quads){
            auto v=members(q);
            auto D=volume(P[v[0]],P[v[1]],P[v[2]],P[v[3]]);
            assert(D!=0);
            a[q]=(D>0);
            s.push_back(D>0?'+':'-');
        }
        assert(g.canonical(a).second==s);
        assert(real.insert(s).second);
    }
    assert(real.size()==4777);
    return real;
}

// The same sorted quadruples are used as in the type enumeration.
// Each row is a certificate made of strict product comparisons.
// Entries are independently recovered as a three-term bracket identity.
int bracket(Signs const& s,int i,int j,int x,int y){
    int mask=0,t=1;
    for(int b:{i,j,x,y}){
        assert(count1(b)==1 && !(mask&b));
        if(count1(mask&-b)&1)t=-t;
        mask|=b;
    }
    return s[mask]?t:-t;
}
set<string> readImpossible(istream& input){
    Data g(8);
    string line;
    set<string> denied;
    while(getline(input,line)){
        istringstream in(line);
        string signs;
        assert(in>>signs);assert(signs.size()==70);
        Signs s=g.decode(signs);
        array<int,70> balance{};
        int w,rows=0;
        while(in>>w){
            int u,v,x,y;
            assert(in>>u>>v>>x>>y);
            assert(0<w && w<=10000 && ++rows<=1000);
            for(int t:{u,v,x,y})assert(0<=t && t<70);
            int A=g.quads[u],B=g.quads[v],C=g.quads[x],D=g.quads[y];
            int fixed=A&B;
            assert(fixed==(C&D) && count1(fixed)==2);
            int i=low(fixed),j=fixed^i;
            int a=(A&C)^fixed,b=(A&D)^fixed;
            int c=(B&C)^fixed,d=(B&D)^fixed;
            assert(count1(a|b|c|d)==4);
            int p=bracket(s,i,j,a,b)*bracket(s,i,j,c,d);
            int q=bracket(s,i,j,a,c)*bracket(s,i,j,b,d);
            int r=bracket(s,i,j,a,d)*bracket(s,i,j,b,c);
            assert(p==q && q==-r);
            balance[u]+=w;balance[v]+=w;
            balance[x]-=w;balance[y]-=w;
        }
        assert(in.eof() && rows>0);
        for(int b:balance)assert(!b);
        assert(denied.insert(signs).second);
    }
    assert(denied.size()==45);
    return denied;
}

// For this particular boundary all six pairs are the two triangles
// on each edge of the tetrahedron formed by the valence-six vertices.
void checkSpecial(Batch& job,ostream& log){
    if(job.H!=637735064854627ULL)return;
    array<int,4> A={1<<0,1<<1,1<<4,1<<5};
    array<int,4> B={1<<7,1<<6,1<<3,1<<2};
    Pairing special;
    int k=0;
    vector<int> face;
    for(U s=job.H;s;s-=low(s))face.push_back(job.g.triples[first(s)]);
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
        vector<int> pair;
        for(int r=0;r<4;r++)if(r!=i && r!=j){
            int q=A[i]|A[j]|B[r];
            auto pos=find(face.begin(),face.end(),q);
            assert(pos!=face.end());pair.push_back(int(pos-face.begin()));
        }
        special.emplace_back(min(pair[0],pair[1]),max(pair[0],pair[1]));
    }
    sort(special.begin(),special.end());
    assert((special==Pairing{{0,1},{2,6},{3,9},{4,7},{5,10},{8,11}}));
    assert(job.signs.size()==37 && job.geometricTypes==36);
    for(int i=0;i<int(job.signs.size());i++){
        Signs s=job.g.decode(job.signs[i]);
        int center=bracket(s,A[0],A[1],A[2],A[3]);
        int dest[4]={-1,-1,-1,-1};
        bool hit[4]={};
        for(int v=0;v<4;v++)for(int w=0;w<4;w++)if(v!=w){
            auto t=B;t[w]=A[v];
            if(bracket(s,t[0],t[1],t[2],t[3])==center){
                assert(dest[v]<0 && !hit[w]);dest[v]=w;hit[w]=true;
            }
        }
        int v=0,visited=0;
        while(v>=0 && !(visited&(1<<v))){visited|=1<<v;v=dest[v];}
        bool cycle=(visited==15 && v==0);
        int wins=0;
        for(int j:job.byType[i]){
            if(job.engine.test(job.meshes[j],special)){
                ++wins;
                assert(job.meshes[j].t==15);
            }
        }
        assert(wins==int(cycle));
        if(cycle){
            k++;
            assert(job.real.count(job.signs[i]));
            assert(job.byType[i].size()==137);
            log<<"positive_stacked="<<job.signs[i]<<" meshes=137 wins=1 cells=15\n";
        }
    }
    assert(k==1);
}

void audit(Universe const& groups,set<string> const& real,ostream& out,ostream& log){
    U total=0,failures=0,tries=0,allMeshes=0,realCases=0,realMeshes=0,realFailures=0;
    for(auto const& [key,signs]:groups){
        auto [m,H]=key;
        Batch job(m,H,signs,real,out);
        job.run();
        int counts[]={0,0,0,0,10,76,764,9496,140152};
        assert(job.requests==U(counts[m]));
        log<<"n="<<m<<" hull="<<H
           <<" types="<<signs.size()<<"/"<<job.geometricTypes
           <<" meshes="<<job.meshCount<<"/"<<job.geometricMeshes
           <<" distinct="<<job.meshes.size()
           <<" pairings="<<job.requests<<" graph_checks="<<job.tests
           <<" failures="<<job.fail<<"/"<<job.realFail<<'\n';
        checkSpecial(job,log);
        total+=job.requests*signs.size();failures+=job.fail;
        tries+=job.tests;allMeshes+=job.meshCount;
        realCases+=job.requests*job.geometricTypes;
        realMeshes+=job.geometricMeshes;
        realFailures+=job.realFail;
    }
    assert(failures==36 && realFailures==35);
    log<<"cases="<<total<<"/"<<realCases<<" meshes="<<allMeshes<<"/"<<realMeshes
       <<" graph_checks="<<tries<<" failures="<<failures<<"/"<<realFailures<<'\n';
}
int main(int argc,char**argv){
    if(argc==2 && string(argv[1])=="--canonical"){
        Data g(8);string row;
        while(cin>>row){
            assert(row.size()==70);
            auto c=g.canonical(g.decode(row));
            assert(c.first);
            cout<<c.first<<' '<<c.second<<'\n';
        }
        return 0;
    }
    if(argc!=1){cerr<<"usage: verify [--canonical]\n";return 1;}
    ifstream points("points.txt"),certificates("impossible.txt");
    if(!points||!certificates){cerr<<"Missing points.txt or impossible.txt\n";return 1;}
    auto cases=generate(cout);
    auto real=readPoints(points), denied=readImpossible(certificates);
    set<string> classified;
    for(auto const& [key,W]:cases)for(auto const& s:W){
        assert(bool(real.count(s))!=bool(denied.count(s)));
        assert(classified.insert(s).second);
    }
    assert(classified.size()==real.size()+denied.size());
    cout<<"certified_integer="<<real.size()<<" certified_impossible="<<denied.size()<<'\n';
    cout<<"In ratios the second count is restricted to realized types.\n";
    ostringstream rejected;
    audit(cases,real,rejected,cout);
    cout<<"status n hull signs | pairs | meshes\n"<<rejected.str();
}
