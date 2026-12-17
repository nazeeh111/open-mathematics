// Independent h=6 replay. Compile with c++ -std=c++17 -O3 -DALL join.cpp -o join.
// Uses only the text fixture factors.txt in the search. Other fixtures are comparisons.
#include <algorithm>
#include <type_traits>
#ifdef NDEBUG
#error Assertions required.
#endif
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
using W=uint32_t;
using Bits=bitset<192>;
int pop(U x){return __builtin_popcountll(x);}
double cpu(){return double(clock())/CLOCKS_PER_SEC;}
struct Point {
    Bits p,q; // q is shifted down by delta at the start
    Point& operator^=(const Point& b){p^=b.p;q^=b.q;return *this;}
    Point operator^(const Point& b)const{Point a=*this;return a^=b;}
    int weight()const{return p.count()+q.count();}
};
struct Bin {
    W j,top;
    int delta;
    bool operator<(const Bin& b)const{return tie(j,top,delta)<tie(b.j,b.top,b.delta);}
    U packed()const{ // j,top each contain 4 class-nibbles of row p followed by 4 of row q
        U v=0;
        for(int i=0;i<8;i++){
            int k=16*(i%4)+8*(i/4);
            v|=U(((j^top)>>(4*i))&15)<<k;
            v|=U((top>>(4*i))&15)<<(k+4);
        }
        return v;
    }
};
struct Layout {
    int T;
    array<int,4> residues{};
    array<int,16> pos{};
    explicit Layout(int t):T(t){
        int h=0;for(int k=0;k<6;k++)if((t>>k)&1){
            residues[h]=k;for(int i=0;i<4;i++)pos[4*h+i]=k+6*i;
            ++h;
        }
        assert(h==4);
    }
    Bin from48(const Point& p,int delta)const{
        W j=0,top=0;
        for(int i=0;i<16;i++){
            int k=pos[i];
            j|=W(p.p[k]^p.p[k+24])<<i;
            j|=W(p.q[k]^p.q[k+24])<<(16+i);
            top|=W(p.p[k+24])<<i;top|=W(p.q[k+24])<<(16+i);
        }
        return {j,top,delta};
    }
};
struct Tower {
    int T,delta;
    vector<Bin>& bins;
    Point origin;
    vector<Point> dirs;
    static Bits fold(Bits a,int l){
        Bits y;
        for(int i=0;i<170;i+=l)y^=a>>i;
        return y&(~Bits()>>(192-l));
    }
    static Point image(const Point& a,int l){return {fold(a.p,l),fold(a.q,l)};}
    static Bits cyclic(const Point& u,int l){
        Bits z;
        for(int i=1;i<l/2;i++){
            Bits a=(u.p>>i)^(u.p<<(l-i)), b=(u.q>>i)^(u.q<<(l-i));
            z[i]=((a&u.p).count()+(b&u.q).count())&1;
        }
        return z; // constant follows by odd parity, antipodal distance cancels
    }
    bool setup(){
        for(int i=0;i<85;i++){
            vector<Point> v;
            for(int k:{i,169-i}){
                if(T>>(k%6)&1){Point a;a.p[k]=1;v.push_back(a);}
                if(k>=delta && (T>>((k-delta)%6)&1)){Point a;a.q[k-delta]=1;v.push_back(a);}
            }
            if(!v.size())return false;
            origin^=v[0];
            if(i)for(unsigned j=1;j<v.size();j++)dirs.push_back(v[0]^v[j]);
        }
        assert(origin.p[0]&&origin.weight()==85);
        return true;
    }
    vector<Point> next_basis(int l){
        array<Point,384> reps{},images{};
        vector<Point> kernel,steps;
        for(Point a:dirs){
            Point b=image(a,l);
            bool newpivot=false;
            for(int i=0;i<2*l;i++){
                bool hit=i<l?b.p[i]:b.q[i-l];
                if(!hit)continue;
                if(!images[i].weight()){
                    reps[i]=a;images[i]=b;steps.push_back(a);newpivot=true;break;
                }
                b^=images[i];a^=reps[i];
            }
            if(!newpivot){assert(b.weight()==0);kernel.push_back(a);}
        }
        dirs.swap(kernel);return steps;
    }
    void run(){
        bool four=pop(T)==4;
        cout<<"tower "<<T<<" "<<delta;
        if(!setup()){cout<<" gap\n";return;}
        auto f=next_basis(6);
        vector<Point> now;
        for(int subset=0;subset<(1<<f.size());subset++){
            Point x=origin;
            for(int i=0;i<(int)f.size();i++)if(subset>>i&1)x^=f[i];
            auto v=image(x,6);
            if(!cyclic(v,6).any()&&(!four||(v.p^v.q).count()==1))now.push_back(x);
        }
        cout<<" "<<f.size()<<"/"<<now.size();
        int final=four?48:192;
        for(int l=12;l<=final;l*=2){
            f=next_basis(l);
            assert(f.size()<=96);
            vector<Point> step;
            for(auto& a:f)step.push_back(image(a,l));
            vector<Point> later;
            for(auto& parent:now){
                Point y=image(parent,l);
                Bits rhs=cyclic(y,l);
                array<Bits,96> pivots{};
                array<Point,96> reps{};
                vector<Point> free;
                for(int i=0;i<(int)step.size();i++){
                    Bits b=cyclic(y^step[i],l)^rhs;
                    Point a=f[i];bool added=false;
                    for(int k=1;k<l/2;k++)if(b[k]){
                        if(pivots[k][k]){b^=pivots[k];a^=reps[k];}
                        else {pivots[k]=b;reps[k]=a;added=true;break;}
                    }
                    if(!added)free.push_back(a);
                }
                Point x=parent;
                for(int k=1;k<l/2;k++)if(rhs[k]){rhs^=pivots[k];x^=reps[k];}
                if(rhs.any())continue;
                size_t n=later.size();later.push_back(x);
                for(auto& b:free){
                    size_t end=later.size();
                    for(size_t i=n;i<end;i++){auto a=later[i]^b;later.push_back(a);}
                }
            }
            now.swap(later);
            cout<<" "<<f.size()<<"/"<<now.size();
        }
        size_t seen=0;
        if(four){
            Layout lt(T);
            for(auto& a:now){
                auto x=image(a,48);if(x.weight()%4!=1)continue;
                bins.push_back(lt.from48(x,delta));seen++;
            }
        }else{
            assert(!dirs.size());
            for(auto& a:now)if(a.weight()==85){
                bool ok=true;
                for(int i=1;i<170;i++)
                    if(((a.p&(a.p>>i)).count()+(a.q&(a.q>>i)).count())&1){ok=false;break;}
                seen+=ok;
            }
            assert(!seen);
        }
        cout<<" retained "<<seen<<"\n";
    }
};
bool allowed(int t){return (pop(t)==3||pop(t)==4)&&(t&1)&&((t|(t>>3))&7)==7&&t!=21;}
#ifndef ALL
int main(){
    size_t total=0;
    for(int t=1;t<64;t++)if(allowed(t)){
        vector<Bin> v;
        for(int d:{1,2,4,5})Tower{t,d,v}.run();
        if(pop(t)!=4)continue;
        sort(v.begin(),v.end());
        int n=0;W last=0;
        map<int,int> counts;
        for(auto& x:v)if(x.j!=last||!n){last=x.j;n++;counts[pop(last)]++;}
        cout<<"mask "<<t<<" inputs "<<v.size()<<" J "<<n;
        for(auto [w,n]:counts)cout<<" "<<w<<"/"<<n;
        total+=v.size();cout<<" cpu "<<cpu()<<"\n";
    }
    cout<<"total "<<total<<" CPU "<<cpu()<<"\n";
}
#endif
#ifdef ALL
// The coefficients of a sum of two row correlations have absolute value <=17.
// Pack the 12 independent signed correlations in base 32. If any coefficient is
// nonzero the lowest such coefficient cannot cancel modulo 2^64, since 12*5<64.
// Midpoint counts are halved for sigma=1 and zero for sigma=-1.
struct Row {
    U value,plus,minus;
    U key(int s)const{return s>0?plus:minus;}
};
using Rows=vector<Row>;
struct RowMaker {
    const Layout& L;
    map<int,Rows> cache;
    U made=0,live=0;
    W mask;
    int active[16],mag[16],val[16];
    Rows* output;
    void signs(int n,int i,U code,U a,U b){
        if(i==n){output->push_back({code,a,b});return;}
        U da=0,db=0;
        for(int j=0;j<i;j++){
            int d=abs(L.pos[active[i]]-L.pos[active[j]]);
            U item=U(mag[i]*val[j])<<(5*(min(d,24-d)-1));
            da+=item;
            if(d!=12)db+=(d<12?item:-item);
        }
        int k=4*active[i];
        val[i]=mag[i];signs(n,i+1,code|(U(mag[i])<<k),a+da,b+db);
        if(i){val[i]=-mag[i];signs(n,i+1,code|(U(16-mag[i])<<k),a-da,b-db);}
    }
    void magnitudes(int i,int n,int extra){
        if(i==16){if(!extra)signs(n,0,0,0,0);return;}
        int a=mask>>i&1;
        for(int m=a;m<=4 && m*m-a<=extra;m+=2){
            if(m){active[n]=i;mag[n]=m;}
            magnitudes(i+1,n+bool(m),extra-(m*m-a));
        }
    }
    const Rows& get(W w,int e){
        int key=(e<<16)|w;
        auto it=cache.find(key);
        if(it!=cache.end())return it->second;
        output=&cache[key];mask=w;
        magnitudes(0,0,e-pop(w));
        live+=output->size();made+=output->size();
        return *output;
    }
    void trim(){if(live>2400000){cache.clear();live=0;}}
};
struct Factor {int a,b,id,h[2][4];};
vector<Factor> factors[2];
struct Signed {
    array<int8_t,32> z{};
    W second=0;
    bool operator<(const Signed& o)const{return tie(second,z)<tie(o.second,o.z);}
    bool operator==(const Signed& o)const{return z==o.z;}
};
W rot(W x,int r){ // rotate each nibble independently
    if(!r)return x;
    W mask=0x1111u*((1u<<r)-1);
    return ((x<<r)&(65535^mask))|((x>>(4-r))&mask);
}
pair<W,W> parities(W J,int a,int b){
    W p=J&65535,q=J>>16,x=0,y=0;
    for(int i=0;i<4;i++){
        if(a>>i&1){x^=rot(p,(4-i)%4);y^=rot(q,i);}
        if(b>>i&1){x^=rot(q,(4-i)%4);y^=rot(p,i);}
    }
    return {x,y};
}
struct Join {
    const Layout& L;
    RowMaker rows;
    vector<int> head,link;
    U joined=0,pairs=0;
    explicit Join(const Layout& l):L(l),rows{l}{}
    static int unpack(U x,int i){int a=(x>>(4*i))&15;return a<8?a:a-16;}
    void apply(U r,U t,int s,int a,int b,W J,vector<Signed>& ans){
        pairs++;
        // Recheck each packed equality by literal signed correlation.
        int m[2][24]={};
        for(int i=0;i<16;i++){m[0][L.pos[i]]=unpack(r,i);m[1][L.pos[i]]=unpack(t,i);}
        for(int d=0;d<=12;d++){
            int v=0;
            for(auto& row:m)for(int i=0;i<24;i++)v+=row[i]*row[(i+d)%24]*(i+d>=24?s:1);
            assert(v==(d?0:17));
        }
        for(auto& f:factors[s<0])if(f.a==a&&f.b==b){
            // U_H times the first and second K rows separately
            int u[32]={},v[32]={};
            for(int k=0;k<16;k++)for(int i=0;i<4;i++){
                int base=k&~3, j=k%4;
                int x=m[0][L.pos[k]]*(i+j>=4?s:1), y=m[1][L.pos[k]]*(j<i?s:1);
                u[base+(j+i)%4]+=f.h[0][i]*x;
                u[16+base+(j+i)%4]+=f.h[1][i]*x;
                v[base+(j+4-i)%4]-=f.h[1][i]*y;
                v[16+base+(j+4-i)%4]+=f.h[0][i]*y;
            }
            for(int e=1;e>=(r?-1:1);e-=2)for(int g=1;g>=(t?-1:1);g-=2){
                Signed out;
                int energy=0;
                for(int k=0;k<32;k++){
                    int z=e*u[k]+g*v[k];
                    energy+=z*z;
                    assert((W(z)&1)==((J>>k)&1));
                    out.z[k]=z;
                    out.second|=((W(z)>>1)&1)<<k;
                }
                assert(energy==85);ans.push_back(out);
            }
        }
    }
    void match(const Rows& left,const Rows& right,int s,int a,int b,W J,vector<Signed>& ans){
        if(left.empty()||right.empty())return;
        bool swap=left.size()>right.size();
        const auto& small=swap?right:left;
        const auto& big=swap?left:right;
        int lg=1;while((1ull<<lg)<small.size()*2)lg++;
        auto hash=[lg](U x){return (x*11400714819323198485ull)>>(64-lg);};
        head.assign(1<<lg,-1);link.resize(small.size());
        for(int i=0;i<(int)small.size();i++){
            auto h=hash(small[i].key(s));link[i]=head[h];head[h]=i;
        }
        for(auto r:big){
            auto val=-r.key(s);
            for(int i=head[hash(val)];i>=0;i=link[i])if(small[i].key(s)==val)
                apply(swap?r.value:small[i].value,swap?small[i].value:r.value,s,a,b,J,ans);
        }
    }
    void both(W J,vector<Signed>& plus,vector<Signed>& minus){
        rows.trim();
        for(auto m:{pair<int,int>{0,1},{1,15},{5,7},{5,11}}){
            auto [a,b]=m;
            auto [x,y]=parities(J,a,b);
            if((pop(x)+pop(y))%4!=1)continue;
            for(int e=pop(x);e<=17-pop(y);e+=4){
                auto& left=rows.get(x,e);auto& right=rows.get(y,17-e);
                match(left,right,1,a,b,J,plus);
                if(a!=1)match(left,right,-1,a,b,J,minus);
            }
        }
        for(auto* v:{&plus,&minus}){
            sort(v->begin(),v->end());v->erase(unique(v->begin(),v->end()),v->end());
        }
    }
};
using Key=tuple<int,int,U>;
using Entry=tuple<int,int,U,string>;
set<Key> all;
set<Entry> before,after;
struct Capacity {
    const Layout& L;
    int d;
    int where[64]{},touch[48]{},lim[48]{};
    static int pair_slot(int i){return min(i%48,(169-i)%48);}
    Capacity(const Layout& l,int delta):L(l),d(delta){
        for(int i=0;i<85;i++)lim[pair_slot(i)]++;
        for(int i=0;i<64;i++){
            int c=i/16,b=i/8%2,k=i%8;
            where[i]=pair_slot(L.residues[c]+6*k+b*d);
            touch[where[i]]|=1<<c;
        }
    }
    void check(const Bin& x,const Signed& plus,const Signed& minus){
        assert((plus.second^minus.second)==x.top && x.delta==d);
        U code=x.packed();int capacity[48];copy(lim,lim+48,capacity);
        int rem[4]={},sign[2]={};
        string word(64,'I');
        for(int i=0;i<64;i++){
            int c=i/16,b=i/8%2,k=i%8;
            int p=c*4+b*16+k%4;
            int value=(plus.z[p]+(k<4?1:-1)*minus.z[p])/2;
            assert((U(value)&1)==(code>>i&1));
            capacity[where[i]]-=abs(value);if(capacity[where[i]]<0)return;
            rem[c]-=abs(value);
            if(!sign[b]&&value)sign[b]=value<0?-1:1;
            word[i]+=sign[b]*value;
        }
        Entry entry(L.T,d,code,word);
        for(int i=0;i<4;i++){rem[i]+=20+5*(rem[i]%2!=0);if(rem[i]<0)return;}
        if(!before.insert(entry).second)return;
        // Equivalent feasibility test by maximum flow with four source nodes.
        // Allocate one unit per pair of excess signs. A full residual flow matches demands.
        int supply[16]={};
        for(int i=0;i<48;i++){assert(!(capacity[i]&1));supply[touch[i]]+=capacity[i]/2;}
        int used[4][16]={};
        auto augment=[&](auto&& self,int i,int& visited)->bool{
            if(visited>>i&1)return false;
            visited|=1<<i;
            for(int j=1;j<16;j++)if((j>>i)&1){
                if(supply[j]){supply[j]--;used[i][j]++;return true;}
                for(int k=0;k<4;k++)if(used[k][j]&&self(self,k,visited)){
                    used[k][j]--;used[i][j]++;return true;
                }
            }
            return false;
        };
        for(int i=0;i<4;i++)for(int t=0;t<rem[i];t+=2){
            int visited=0;
            if(!augment(augment,i,visited))return;
        }
        after.insert(entry);
    }
};
template<class S>void checkset(S& actual,const char* path){
    ifstream in(path);assert(in);S expected;
    int t,d;U k;string word;
    while(in>>t>>d>>k){
        if constexpr(is_same<typename S::value_type,Key>::value)assert(expected.emplace(t,d,k).second);
        else {in>>word;assert(word.size()==64);assert(expected.emplace(t,d,k,word).second);}
    }
    assert(in.eof());
    cout<<"compare "<<path<<" actual "<<actual.size()<<" expected "<<expected.size()<<" equal "<<(actual==expected)<<endl;
    if(actual!=expected){
        int n=0;
        for(auto& e:actual)if(!expected.count(e)&&n++<3)cout<<" extra "<<get<0>(e)<<" "<<get<1>(e)<<" "<<get<2>(e)<<endl;
        n=0;for(auto& e:expected)if(!actual.count(e)&&n++<3)cout<<" missing "<<get<0>(e)<<" "<<get<1>(e)<<" "<<get<2>(e)<<endl;
        exit(1);
    }
}
int main(){
    ifstream fs("factors.txt");assert(fs);
    Factor f;int s;
    while(fs>>s>>f.a>>f.b>>f.id){for(auto& a:f.h)for(auto& x:a)fs>>x;factors[s<0].push_back(f);}
    assert(factors[0].size()==24&&factors[1].size()==26);
    size_t total=0;
    for(int t=1;t<64;t++)if(allowed(t)){
        vector<Bin> v;
        for(int d:{1,2,4,5})Tower{t,d,v}.run();
        if(pop(t)!=4)continue;
        sort(v.begin(),v.end());
        Layout L(t);Join job(L);
        Capacity cap[]={{L,0},{L,1},{L,2},{L,3},{L,4},{L,5}};
        total+=v.size();
        size_t groups=0;
        for(size_t i=0,n;i<v.size();i=n){
            n=i+1;while(n<v.size()&&v[n].j==v[i].j)n++;
            vector<Signed> p,m;
            job.both(v[i].j,p,m);groups++;
            if(p.empty()||m.empty())continue;
            // The three lists satisfy X xor Y xor Z = 0. Index the largest
            // by its entire 32-bit key and join every pair of the smaller two.
            size_t capsize[3]={p.size(),m.size(),n-i};
            int h=int(max_element(capsize,capsize+3)-capsize);
            int a=(h+1)%3,b=(h+2)%3;
            auto key=[&](int w,int j){
                if(w==0)return p[j].second;
                if(w==1)return m[j].second;
                return v[i+j].top;
            };
            int lg=2;while((size_t(1)<<lg)<4*capsize[h])lg++;
            auto hash=[lg](W k){return (U(k)*11400714819323198485ull)>>(64-lg);};
            vector<int> index(1<<lg,-1),links(capsize[h]);
            for(int j=0;j<(int)capsize[h];j++){
                auto k=hash(key(h,j));links[j]=index[k];index[k]=j;
            }
            int pos[3]={};
            for(int j=0;j<(int)capsize[a];j++){
                pos[a]=j;W x=key(a,j);
                for(int k=0;k<(int)capsize[b];k++){
                    pos[b]=k;W z=x^key(b,k);
                    for(int l=index[hash(z)];l>=0;l=links[l])if(z==key(h,l)){
                        pos[h]=l;
                        auto& t0=v[i+pos[2]];
                        job.joined++;all.emplace(t,t0.delta,t0.packed());
                        cap[t0.delta].check(t0,p[pos[0]],m[pos[1]]);
                    }
                }
            }
        }
        cout<<"mask "<<t<<" n "<<v.size()<<" J "<<groups<<" rows "<<job.rows.made
            <<" K "<<job.pairs<<" joins "<<job.joined<<" totals "<<all.size()<<" "<<before.size()<<" "<<after.size()<<" CPU "<<cpu()<<endl;
    }
    cout<<"binary total "<<total<<" cpu "<<cpu()<<endl;
    assert(total==5726208);
    checkset(all,"matched.txt");checkset(before,"integral.txt");checkset(after,"selected.txt");
    for(auto* a:{&before,&after}){
        set<Key> q;for(auto& [t,d,b,w]:*a)q.emplace(t,d,b);
        cout<<"words "<<a->size()<<" over "<<q.size()<<endl;
    }
    cout<<"PASS cpu "<<cpu()<<endl;
}
#endif
