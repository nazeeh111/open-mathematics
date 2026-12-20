// Separate check of the parity records by the first interior site,
// of all signs by sparse products, and of coverage by cycle deletion.
// Run in chains/ with the adjacent signed catalog. No parity list is
// read until the second enumeration has completed.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using Word=vector<int>;
using Index=array<int,10>;
using U=uint64_t;
using V=pair<string,string>;
using Result=tuple<int,int,string,string>;
struct Atom {int weight;string a,b;};
vector<Atom> atom;
vector<Word> rays;
map<Word,vector<Atom>> lift;
set<Index> all;
set<Result> signed_results;
long long tried=0,expanded=0;
int cases=0;
int degree(U x){assert(x);return 63-__builtin_clzll(x);}
U mask(const string& a){
    U r=0;assert(a.size()<=33);
    for(int i=0;i<int(a.size());i++)if(a[i]!='0')r|=U(1)<<i;
    return r;
}
U rem(U x,U f){
    while(x&&degree(x)>=degree(f))x^=f<<(degree(x)-degree(f));
    return x;
}
U gcdpoly(U x,U y){while(y){U r=rem(x,y);x=y;y=r;}return x;}
Word exponents(U x){
    Word p;
    while(x){int t=__builtin_ctzll(x);p.push_back(t);x&=x-1;}
    return p;
}
Word divide(U x,U f){
    assert(f&1);Word result;
    while(x){
        int d=__builtin_ctzll(x);
        assert(d+degree(f)<=32);
        result.push_back(d);x^=f<<d;
    }
    return result;
}
Word flip(Word x){
    int n=x.back();reverse(x.begin(),x.end());
    for(int& i:x)i=n-i;
    return x;
}
string flip(string x){reverse(x.begin(),x.end());return x;}
set<V> variants(string a,string b){
    set<V> v;
    for(string x:{a,flip(a)})for(string y:{b,flip(b)}){
        v.emplace(x,y);v.emplace(y,x);
    }
    return v;
}
void inputs(){
    ifstream in("../ternary/pairs.tsv");assert(in);
    string s;getline(in,s);
    atom.push_back({2,"+","+"});
    int w,n,t;string a,b;
    while(in>>w>>n>>a>>b>>t){
        assert(n==int(a.size())&&n==int(b.size()));
        assert(int(exponents(mask(a)).size()+exponents(mask(b)).size())==w);
        atom.push_back({w,a,b});
    }
    assert(in.eof()&&atom.size()==45);
    for(auto& v:atom)if(!(v.weight%2)){
        for(auto [x,y]:variants(v.a,v.b)){
            U f=mask(x),g=mask(y),d=gcdpoly(f,g);
            Word p=divide(f,d),q=divide(g,d);
            assert(flip(p)==q&&p.size()<=7&&p.back()<=10);
            lift[p].push_back({v.weight,x,y});
        }
    }
    for(auto& it:lift)rays.push_back(it.first);
    auto repr=[](const Word& v){string s(v.back()+1,'0');for(int i:v)s[i]='1';return s;};
    sort(rays.begin(),rays.end(),[&](const Word& x,const Word& y){
        return make_pair(x.back(),repr(x))<make_pair(y.back(),repr(y));});
    assert(rays.size()==33&&rays[0]==Word{0});
}
// Direct parity multiplication with an occupancy bit per exponent.
Word tensor(const Word& x,int m,const Word& y,int l){
    uint8_t parity[1281]{};
    int high=m*x.back()+l*y.back();assert(high<=1280);
    for(int a:x)for(int b:y)parity[m*a+l*b]^=1;
    Word v;
    for(int i=0;i<=high;i++)if(parity[i])v.push_back(i);
    assert(v.size()>=2&&v[0]==0&&v.back()==high);
    return v;
}
int most(const Word& p,const Word& q){
    map<int,int> counts;int best=0;
    for(int x:p)for(int y:q)best=max(best,++counts[x-y]);
    return best;
}
bool same(const Word& x,const Word& y,const Word& z,int den,int d,int k){
    size_t i=0,j=0,r=0;
    while(i<x.size()||j<y.size()){
        int a=i<x.size()?x[i]*den:1000000000;
        int b=j<y.size()?y[j]*den+d:1000000000;
        if(a!=b){
            if(r==z.size()||z[r]*k!=min(a,b))return false;
            ++r;
        }
        if(a<=b)i++;
        if(b<=a)j++;
    }
    return r==z.size();
}
void choices(int u,int r,int p,int m,int l,const Word& a,const Word& b){
    ++cases;
    Word x=tensor(a,m,rays[p],l),y=tensor(b,m,flip(rays[p]),l);
    assert(x.back()==y.back());
    int W=x.back();
    // With identical origins the surviving interval can shrink at both ends.
    Word z;
    set_symmetric_difference(x.begin(),x.end(),y.begin(),y.end(),back_inserter(z));
    assert(z.size()%2);
    if(z.size()<=7){
        int e=z.front(),k=0;for(int& i:z){i-=e;k=gcd(i,k);}
        if(k)for(int& i:z)i/=k;
        auto it=find(rays.begin(),rays.end(),z);
        if(it!=rays.end())all.insert({u,r,p,int(it-rays.begin()),m,l,0,e,k,1});
    }
    // Otherwise the output span is W+d. Its first positive exponent
    // is either the first nonconstant of x, the delay, or later if tied.
    for(int back=0;back<2;back++){
        if(back)x.swap(y);
        for(int j=1;j<int(rays.size());j++){
            auto& q=rays[j];
            if(abs(int(x.size())-int(y.size()))>int(q.size()))continue;
            int G=q.back(),s=q[1],v=x[1];
            for(auto [k,den]:{pair<int,int>{v,s},{W,G-s},{W+v,G}}){
                int g=gcd(k,den);k/=g;den/=g;
                int d=G*k-W*den;
                if(d<=0||!same(x,y,q,den,d,k))continue;
                all.insert({u,r,p,j,m*den,l*den,back?-d:d,back?-d:0,k,den});
            }
        }
    }
}
void parity(){
    for(int i=1;i<int(atom.size());i++){
        auto& t=atom[i];if(t.weight%2==0)continue;
        for(int r=0;r<4;r++){
            Word x=exponents(mask(r&1?flip(t.a):t.a));
            Word y=exponents(mask(r&2?flip(t.b):t.b));
            int D=x.back();assert(D==y.back());
            for(int p=0;p<int(rays.size());p++){
                if(!p){choices(i,r,p,1,0,x,y);continue;}
                auto& v=rays[p];int F=v.back();
                int bound=t.weight*int(v.size())-2*most(v,flip(v))*most(x,y);
                assert(bound>7||(bound==7&&v.size()==3&&D==2&&F>=3&&t.weight==5));
                for(int l=1;l<=2*D;l++)for(int m=1;m<=2*F;m++)if(gcd(m,l)==1)
                    choices(i,r,p,m,l,x,y);
            }
        }
    }
    assert(cases==676256);
    ifstream file("records/matches.txt");assert(file);
    set<Index> records;Index v;
    while(file>>v[0]){
        for(int i=1;i<10;i++){file>>v[i];assert(file);}
        assert(records.insert(v).second);
    }
    assert(file.eof()&&records==all&&all.size()==368);
}
using Coeff=map<int,int>;
using Rows=array<Coeff,2>;
// Three sign flags are the independent row signs and the alternation.
Rows rows(const Atom& r,int m,int flags){
    Rows t;
    for(int b=0;b<2;b++){
        string s=b?r.b:r.a;
        for(int j=0;j<int(s.size());j++)if(s[j]!='0'){
            int neg=(s[j]=='-')^((flags>>b)&1)^((flags>>2)&j);
            assert(m>0||j==0);
            t[b][j*m]=neg?-1:1;
        }
    }
    return t;
}
Rows multiply(const Rows& l,const Rows& r,int d){
    int h=l[0].rbegin()->first;
    assert(h==l[1].rbegin()->first);
    Rows z;
    for(int j=0;j<2;j++)for(auto [x,s]:l[j]){
        for(auto [y,t]:r[0])z[j][x+y]+=s*t;
        for(auto [y,t]:r[1])z[1-j][h-x+y+d]+=(j?-s:s)*t;
    }
    return z;
}
string normal(Coeff a,int f){
    for(auto it=a.begin();it!=a.end();)if(!it->second)it=a.erase(it);else ++it;
    assert(!a.empty());
    int l=a.begin()->first,h=a.rbegin()->first;
    string v(h-l+1,'0');
    for(auto [i,c]:a)v[i-l]=(c<0)^((i-l)&f)?'-':'+';
    auto word=[](string x){
        if(x.front()=='-')for(char& c:x)if(c!='0')c=c=='-'?'+':'-';
        return x;
    };
    return min(word(v),word(flip(v)));
}
void collect(const Rows& v,int w,int u){
    int e=0,n=0;
    for(auto& b:v)for(auto [i,x]:b){
        (void)i;assert(x%2==0);n+=x!=0;e+=x*x;
    }
    assert(e==4*w);
    if(n!=w||w==1)return;
    V best{"Z","Z"};
    for(int t=0;t<2;t++){
        string x=normal(v[0],t),y=normal(v[1],t);
        best=min(best,min(V(x,y),V(y,x)));
    }
    signed_results.emplace(u,w,best.first,best.second);
}
void signs(int i,int r,int p,int q,int m,int l,int d,int e,int k){
    int D=i?int(atom[i].a.size())-1:0;
    int h=2*e+rays[q].back()*k-D*m-rays[p].back()*l-d;
    int w=i?atom[i].weight:1;
    Atom center{w,"+","+"};
    if(i)center={w,r&1?flip(atom[i].a):atom[i].a,r&2?atom[i].b:flip(atom[i].b)};
    for(auto& f:lift[rays[q]])for(auto& g:lift[rays[p]]){
        tried++;
        int weight=w*f.weight*g.weight/4;
        int width=1+D*m+(int(f.a.size())-1)*k+(int(g.a.size())-1)*l+abs(d)+abs(h);
        if(weight>2*width)continue;
        expanded++;
        Atom left{f.weight,f.b,flip(f.a)};
        // Overall sign of the product is immaterial. On each factor the
        // two simultaneous sign flips negate the entire completed matrix.
        for(int x:{0,2,4,6})for(int y:{0,2,4,6}){
            auto lmat=rows(left,k,x),rt=rows(g,l,y);
            if(i){
                for(int z:{0,2,4,6})
                    collect(multiply(lmat,multiply(rows(center,m,z),rt,d),h),weight,w);
            }else collect(multiply(lmat,rt,0),weight,w);
        }
    }
}
// Reachable histories for two coupled channels. A cycle is equivalent to
// survival under iterative removal of vertices with no outgoing edge.
void graph(string a,string b){
    int L=int(a.size())-1;
    U maskL=(U(1)<<L)-1;
    using State=array<U,4>;
    map<State,int> id;vector<State> data;
    vector<vector<int>> arcs;
    auto push=[&](State x){
        auto p=id.emplace(x,int(data.size()));
        if(p.second)data.push_back(x);
        return p.first->second;
    };
    U u[]={0,mask(a),mask(flip(b))},v[]={0,mask(b),mask(flip(a))};
    push({0,0,0,0});
    // A genuine periodic history is reachable from empty occupancy in
    // the separate channels. For the simultaneous construction allow all
    // histories for L steps, then require the common letter equation.
    size_t offset=0;
    for(int i=0;i<=L;i++){
        size_t n=data.size();
        for(size_t j=offset;j<n;j++){
            auto [s,t,x,y]=data[j];
            for(int p=0;p<3;p++)for(int q=0;q<3;q++){
                if((s&u[p])||(t&v[p])||(x&u[q])||(y&v[q]))continue;
                push({(s|u[p])>>1,(t|v[p])>>1,(x|u[q])>>1,(y|v[q])>>1});
            }
        }
        offset=n;
    }
    arcs.resize(data.size());size_t n=data.size();
    for(size_t j=0;j<n;j++){
        auto [s,t,x,y]=data[j];assert((s|t|x|y)<=maskL);
        for(int p=0;p<3;p++)for(int q=0;q<3;q++){
            if((s&u[p])||(t&v[p])||(x&u[q])||(y&v[q]))continue;
            if((((t|v[p])^(x|u[q]))&1)==0)continue;
            int to=push({(s|u[p])>>1,(t|v[p])>>1,(x|u[q])>>1,(y|v[q])>>1});
            assert(data.size()==n);
            arcs[j].push_back(to);
        }
    }
    vector<bool> marked(n);
    size_t k=0;
    while(k<n){
        size_t old=k;
        for(size_t i=0;i<n;i++)if(!marked[i]){
            bool ok=true;
            for(int t:arcs[i])ok=ok&&marked[t];
            if(ok){marked[i]=true;k++;}
        }
        assert(k>old);
    }
}
void compare(){
    ifstream in("records/outputs.txt");assert(in);
    string s;for(int i=0;i<6;i++)getline(in,s);
    set<Result> results;int u,w,c,h;string a,b;
    while(in>>u>>w>>a>>b>>c>>h){
        assert(results.emplace(u,w,a,b).second);
        for(auto [x,y]:variants(a,b))graph(x,y);
    }
    assert(in.eof()&&results.size()==17&&results==signed_results);
}
int main(){
    inputs();
    parity();
    for(int j=0;j<int(rays.size());j++)signs(0,0,j,j,0,!!j,0,0,!!j);
    for(auto [i,r,p,q,m,l,d,e,k,den]:all){
        (void)den;signs(i,r,p,q,m,l,d,e,k);
    }
    compare();
    cout<<"scales "<<cases<<" records "<<all.size()<<" assignments "<<tried
        <<" expanded "<<expanded<<" signed classes "<<signed_results.size()<<" acyclic\n";
}
