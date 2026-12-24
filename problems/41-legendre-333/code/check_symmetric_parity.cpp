// Independent count with signed edges along the 37-axis.
// Coordinates use a polynomial basis modulo 1+T+...+T^36.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <ctime>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using M=uint64_t;
using U=uint32_t;
#define require(v) do{if(!(v)){cerr<<"audit failed at "<<__LINE__<<endl;exit(2);}}while(false)
constexpr M bit(int k){return M(1)<<k;}
constexpr M all=bit(37)-1,positive=bit(19)-2;
constexpr int Q=262143;
static M shift(M a,int k){return ((a<<k)&all)|(a>>(37-k));}
static int count(M a){return __builtin_popcountll(a);}
static int odd(M a){return __builtin_parityll(a);}
static U narrow(M a){return U((a&positive)>>1);}
static int high(U a){return 31-__builtin_clz(a);}
static M product(M a,M b){
    M z=0;
    while(b){
        if(b&1)z^=a;
        b>>=1;a<<=1;
        if(a&bit(36))a^=all;
    }
    return z;
}
static M power(M a,int n){
    M z=1;
    while(n){if(n&1)z=product(z,a);a=product(a,a);n>>=1;}
    return z;
}
struct Color {
    M d,e;
    Color rotated(int k)const{return {shift(d,k),shift(e,k)};}
    M equal(Color t)const{return all^((d^t.d)|(e^t.e));}
    U both()const{return narrow(all^(d|e));}
    U diff()const{return narrow(d^e);}
};
static Color tab[Q];
static vector<pair<int,int>> firsts;
static U pairbit[19];
void init(){
    M gen=47244640308ULL;
    if(gen&bit(36))gen^=all;
    for(int d:{3,7,19,73})require(power(gen,Q/d)!=1);
    vector<bool> used(Q+1);
    // Start with the reciprocal generator.
    gen=power(gen,Q-1);
    M z=1;
    for(int j=0;j<Q;j++){
        M w=odd(z)?all^z:z;
        U h=narrow(w);
        require(!used[h]&&h&&!(w&1));
        for(int t=1;t<=18;t++)require(((w>>t)^(w>>(37-t)))%2==0);
        used[h]=true;
        tab[j].d=w;tab[j?Q-j:0].e=w;
        z=product(gen,z);
    }
    require(z==1);
    for(int j=0;j<Q;j++){
        int a=j,step=0;
        do{a=a*2%Q;step++;}while(a!=j&&min(a,Q-a)>j);
        if(a!=j&&min(a,Q-a)<j)continue;
        firsts.push_back({j,(j?2*step:1)});
    }
    int total=0;
    for(auto v:firsts)total+=v.second;
    require(total==Q&&firsts.size()==7316);
    for(int d=1;d<=18;d++){
        int u=19*d%37;
        pairbit[d]=U(1)<<(min(u,37-u)-1);
    }
}

// In a signed row count each pair of equal-colour endpoints once.
// For a change at j and -j remove the edge from -d/2 to d/2.
struct ATest {
    Color A,pos[19],neg[19];
    U projections[19]{};
    U rhs=0;
    int nullity=0;
    U project(U v)const{
        U a=0;
        for(int k=0;k<nullity;k++)a=a*2+odd(v&projections[k]);
        return a;
    }
    void init(Color a){
        A=a;
        int size=count(a.both());
        M base=(a.d^a.e)&~positive;
        base|=size&1;
        U target=U(size/2%2)<<18;
        M q[19]{};
        q[18]=a.both()|bit(36);
        for(int d=1;d<=18;d++){
            pos[d]=a.rotated(d);
            neg[d]=a.rotated(37-d);
            M edges=a.equal(neg[d]);
            int val=count(edges)-2*count(edges&(base^shift(base,37-d)));
            require((val+1)%4==0);
            if((val+1)/4%2)target|=1u<<(d-1);
            U row=narrow(edges^shift(edges,d))^pairbit[d];
            q[d-1]=row|bit(18+d-1);
        }
        int h=19;
        for(int i=17;i>=0;i--){
            int k=h-1;
            while(k>=0&&!(q[k]&bit(i)))k--;
            if(k<0)continue;
            M p=q[k];q[k]=q[--h];
            for(int t=0;t<h;t++)if(q[t]&bit(i))q[t]^=p;
        }
        for(int k=0;k<h;k++){
            require(!(q[k]&Q));
            projections[k]=U(q[k]>>18);
        }
        nullity=h;
        rhs=project(target);
    }
    bool images(Color x,vector<U>& out)const{
        Color b{all^A.d^x.d,all^A.e^x.e};
        // Solve the homogeneous equations on positive pairs after
        // adjoining the inhomogeneous parity on the two odd colours.
        U p[18]{},par=b.diff();
        if(!par)return false;
        p[high(par)]=par|(1u<<18);
        for(int d=1;d<=18;d++){
            U z=narrow(b.equal(pos[d])^b.equal(neg[d])
                    ^b.equal(b.rotated(d))^b.equal(b.rotated(37-d)))^pairbit[d];
            while(z&Q){
                int i=high(z&Q);
                if(!p[i]){p[i]=z;z=0;break;}
                z^=p[i];
            }
            if(z)return false;
        }
        // Encode the affine space of solutions to the row test.
        U variables[18]{};
        int dim=1;
        for(int i=0;i<18;i++){
            if(!p[i]){variables[i]=1u<<(dim++);continue;}
            U v=p[i]>>18;
            for(U w=p[i]&((1u<<i)-1);w;w&=w-1)v^=variables[__builtin_ctz(w)];
            variables[i]=v;
        }
        // At positive j the default sign is (-1)^(b_j + b'_j).
        // Moving to another solution flips exactly its indicated entries.
        U values[19]{};
        for(int d=1;d<=18;d++){
            M edges=b.equal(b.rotated(37-d));
            require(count(edges)%2);
            U row=narrow(edges^shift(edges,d));
            U v=U((count(edges)-1)/2%2)^odd(row&par);
            for(;row;row&=row-1)v^=variables[__builtin_ctz(row)];
            for(;v;v&=v-1)values[__builtin_ctz(v)]|=1u<<(d-1);
        }
        U v=odd(b.both());
        for(U row=b.both();row;row&=row-1)v^=variables[__builtin_ctz(row)];
        for(;v;v&=v-1)values[__builtin_ctz(v)]|=1u<<18;
        out.clear();
        out.push_back(project(values[0]));
        for(int i=1;i<dim;i++){
            U delta=project(values[i]);
            if(find(out.begin(),out.end(),out[0]^delta)!=out.end())continue;
            for(int k=int(out.size())-1;k>=0;k--)out.push_back(out[k]^delta);
        }
        sort(out.begin(),out.end());
        return true;
    }
};

void rangeTest(int lo,int hi,int d){
    require(0<=lo&&lo<hi&&hi<=int(firsts.size())&&d>0&&Q%d==0);
    auto tm=clock();M total=0,one=0,two=0,fp=0,sq=0;
    for(int k=lo;k<hi;k++){
        auto [a,w]=firsts[k];
        if(a%(Q/d))continue;
        ATest test;
        test.init(tab[a]);
        vector<U> R;
        map<vector<U>,M> hist;
        for(int i=0;i<Q;i+=Q/d)if(test.images(tab[i],R)){
            one+=w;
            M stamp=tab[i].d;
            for(auto v:R)stamp=stamp*100003+v;
            fp+=stamp;sq+=stamp*stamp;
            hist[R]++;
        }
        total+=M(w)*d*d;
        for(auto& [x,s]:hist)for(auto& [y,t]:hist){
            const auto& target=y;
            bool ok=any_of(x.begin(),x.end(),[&](U u){
                return find(target.begin(),target.end(),test.rhs^u)!=target.end();
            });
            if(ok)two+=w*s*t;
        }
    }
    cout<<"range "<<lo<<" "<<hi<<" "<<d<<" "<<total<<" "<<one<<" "<<two<<" "<<fp<<" "<<sq<<endl;
    cerr<<"cpu "<<double(clock()-tm)/CLOCKS_PER_SEC<<endl;
}
int main(){
    ios::sync_with_stdio(false);init();
    cout<<"catalogue "<<firsts.size()<<endl;
    int l,r,d;while(cin>>l>>r>>d)rangeTest(l,r,d);
    require(cin.eof());
}
