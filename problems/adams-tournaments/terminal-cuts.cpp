// Verify the small-cut theorem. Compile as C++17 with ordinary assertions.
// Supports refer to the fixed exterior path following an early terminal
// or preceding a late terminal. All simple cycles are taken up to rotation.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>

using namespace std;
using Mask=unsigned;
using Word=uint64_t;
using Rows=array<Mask,10>;
constexpr Mask bit(int v){return 1u<<v;}
int low(Mask x){return __builtin_ctz(x);}
int pop(Mask x){return __builtin_popcount(x);}
int first(Word m){return __builtin_ctzll(m);}

using Term=pair<Word,int>;
using Poly=vector<Term>;
struct Optimize {
    unordered_map<Word,int> coef;
    void add(Word m,int v){coef[m]+=v;}
    // Upper bound the maximum over binary assignments. If it exceeds
    // stop the return value is the exact maximum. A pure variable can
    // be fixed favorably. Branch both ways on a variable of mixed sign.
    int solve(const Poly& f,int constant,int stop){
        int up=constant;
        Word pos=0,neg=0;
        for(auto [m,v]:f)if(v>0)pos|=m,up+=v;else neg|=m;
        if(!pos||!neg||up<=stop)return up;
        Word pure=pos^neg,chosen=0;
        if(!pure){
            int accum[64]{};
            for(auto [m,v]:f)for(;m;m&=m-1)accum[first(m)]+=abs(v);
            chosen=Word(1)<<(max_element(accum,accum+64)-accum);
        }
        int out=stop;
        bool exact=false;
        for(int mode=0;mode<=int(!pure);mode++){
            Word off=pure?(pure&neg):(mode?0:chosen);
            Word on=pure?(pure&pos):(mode?chosen:0);
            Poly g;
            int c=constant;
            for(auto [m,v]:f)if(!(m&off)){
                Word next=m&~on;
                if(!next)c+=v;
                else g.emplace_back(next,v);
            }
            sort(g.begin(),g.end());
            int i=0;
            for(size_t j=0;j<g.size();){
                auto [m,v]=g[j++];
                while(j<g.size()&&g[j].first==m)v+=g[j++].second;
                if(v)g[i++]={m,v};
            }
            g.resize(i);
            int a=solve(g,c,out);
            if(a>out)exact=true,out=a;
        }
        return exact?out:stop;
    }
    int bound(int stop){
        Poly f;
        int c=0;
        for(auto [m,v]:coef)if(v){
            if(m)f.emplace_back(m,v);else c=v;
        }
        coef.clear();
        return solve(f,c,stop);
    }
};

struct Core {
    int p,q,n;
    Mask A,B,full;
    Rows base{},activeGraph{};
    Word linkBit[10][10]{};
    Optimize obj;
    vector<pair<int,int>> cut;
    int limit[64][32]{};
    explicit Core(int x,int y):p(x),q(y),n(x+y),A(bit(p)-1),B(bit(n)-bit(p)),full(bit(n)-1) {
        assert(p>=q&&p<=6&&q<=5&&n<=9);
    }
    // Every exceptional arc needs an actual two-step shortcut.
    bool admissible(){
        for(int i=p;i<n;i++)for(Mask h=base[i]&A;h;h&=h-1){
            int j=low(h);
            if(!(base[i]&~(base[j]|bit(j))))return false;
        }
        return true;
    }
    void dfs(int u,int end,Mask left,Mask need,Word req,int sign){
        Mask nx=activeGraph[u]&left;
        if((nx&bit(end))&&!(need&left&~bit(end)))obj.add(req|linkBit[u][end],sign);
        for(nx&=~bit(end);nx;nx&=nx-1){
            int v=low(nx);
            dfs(v,end,left^bit(v),need,req|linkBit[u][v],sign);
        }
    }
    // Required labels have a fixed nonempty path after an early vertex,
    // or before a late vertex. For a same-side link that touches such
    // a port use a separate variable. A forward cross link then always
    // exists, even when both its ends carry paths.
    int calc(Mask need,bool exact){
        bool possible=false;
        for(auto [u,v]:cut)if(!(need&(bit(u)|bit(v))))possible=true;
        if(!possible&&!exact)return 0;
        activeGraph=base;
        for(int j=0;j<n;j++)fill(linkBit[j],linkBit[j]+n,0);
        for(int i=0;i<n;i++)if(need&bit(i)){
            if(i<p){
                activeGraph[i]=full^bit(i);
                for(int j=0;j<p;j++)if(j!=i)
                    linkBit[i][j]=Word(1)<<(p*i+j);
            }else{
                for(int j=0;j<n;j++)if(j!=i){
                    activeGraph[j]|=bit(i);
                    if(j>=p)linkBit[j][i]=Word(1)<<(p*p+q*(i-p)+j-p);
                }
            }
        }
        for(auto [u,v]:cut){
            dfs(v,u,full^bit(v),need,0,-1);
            if(!(need&(bit(u)|bit(v)))){
                dfs(u,v,full^bit(u),need,0,1);
                if(!need)obj.add(0,-1);
            }
        }
        return obj.bound(exact?-1000000000:0);
    }

    using Sparse=vector<pair<int,int>>;
    using Cone=vector<Sparse>;
    // Coordinates of each nonnegative generator are multiplied by six.
    static Cone generators(int r,bool usePaths){
        Cone rays;
        if(usePaths){
            for(Mask triple=1;triple<bit(r);triple++)if(pop(triple)==3){
                Sparse ray{{0,6}};
                for(Mask t=triple;t;t=(t-1)&triple){
                    if(pop(t)==2)ray.emplace_back(t,2);
                    if(pop(t)==1)ray.emplace_back(t,6);
                }
                rays.push_back(ray);
            }
            for(int i=0;i<r;i++)for(Mask pair=1;pair<bit(r);pair++)
                if(pop(pair)==2&&!(pair&bit(i))){
                    Sparse ray{{int(bit(i)),6}};
                    for(Mask t=pair;t;t&=t-1)
                        ray.emplace_back(bit(i)|bit(low(t)),1);
                    rays.push_back(ray);
                }
        }
        for(Mask s=0;s<bit(r);s++)if(!usePaths || pop(s)>=2)
            rays.push_back({{int(s),6}});
        return rays;
    }
    bool checkProducts(bool useEarly){
        auto early=generators(p,useEarly), late=generators(q,true);
        for(const auto& g:early)for(const auto& h:late){
            int value=0;
            for(auto [s,u]:g)for(auto [t,v]:h)value+=u*v*limit[s][t];
            if(value>0 || (value==0 && g.front().first==0 && h.front().first==0))
                return false;
        }
        return true;
    }
    // First try the whole cut without inequalities on the path counts.
    bool pointwise(){
        if(calc(0,true)>=0)return false;
        for(Mask s=1;s<=full;s++)if(calc(s,false)>0)return false;
        return true;
    }
    // For the product comparison retain the true maxima per support.
    // Five or six early terminals may leave fewer exterior
    // labels. Try using only the three matched slots on the late side.
    int prove(){
        for(int i=0;i<(1<<p);i++)for(int j=0;j<(1<<q);j++){
            int value=calc(i|(j<<p),true);
            if(pop(i)>=2&&pop(j)>=2&&value>0)return 0;
            limit[i][j]=value;
        }
        if(checkProducts(false))return 2;
        if(p<=5 && checkProducts(true))return p<=4?3:4;
        return 0;
    }
    pair<int,Mask> certificate(){
        cut.clear();
        for(int i=p;i<n;i++)for(Mask s=base[i]&A;s;s&=s-1)
            cut.emplace_back(i,low(s));
        Mask whole=bit(int(cut.size()))-1;
        if(pointwise())return {1,whole};
        const auto original=cut;
        vector<Mask> masks{whole};
        // Favor deleting all incidences at a single endpoint.
        for(auto [u,v]:original)for(int label:{u,v}){
            Mask s=0;
            for(unsigned i=0;i<original.size();i++){
                auto [a,b]=original[i];
                if(a!=label&&b!=label)s|=bit(i);
            }
            if(s)masks.push_back(s);
        }
        for(int d=pop(whole)-1;d>0;d--)for(Mask v=1;v<whole;v++)
            if(pop(v)==d)masks.push_back(v);
        set<Mask> tried;
        for(Mask m:masks)if(tried.insert(m).second){
            cut.clear();
            for(Mask t=m;t;t&=t-1)cut.push_back(original[low(t)]);
            int mode=prove();
            if(mode)return {mode,m};
        }
        return {0,0};
    }
};

struct Census {
    int p,q,n,m;
    Mask A;
    uint64_t orientations=0,admitted=0,tested=0,failed=0,shapes=0;
    array<unsigned,5> modes{};
    unsigned partial=0;
    using Relabel=pair<Rows,bool>;
    vector<Relabel> automorphisms;
    explicit Census(int p_,int q_,int m_):p(p_),q(q_),n(p+q),m(m_),A(bit(p)-1){}
    // Each label must be incident and no two labels may cover the cut.
    bool eligible(const Rows& f){
        Mask covered=0;
        for(int i=p;i<n;i++){
            if(!f[i])return false;
            covered|=f[i];
        }
        if(covered!=A)return false;
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            bool left=false;
            for(int k=p;k<n;k++)if(i!=k&&j!=k&&(f[k]&~(bit(i)|bit(j))))left=true;
            if(!left)return false;
        }
        return true;
    }
    Mask permute(const Rows& f,const Rows& seq,bool flip)const{
        Mask out=0;
        for(int i=p;i<n;i++)for(int j=0;j<p;j++){
            int u=seq[flip?j:i],v=seq[flip?i:j];
            if(f[u]&bit(v))out|=bit(p*(i-p)+j);
        }
        return out;
    }
    // Increasing masks of the given Hamming weight, modulo side
    // permutations and (if p=q) swapping the sides with arc reversal.
    void groups(){
        set<Mask> seen;
        Rows seq{};iota(seq.begin(),seq.end(),0u);
        for(Mask x=bit(m)-1;x<bit(p*q);){
            if(!seen.count(x)){
                Rows f{};
                for(int i=0;i<q;i++)f[p+i]=(x>>(p*i))&A;
                if(eligible(f)){
                    automorphisms.clear();
                    do{do{
                        for(int z=0;z<=int(p==q);z++){
                            Rows t=seq;
                            if(z)rotate(t.begin(),t.begin()+p,t.begin()+n);
                            auto code=permute(f,t,z);
                            seen.insert(code);
                            if(code==x)automorphisms.emplace_back(t,bool(z));
                        }
                    }while(next_permutation(seq.begin()+p,seq.begin()+n));}
                    while(next_permutation(seq.begin(),seq.begin()+p));
                    orientationsIn(f);
                }
            }
            Mask c=x&-x,y=x+c;
            x=y+(((y^x)/c)>>2);
        }
    }
    // Keep a minimum encoding under symmetries of the incidence set.
    void orientationsIn(const Rows& f){
        ++shapes;
        int d=p*(p-1)/2+q*(q-1)/2;
        Core x(p,q);
        for(int j=0;j<q;j++){
            x.base[p+j]=f[p+j];
            for(int i=0;i<p;i++)if(!(f[p+j]&bit(i)))x.base[i]|=bit(p+j);
        }
        for(Mask s=0;s<bit(d);s++){
            ++orientations;
            for(int i=0,k=0;i<n;i++){
                x.base[i]&=i<p?~A:A;
                for(int j=(i<p?0:p);j<i;j++,k++){
                    if(s&bit(k))x.base[i]|=bit(j);
                    else x.base[j]|=bit(i);
                }
            }
            if(!x.admissible())continue;
            ++admitted;
            bool best=true;
            for(auto [t,z]:automorphisms){
                Mask word=0;
                for(int i=0,k=0;i<n;i++)for(int j=(i<p?0:p);j<i;j++,k++)
                    if(bool(x.base[t[i]]&bit(t[j]))!=z)word|=bit(k);
                if(word<s){best=false;break;}
            }
            if(!best)continue;
            ++tested;
            auto [method,witness]=x.certificate();
            ++modes[method];
            if(!method)++failed;
            if(pop(witness)!=m)++partial;
            if(method==0||method==4||pop(witness)!=m){
                cout<<"core";
                for(int i=0;i<n;i++)cout<<" "<<x.base[i];
                cout<<" method "<<method<<" subset "<<witness<<endl;
            }
        }
    }
    unsigned run(){
        groups();
        cout<<"edges "<<m<<" sides "<<p<<" "<<q
            <<" incidence "<<shapes<<" orientations "<<orientations
            <<" admissible "<<admitted<<" distinct "<<tested<<" methods";
        for(int i=1;i<=4;i++)cout<<" "<<modes[i];
        cout<<" proper subsets "<<partial<<" failures "<<failed<<endl;
        return failed;
    }
};

int main(){
    unsigned failures=0;
    for(int k=5;k<=7;k++)
        for(int p=3;p<=6;p++)for(int q=3;q<=p&&p+q<=k+1+int(k==7);q++)
            failures+=Census(p,q,k).run();
    return failures?1:0;
}
