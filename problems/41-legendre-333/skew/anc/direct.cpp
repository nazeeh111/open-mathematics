// A second recovery test, from the 333 signs and their integer correlations.
// Independently choose the coordinates inside a triple. Build all coefficient
// matrices by ordinary differences of direct sign sums. Eliminate by rows.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <cstdint>
#include <ctime>
#include <string>
#include <vector>
using namespace std;
using A=array<int,111>;
using W=array<int,333>;
using R=array<int,36>;
using U=uint32_t;
using LL=uint64_t;
using M=vector<vector<int>>;
int norm3(int a){return (a%3+3)%3;}
int p3(int n){int r=1;while(n-->0)r*=3;return r;}
A mix(A a,const A&b,int v=1){for(int i=0;i<111;i++)a[i]=norm3(a[i]+v*b[i]);return a;}
vector<int> echelon(M&b,int n){
    vector<int> piv;
    for(int j=n-1;j>=0;j--){
        int k=int(piv.size()),u=k;
        while(u<int(b.size())&&!b[u][j])++u;
        if(u==int(b.size()))continue;
        swap(b[k],b[u]);
        int m=b[k][j];for(int &v:b[k])v=v*m%3;
        for(int r=0;r<int(b.size());r++)if(r!=k&&b[r][j]){
            int c=b[r][j];
            for(int i=0;i<int(b[r].size());i++)b[r][i]=norm3(b[r][i]-c*b[k][i]);
        }
        piv.push_back(j);
    }
    return piv;
}
struct B{U one=0,two=0;};
inline B add(B a,B b){
    U x=(~(a.one|a.two)),y=(~(b.one|b.two));
    return {(a.one&y)|(x&b.one)|(a.two&b.two),(a.two&y)|(x&b.two)|(a.one&b.one)};
}
inline B neg(B a){return {a.two,a.one};}
inline B by(B a,int c){return c==1?a:c==2?neg(a):B{};}
inline void put(B& v,int k,int c){
    if(c==1)v.one|=1u<<k;
    if(c==2)v.two|=1u<<k;
}
struct Bits{LL one=0,two=0;};
Bits operator+(Bits a,Bits b){
    LL x=~(a.one|a.two),y=~(b.one|b.two);
    return {(a.one&y)|(x&b.one)|(a.two&b.two),(a.two&y)|(x&b.two)|(a.one&b.one)};
}
Bits operator-(Bits a,Bits b){return a+Bits{b.two,b.one};}
Bits times(Bits a,int c){return c==1?a:c==2?Bits{a.two,a.one}:Bits{};}
Bits encode(const R&r){
    Bits z;
    for(int i=0;i<36;i++){
        if(r[i]==1)z.one|=LL(1)<<i;
        if(r[i]==2)z.two|=LL(1)<<i;
    }
    return z;
}
int get(Bits b,int i){return int((b.one>>i)&1)+2*int((b.two>>i)&1);}
int get(B b,int i){return int((b.one>>i)&1)+2*int((b.two>>i)&1);}
int lag(const W&a,int s){
    int t=0;
    for(int i=0;i+s<333;i++)t+=a[i]*a[i+s];
    for(int i=333-s;i<333;i++)t+=a[i]*a[i+s-333];
    return t;
}
struct System{
    A a{};
    int n=0,k=0;
    vector<A> orbits,steps,basis;
    vector<int> lags;
    struct Combo{B row[36]{};Bits y,z[8];};
    vector<Combo> left,right;
    W signs(const A& x) const{
        W w{};
        for(int i=0;i<333;i++){
            int j=i%111;
            w[i]=(a[j]==3||a[j]==-3)?a[j]/3:(((i/3)%3==x[j])?-a[j]:a[j]);
        }
        return w;
    }
    R delta(const W&w,int h) const{
        R v{};
        for(int i=0;i<36;i++){
            int s=(lags[i]+h)%333;
            v[i]=norm3(lag(w,s)-lag(w,s*10%333));
        }
        return v;
    }
    R linear(A x)const{
        W w=signs(x);
        R l=delta(w,111),j=delta(w,0);
        for(int i=0;i<36;i++)l[i]=norm3(l[i]-j[i]);
        return l;
    }
    Bits q(A x)const{return encode(delta(signs(x),0));}
    void init(string line){
        assert(line.size()==111);
        for(int i=0;i<111;i++){
            a[i]=2*(line[i]-'0')-3;
            assert(abs(a[i])==3||abs(a[i])==1);
        }
        for(int i=0;i<111;i++){
            int j=10*i%111,h=100*i%111;
            assert(a[i]==a[j]&&a[i]==a[h]);
            if(i!=j&&i==min({i,j,h})){
                if(abs(a[i])==1){
                    A offset{},u{},v{};offset[i]=offset[j]=offset[h]=1;
                    u[i]=2;v[h]=1;
                    orbits.push_back(offset);steps.push_back(u);steps.push_back(v);
                }
                if(i<111-i&&i<111-j&&i<111-h){
                    lags.push_back(i);lags.push_back(10*i%333);
                }
            }
        }
        assert(abs(a[0])==3&&abs(a[37])==1&&abs(a[74])==1&&lags.size()==36);
        n=int(orbits.size());assert(n==24||n==26);
        M rows(36,vector<int>(2*n));
        assert(linear(A{})==R{});
        for(int j=0;j<n;j++)assert(linear(orbits[j])==R{});
        for(int j=0;j<2*n;j++){
            auto f=linear(steps[j]);
            for(int i=0;i<36;i++)rows[i][j]=f[i];
        }
        auto piv=echelon(rows,2*n);
        assert(piv.size()==36);
        for(int j=0;j<2*n;j++)if(find(piv.begin(),piv.end(),j)==piv.end()){
            A d=steps[j];
            for(int i=0;i<36;i++)d=mix(d,steps[piv[i]],-rows[i][j]);
            assert(linear(d)==R{});
            basis.push_back(d);
        }
        k=n-18;
        assert(int(basis.size())==2*k);
        // Evaluate the two parts of the kernel separately. Each row of
        // the offset system is linear in the kernel coordinates.
        Bits plus[16]{},cross[16][16]{},squared[16]{};
        B coeff[16][36]{};
        for(int i=0;i<2*k;i++){
            auto d=basis[i];plus[i]=q(d);
            auto minus=q(mix(d,d));
            squared[i]=Bits{}-plus[i]-minus;
            for(int j=0;j<i;j++)cross[i][j]=cross[j][i]=q(mix(d,basis[j]))-plus[i]-plus[j];
            for(int j=0;j<n;j++){
                auto b=q(mix(d,orbits[j]))-plus[i];
                for(int t=0;t<36;t++)put(coeff[i][t],j,get(b,t));
            }
        }
        for(int h:{0,k}){
            vector<Combo>&tab=h?right:left;
            tab.resize(p3(k));
            for(int mask=0;mask<p3(k);mask++){
                auto& x=tab[mask];
                int dig[8]{};
                for(int j=0,r=mask;j<k;j++,r/=3){
                    int i=j+h,c=dig[j]=r%3;
                    if(!c)continue;
                    x.y=x.y+times(plus[i],c);
                    if(c==2)x.y=x.y-squared[i];
                    for(int t=0;t<j;t++)x.y=x.y+times(cross[i][h+t],c*dig[t]%3);
                    for(int t=0;t<36;t++)x.row[t]=add(x.row[t],by(coeff[i][t],c));
                    if(h)for(int t=0;t<k;t++)x.z[t]=x.z[t]+times(cross[i][t],c);
                }
            }
        }
    }
    A word(int mask)const{
        A w{};
        for(int i=0;mask;i++,mask/=3)w=mix(w,basis[i],mask%3);
        return w;
    }
    int hits=0,valid=0;
    void confirm(int mask,const Combo&l,const Combo&r,Bits target,int rank){
        A w=word(mask);
        auto a=q(w);
        assert(a.one==target.one&&a.two==target.two&&linear(w)==R{});
        M m(36,vector<int>(n+1));
        for(int i=0;i<36;i++){
            for(int j=0;j<n;j++)m[i][j]=get(add(l.row[i],r.row[i]),j);
            m[i][n]=norm3(-get(target,i));
        }
        auto piv=echelon(m,n);
        assert(int(piv.size())==rank);
        for(int i=rank;i<36;i++)assert(!m[i][n]);
        ++hits;
        vector<int> non;
        for(int j=0;j<n;j++)if(find(piv.begin(),piv.end(),j)==piv.end())non.push_back(j);
        for(int u=0;u<p3(int(non.size()));u++){
            A v=w;int ctr=u;
            vector<int> rhs;
            for(int i=0;i<rank;i++)rhs.push_back(m[i][n]);
            for(int j:non){
                v=mix(v,orbits[j],ctr%3);
                for(int i=0;i<rank;i++)rhs[i]-=m[i][j]*(ctr%3);
                ctr/=3;
            }
            for(int i=0;i<rank;i++)v=mix(v,orbits[piv[i]],rhs[i]);
            auto b=signs(v);
            int first=0;
            for(int i=1;i<333;i++){
                int t=lag(b,i),f=lag(b,i*10%333);
                assert((t-f)%3==0);
                if(!first&&t!=f)first=i;
            }
            ++valid;
            cout<<"word "<<rank<<' '<<first<<' ';
            for(int z:b)cout<<(z==1?'+':'-');
            cout<<'\n';
        }
    }
    void run(int lo,int hi){
        int L=p3(k);
        assert(0<=lo&&lo<hi&&hi<=L);
        long long count=0;
        for(int base=lo;base<hi;base++)for(int tail=int(!base);tail<L;tail++){
            ++count;
            auto &l=left[tail],&r=right[base];
            Bits t=l.y+r.y;
            for(int j=0,v=tail;j<k;j++,v/=3)t=t+times(r.z[j],v%3);
            B piv[26]{};
            int rank=0;
            bool done=true;
            for(int i=0;i<36;i++){
                B w=add(l.row[i],r.row[i]);
                put(w,n,get(t,i));
                while(w.one|w.two){
                    int j=__builtin_ctz(w.one|w.two);
                    if(j==n){done=false;break;}
                    if((w.two>>j)&1)w=neg(w);
                    if(!(piv[j].one|piv[j].two)){piv[j]=w;rank++;break;}
                    w=add(w,neg(piv[j]));
                }
                if(!done)break;
            }
            if(done)confirm(base*L+tail,l,r,t,rank);
        }
        cout<<"checked "<<lo<<' '<<hi<<' '<<count<<' '<<hits<<' '<<valid<<endl;
        cerr<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
};
int main(){
    System s;string p;int a,b;cin>>p>>a>>b;assert(cin);
    s.init(p);s.run(a,b);
}
