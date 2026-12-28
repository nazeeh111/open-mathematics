// A linear functional of the exact autocorrelation errors.
// Only the input pair needs a multiplier.
#include <algorithm>
#include <array>
#include <cassert>
#include <ctime>
#include <iostream>
#include <vector>
#include <string>
#include <cstdlib>
using namespace std;
constexpr int n=333,L=56,H=113,R=768;
using W=array<int,L>;
int orbitId[n],unit,site[H],sz[H],lag[L][6],num[L];
void setup(int g){
    unit=g;
    int a=0,b=0;
    for(int i=0;i<n;i++){
        int x=i*g%n,y=x*g%n;
        assert(y*g%n==i);
        if(i>min(x,y))continue;
        assert(a<H);
        orbitId[i]=orbitId[x]=orbitId[y]=a;sz[a]=(x==i?1:3);site[a++]=i;
        if(i&&i<=min({n-i,n-x,n-y})){
            assert(b<L);
            int d=0;
            for(int j=0;j<sz[a-1];j++){
                lag[b][d++]=x;lag[b][d++]=n-x;
                x=x*g%n;
            }
            num[b++]=d;
        }
    }
    assert(a==H&&b==L);
}
struct Trial{
    int x[2][n];
    W e{},w{},M[2*H]{};
    int ids[4][H]{},len[4]{},score[2*H]{};
    void initialize(string a,string b){
        for(int r:{0,1}){
            const string& s=r?b:a;
            assert(s.size()==n);
            int u[n],t=0;
            for(int i=0;i<n;i++){
                assert((s[i]=='+'||s[i]=='-')&&s[i]==s[unit*i%n]);
                t+=(x[r][i]=u[i]=s[i]=='+'?1:-1);
            }
            assert(t==1);
            for(int i=0;i<H;i++){
                int x=site[i],k=r*H+i,c=u[x],g=2*r+(c<0);
                ids[g][len[g]++]=k;
                for(int j=0;j<L;j++){
                    int v=0;
                    for(int m=0;m<num[j];m++){
                        int y=x+lag[j][m];
                        if(y>=n)y-=n;
                        v+=u[y];
                    }
                    M[k][j]=v*c;
                }
            }
        }
        int total=0;
        for(int j=0;j<L;j++){
            int v=2*num[j];
            for(int i=0;i<2*H;i++)v+=M[i][j]*sz[i%H];
            assert(v%(12*num[j])==0);
            total+=v;
            e[j]=v/(12*num[j]);
            w[j]=R*((v>0)-(v<0));
        }
        assert(!total);
    }
    int test(int K,int step,int row=-1){
        int mass=0;
        for(int j=0;j<L;j++)mass+=w[j]*e[j]*num[j]*3;
        for(int i=0;i<2*H;i++){
            int v=0;
            for(int j=0;j<L;j++)v+=w[j]*M[i][j];
            score[i]=v;
        }
        int prefix[4][21]{},sel[4][20]{};
        for(int t=0;t<4;t++){
            int m=min(K/2,len[t]);
            auto better=[&](int i,int j){return score[i]>score[j]||(score[i]==score[j]&&i<j);};
            partial_sort(ids[t],ids[t]+m,ids[t]+len[t],better);
            int z=0;
            for(int l=0;l<m&&z<K/2;l++){
                int p=ids[t][l];
                for(int h=0;h<sz[p%H]&&z<K/2;h++){
                    prefix[t][z+1]=prefix[t][z]+score[p];
                    sel[t][z++]=p;
                }
            }
            assert(z==K/2);
        }
        int g=0,f1=0,f2=0;
        for(int r=1;r<=K/2;r++)for(int i=0;i<=r;i++){
            int j=r-i;
            if(row>=0 && (r!=K/2||i!=row))continue;
            int val=prefix[0][i]+prefix[1][i]+prefix[2][j]+prefix[3][j];
            val+=R*(2*i*(2*i-1)+2*j*(2*j-1));
            if(val>g){g=val;f1=i;f2=j;}
        }
        if(mass>g||!step)return mass-g;
        W grad;
        for(int j=0;j<L;j++)grad[j]=3*e[j]*num[j];
        for(int t=0;t<4;t++)for(int l=0;l<(t<2?f1:f2);l++){
            const auto& v=M[sel[t][l]];
            for(int j=0;j<L;j++)grad[j]-=v[j];
        }
        for(int j=0;j<L;j++)w[j]=clamp(w[j]+step*grad[j],-R,R);
        return mass-g;
    }
    // Choose changed sites by their current contribution. At each step
    // the order is fixed before branching, so including the first remaining
    // changed site partitions all completions without an orbit assumption.
    long long nodes=0;
    using Scores=array<int,2*n>;
    using Orders=array<vector<int>,4>;
    int y[2*n],Lw[n];
    using Counts=array<int,4>;
    bool no_set(Scores& p,Orders order,Counts cnt,int need,long long limit){
        ++nodes;
        if(nodes>limit)return false;
        int cap=0,focus=-1,maxr=0;
        for(int f=0;f<4;f++)if(cnt[f]){
            int t=cnt[f];
            auto& v=order[f];
            if(int(v.size())<t)return true;
            partial_sort(v.begin(),v.begin()+t,v.end(),[&](int i,int j){
                return p[i]>p[j]||(p[i]==p[j]&&i<j);
            });
            for(int i=0;i<t;i++)cap+=p[v[i]];
            if(t>maxr){focus=f;maxr=t;}
        }
        for(int t:{cnt[0]+cnt[1],cnt[2]+cnt[3]})cap+=R*t*(t-1);
        if(cap<need)return true;
        if(focus<0)return false;
        auto& v=order[focus];
        sort(v.begin(),v.end(),[&](int i,int j){
            return p[i]>p[j]||(p[i]==p[j]&&i<j);
        });
        int t=cnt[focus]--;
        int nx=cnt[focus^1]+cnt[focus];
        while(int(v.size())>=t&&cap>=need){
            int i=v[0];
            cap-=p[i];
            if(int(v.size())>t)cap+=p[v[t]];
            v.erase(v.begin());
            if(nx)for(int k:{focus,focus^1})if(cnt[k])for(int j:order[k]){
                p[j]-=2*y[i]*y[j]*Lw[(n+j-i)%n];
            }
            if(!no_set(p,order,cnt,need-p[i],limit))return false;
            if(nx)for(int k:{focus,focus^1})if(cnt[k])for(int j:order[k]){
                p[j]+=2*y[i]*y[j]*Lw[(n+j-i)%n];
            }
        }
        return true;
    }
    bool branch(int k,int first,long long maxnodes){
        test(k,0,first);
        nodes=0;
        Scores p;
        Orders o;
        int target=0;
        for(int j=0;j<L;j++){
            target+=3*w[j]*e[j]*num[j];
            for(int a=0;a<num[j];a++)Lw[lag[j][a]]=w[j];
        }
        for(int t=0;t<2;t++)for(int r=0;r<n;r++){
            int i=t*n+r;
            y[i]=x[t][r];
            o[2*t+(y[i]<0)].push_back(i);
            p[i]=score[H*t+orbitId[r]];
        }
        int b=k/2-first;
        return no_set(p,o,{first,first,b,b},target,maxnodes);
    }
    int attempt(int k,int rounds,int row=-1){
        int best=-100000000;W picked=w;
        for(int t=0;t<=rounds;t++){
            W cur=w;int v=test(k,t<4?15:t<14?8:t<36?4:t<80?2:1,row);
            if(v>0)return t;
            if(v>best){best=v;picked=cur;}
        }
        w=picked;test(k,0,row);
        return best-1;
    }
};
// A record starts with a single bound for sizes through b. For each
// larger even size it gives one bound per split of the two quotas.
struct Record{
    int kind;
    W w;
    void print()const{
        cout<<" "<<kind;
        if(kind)for(int x:w)cout<<" "<<x;
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int z,i,h;string a,b;
    constexpr int radius=16;
    while(cin>>z>>i>>h>>a>>b){
        assert(h==121||h==232);
        if(h!=unit)setup(h);
        Trial t{};t.initialize(a,b);
        W init=t.w;
        Record common{0,{}};
        vector<Record> by_size[radius/2+1];
        int start=radius;
        for(;start>=2;start-=2){
            t.w=init;
            if(t.attempt(start,140)>=0){
                common={t.w==init?0:1,t.w};
                break;
            }
            for(int r=0;r<=start/2;r++){
                t.w=init;
                int s=t.attempt(start,140,r);
                int kind=t.w==init?0:1;
                if(s<0){
                    kind=t.branch(start,r,500000)?2:3;
                    if(kind==3)cerr<<"unresolved "<<z<<" "<<i<<" "<<start<<" "<<r<<" "<<t.nodes<<"\n";
                }
                by_size[start/2].push_back({kind,t.w});
            }
        }
        cout<<z<<" "<<i<<" "<<start;
        if(start)common.print();
        for(int j=start/2+1;j<=radius/2;j++)for(auto&v:by_size[j])v.print();
        cout<<"\n";
    }
    assert(cin.eof());
}
