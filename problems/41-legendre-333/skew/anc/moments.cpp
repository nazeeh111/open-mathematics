// Test every non-invariant placement of the exceptional signs of a triple
// in the second word. The first word is unrestricted in this calculation.
// Input is a length-111 projection whose correlations must be fixed by 10.
#include <cstdint>
#include <ctime>
#include <map>
#include <utility>
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Phase = array<int,111>;
using Form = array<int,36>;
using Matrix = vector<vector<int>>;
int red(int v){return (v%3+3)%3;}
int next_site(int i,int h,int d){return 37*((i/37+h)%3)+(i+d)%37;}
Phase add(Phase a,const Phase& b,int k=1){
    for(int i=0;i<111;i++)a[i]=red(a[i]+k*b[i]);
    return a;
}

vector<int> eliminate(Matrix& a,int n){
    vector<int> pivots;
    for(int j=0;j<n;j++){
        int p=int(pivots.size()),k=p;
        while(k<int(a.size())&&!a[k][j])++k;
        if(k==int(a.size()))continue;
        swap(a[p],a[k]);
        int u=a[p][j];
        for(int& z:a[p])z=z*u%3;
        for(int i=0;i<int(a.size());i++)if(i!=p&&a[i][j]){
            int v=a[i][j];
            for(int k=j;k<int(a[i].size());k++)a[i][k]=red(a[i][k]-v*a[p][k]);
        }
        pivots.push_back(j);
    }
    return pivots;
}

using U=uint64_t;
struct F{
    U a=0,b=0; // bits with coefficient 1,2
    F operator-()const{return {b,a};}
    F operator+(F y) const{
        U m=~(a|b),n=~(y.a|y.b);
        return {(a&n)|(m&y.a)|(b&y.b),(b&n)|(m&y.b)|(a&y.a)};
    }
    F operator-(F y) const{return *this+(-y);}
    F mul(int c)const{return c==1?*this:c==2?-*this:F{};}
    int val(int j)const{return int((a>>j)&1)+2*int((b>>j)&1);}
    bool empty()const{return !(a|b);}
    void set(int j,int v){
        assert(v>=0&&v<=2&&val(j)==0&&j<64);
        a|=U(v==1)<<j;b|=U(v==2)<<j;
    }
};
F pack(Form h){F f;for(int j=0;j<36;j++)f.set(j,h[j]);return f;}
int pow3(int n){int a=1;while(n-->0)a*=3;return a;}

struct Problem{
    Phase R{};
    vector<Phase> offsets,steps,ker;
    vector<pair<int,int>> lags;

    void init(const string& code){
        assert(code.size()==111);
        for(int i=0;i<111;i++){
            int r=2*(code[i]-'0')-3;
            assert(abs(r)==1||abs(r)==3);
            R[37*(i%3)+i%37]=r;
        }
        int mixed=0;
        for(int t=0;t<3;t++){
            if(abs(R[37*t])==1)++mixed;
            for(int j=1;j<37;j++){
                int a=37*t+j,b=37*t+j*10%37,c=37*t+j*26%37;
                assert(R[a]==R[b]&&R[a]==R[c]);
                if(R[a]*R[a]!=1||a!=min({a,b,c}))continue;
                Phase u{},v{},w{};
                u[a]=u[b]=u[c]=v[b]=w[c]=1;
                offsets.push_back(u);steps.push_back(v);steps.push_back(w);
            }
        }
        assert(mixed==2&&(offsets.size()==24||offsets.size()==26));
        assert(abs(R[37])==1&&abs(R[74])==1&&abs(R[0])==3);
        for(int h=0;h<2;h++)for(int j=0,d=1;j<(h?12:6);j++,d=d*2%37)
            lags.push_back({h,d});
    }

    // Coefficients of the first and second powers of the phase difference.
    pair<Form,Form> moments(const Phase& a)const{
        Form L{},Q{};
        int k=0;
        for(auto [h,d]:lags){
            int x[3]{},y[3]{};
            for(int z=0;z<3;z++,d=d*10%37)for(int i=0;i<111;i++){
                int j=next_site(i,h,d);
                int v=a[j]-a[i]-(i/37+h>=3);
                int m=R[i]*R[j];
                x[z]+=m*v;
                y[z]+=m*v*v;
            }
            for(int z=1;z<3;z++){
                L[k]=red(x[z]-x[0]);Q[k]=red(y[z]-y[0]);k++;
            }
        }
        return {L,Q};
    }

    void linear(){
        assert((moments(Phase{})==pair<Form,Form>{}));
        for(auto a:offsets)assert((moments(a)==pair<Form,Form>{}));
        Matrix M(36,vector<int>(steps.size()));
        for(int j=0;j<int(steps.size());j++){
            Form f=moments(steps[j]).first;
            for(int i=0;i<36;i++)M[i][j]=f[i];
        }
        auto pivots=eliminate(M,int(steps.size()));
        assert(pivots.size()==36);
        for(int i=0;i<int(steps.size());i++){
            if(find(pivots.begin(),pivots.end(),i)!=pivots.end())continue;
            Phase v=steps[i];
            for(int j=0;j<36;j++)v=add(v,steps[pivots[j]],-M[j][i]);
            assert(moments(v).first==Form{});ker.push_back(v);
        }
        assert(ker.size()==steps.size()-36);
    }


    int n=0,k=0;
    struct Block{F col[26],q,lin[8];};
    F linearQ[16],crossQ[16][16],polar[16][26];
    vector<Block> lower,upper;
    void setup(){
        n=offsets.size();k=ker.size()/2;
        assert(k==6||k==8);
        auto q=[this](Phase a){return pack(moments(a).second);};
        for(int x=0;x<2*k;x++){
            Phase a=ker[x];F v=q(a);
            for(int j=0;j<=x;j++){
                F d=q(add(a,ker[j]))-v-q(ker[j]);
                if(j<x)crossQ[x][j]=crossQ[j][x]=d;
                else{
                    crossQ[x][x]=-d;
                    linearQ[x]=v+d;
                }
            }
            for(int j=0;j<n;j++)polar[x][j]=q(add(a,offsets[j]))-v;
        }
        for(int t:{0,k}){
            auto& group=t?upper:lower;
            group.resize(pow3(k));
            for(int a=0;a<pow3(k);a++){
                auto& u=group[a];int dig[8];
                for(int m=a,i=0;i<k;i++,m/=3){
                    int c=dig[i]=m%3;if(!c)continue;
                    int x=i+t;
                    for(int j=0;j<n;j++)u.col[j]=u.col[j]+polar[x][j].mul(c);
                    u.q=u.q+linearQ[x].mul(c)+crossQ[x][x];
                    for(int j=0;j<i;j++)u.q=u.q+crossQ[x][j+t].mul((c*dig[j])%3);
                    if(!t)for(int j=0;j<k;j++)u.lin[j]=u.lin[j]+crossQ[x][j+k].mul(c);
                }
            }
        }
    }
    Phase base(int v)const{
        Phase p{};
        for(int i=0;v;v/=3,i++){
            for(int r=v%3;r>0;r--)p=add(p,ker[i]);
        }
        return p;
    }
    U total=0,hit=0,assign=0,exact=0;
    map<int,U> matches;
    void test(const Phase& d){
        ++assign;
        auto [l,q]=moments(d);assert(l==Form{}&&q==Form{});
        // Reconstruct all 333 signs in the original cyclic order.
        array<int,333> m{};
        string word;
        for(int i=0;i<333;i++){
            int z=37*(i%3)+i%37,b=R[z];
            m[i]=abs(b)==3?b/3:((i%9)/3==d[z]?-b:b);
            word+=m[i]==1?'+':'-';
        }
        int sum=0;for(int x:m)sum+=x;assert(sum==1);
        int corr[333]{};
        for(int j=0;j<333;j++){
            for(int i=0;i<333;i++)corr[j]+=m[i]*m[(i+j)%333];
            if(j%37&&j*10%333<j&&corr[j]!=corr[j*10%333])return;
        }
        ++exact;cout<<"candidate "<<word<<'\n';
    }
    void expand(Phase p,const Matrix& M,const vector<int>& piv,int idx){
        if(idx==n){
            for(int j=0;j<int(piv.size());j++)
                for(int i=M[j][n];i>0;i--)p=add(p,offsets[piv[j]]);
            test(p);return;
        }
        if(find(piv.begin(),piv.end(),idx)!=piv.end()){
            expand(p,M,piv,idx+1);return;
        }
        Matrix N=M;
        for(int c=0;c<3;c++){
            expand(p,N,piv,idx+1);
            p=add(p,offsets[idx]);
            for(int j=0;j<int(piv.size());j++)N[j][n]=red(N[j][n]-M[j][idx]);
        }
    }
    void exact_check(int mask,F *cols,F q,int rank){
        Phase p=base(mask);
        auto [l,r]=moments(p);assert(l==Form{});
        Matrix M(36,vector<int>(n+1));
        for(int j=0;j<n;j++){
            auto z=moments(add(p,offsets[j])).second;
            for(int i=0;i<36;i++){
                M[i][j]=red(z[i]-r[i]);
                assert(M[i][j]==cols[j].val(i));
            }
        }
        for(int i=0;i<36;i++){
            M[i][n]=red(-r[i]);assert(q.val(i)==r[i]);
        }
        auto piv=eliminate(M,n);
        assert(int(piv.size())==rank);
        for(int i=rank;i<36;i++)assert(!M[i][n]);
        expand(p,M,piv,0);
    }
    void run(int lo,int hi){
        int lim=pow3(k);
        assert(0<=lo&&lo<hi&&hi<=lim);
        for(int a=lo;a<hi;a++){
            auto& A=upper[a];int dig[8];
            for(int z=a,i=0;i<k;i++,z/=3)dig[i]=z%3;
            for(int b=int(!a);b<lim;b++){
                auto& B=lower[b];++total;
                F q=A.q+B.q;
                for(int i=0;i<k;i++)q=q+B.lin[i].mul(dig[i]);
                F cols[26],piv[36]{};int rank=0;
                for(int j=0;j<n;j++){
                    F f=cols[j]=A.col[j]+B.col[j];
                    while(!f.empty()){
                        int t=__builtin_ctzll(f.a|f.b);
                        if(f.val(t)==2)f=-f;
                        if(piv[t].empty()){
                            piv[t]=f;++rank;break;
                        }
                        f=f-piv[t];
                    }
                }
                auto e=q;
                while(!e.empty()){
                    int t=__builtin_ctzll(e.a|e.b);
                    if(piv[t].empty())break;
                    e=e.val(t)==2?e+piv[t]:e-piv[t];
                }
                if((a*lim+b)%16381==1){
                    auto x=base(a*lim+b);
                    for(int j=0;j<n;j++)for(int c=(a+b+7*j*j)%3;c;c--){
                        x=add(x,offsets[j]);q=q+cols[j];
                    }
                    auto [ll,qq]=moments(x);assert(ll==Form{}&&(pack(qq)-q).empty());
                    q=A.q+B.q;for(int i=0;i<k;i++)q=q+B.lin[i].mul(dig[i]);
                }
                if(e.empty()){
                    ++hit;++matches[rank];exact_check(a*lim+b,cols,q,rank);
                }
            }
        }
        assert(total==U((hi-lo)*lim-(lo==0)));
        for(auto [rank,c]:matches)cout<<"systems "<<rank<<" "<<c<<"\n";
        cout<<"totals "<<n<<" "<<lo<<" "<<hi<<" "<<total<<" "<<hit<<" "<<assign<<" "<<exact<<endl;
        cerr<<"CPU "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
};
int main(){
    int l,r;string word;cin>>l>>r>>word;assert(cin);
    Problem p;p.init(word);p.linear();p.setup();p.run(l,r);
}
