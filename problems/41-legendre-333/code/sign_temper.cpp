// Exchange Monte Carlo on two full sign words. Every lag enters the objective.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
static void check(bool ok){if(!ok){cerr<<"failed exact check\n";exit(2);}}
static U seed;
static U rnd(){
    U v=(seed+=0x9e3779b97f4a7c15ULL);
    v=(v^(v>>30))*0xbf58476d1ce4e5b9ULL;
    v=(v^(v>>27))*0x94d049bb133111ebULL;
    return v^(v>>31);
}
static int below(int n){return int((uint64_t(uint32_t(rnd()))*unsigned(n))>>32);}
static double neglog(){return -log(double(1+(rnd()>>12))*0x1.0p-52);}
template<int n>
struct Candidate {
    static constexpr int m=n/2;
    static_assert(n%4==1||n%4==3);
    static constexpr int goal=(n-3)/2;
    using W=array<short,n>;
    using Pair=array<W,2>;
    using Sub=array<short,m+1>;
    alignas(64) short forward[2][2*n],back[2][2*n];
    Sub e{};
    int score=0;
    int get(int h,int i)const{return forward[h][i];}
    void put(int h,int i,int x){
        forward[h][i]=forward[h][i+n]=back[h][n-1-i]=back[h][2*n-1-i]=short(x);
    }
    int actual(int d)const{
        int total=-goal;
        for(int h:{0,1})for(int i=0;i<n;i++)total+=get(h,i)*get(h,i+d);
        return total;
    }
    Pair rows()const{
        Pair x;
        for(int h:{0,1})for(int i=0;i<n;i++)x[h][i]=short(1-2*get(h,i));
        return x;
    }
    void begin(const Pair& x){
        for(int h:{0,1})for(int i=0;i<n;i++){
            check(abs(x[h][i])==1);put(h,i,(1-x[h][i])/2);
        }
        score=0;
        for(int i=1;i<=m;i++){
            e[i]=short(actual(i));score+=e[i]*e[i];
        }
    }
    void verify(const Pair& init,int t)const{
        int val=0;
        for(int h:{0,1}){
            for(int i=0;i<t;i++){
                int sum=0;
                for(int j=i;j<n;j+=t){
                    int u=get(h,j);
                    check((u==0||u==1)&&get(h,j+n)==u&&back[h][n-1-j]==u&&back[h][2*n-1-j]==u);
                    sum+=1-2*u-init[h][j];
                }
                check(sum==0);
            }
        }
        for(int i=1;i<=m;i++){
            int u=actual(i);
            check(e[i]==u&&u==actual(n-i));
            val+=u*u;
        }
        check(score==val);
    }
    int proposal(int h,int a,int b,Sub& g)const{
        const short* f=forward[h];const short* r=back[h]+n-1;
        int c=0;
        for(int d=1;d<=m;d++){
            int y=e[d]+f[b+d]+r[d-b]-f[a+d]-r[d-a];
            g[d]=short(y);c+=y*y;
        }
        int s=abs(a-b);s=min(s,n-s);
        c+=1-2*g[s];g[s]--;
        return c;
    }
    void accept(int h,int a,int b,int v,const Sub& g){
        put(h,a,0);put(h,b,1);e=g;score=v;
    }
    bool move(int t,double temp){
        int h=below(2),a=below(n);
        int b=a%t+t*below(n/t);
        if(get(h,a)==get(h,b))return false;
        if(!get(h,a))swap(a,b);
        Sub g{};
        int v=proposal(h,a,b,g);
        if(v>score&&(temp<=0||v-score>temp*neglog()))return false;
        accept(h,a,b,v,g);return true;
    }
    // Exact local descent over all two-site exchanges preserving the specified columns.
    void minimize(int t){
        while(score>0){
            int best=score,h0=0,a0=0,b0=0;
            Sub g{},prev{};
            for(int h:{0,1})for(int i=0;i<n;i++)if(get(h,i)){
                for(int j=i%t;j<n;j+=t)if(!get(h,j)){
                    int q=proposal(h,i,j,g);
                    if(q<best){best=q;a0=i;b0=j;h0=h;prev=g;}
                }
            }
            if(best==score)return;
            accept(h0,a0,b0,best,prev);
        }
    }
};
template<int n>
void solve(int t,int r,int turns,int sweeps,int lo,int hi,U key){
    using C=Candidate<n>;using Pair=typename C::Pair;
    check(t>0&&n%t==0&&t<n&&r>=2&&r<=96&&turns>=0&&sweeps>=1&&lo>=1&&hi>lo);
    seed=key;
    Pair init;
    for(auto& a:init){
        string s;check(bool(cin>>s)&&s.size()==n);
        for(int i=0;i<n;++i){check(s[i]=='-'||s[i]=='+');a[i]=s[i]=='+'?1:-1;}
        check(accumulate(a.begin(),a.end(),0)==1);
    }
    vector<C> cand(r);vector<C*> slots(r);
    vector<double> temp(r);
    for(int i=0;i<r;i++){
        auto y=init;
        if(i)for(auto& row:y)for(int k=0;k<t;k++)for(int j=n/t-1;j>0;--j)
                 swap(row[k+t*j],row[k+t*below(j+1)]);
        cand[i].begin(y);slots[i]=&cand[i];
        temp[i]=lo*0.1*pow(double(hi)/lo,double(i)/(r-1));
    }
    C best=cand[0];
    U accepted=0,attempts=0,exchanges=0;
    int at=-1;
    auto update=[&](const C& v,int it){
        if(v.score>=best.score)return;
        best=v;at=it;
    };
    for(auto& c:cand){c.verify(init,t);update(c,-1);}
    int changes=0;
    for(int i=0;i<turns&&best.score;i++){
        for(int k=0;k<r&&best.score;k++){
            C& v=*slots[k];
            for(int j=0;j<sweeps&&best.score;j++){
                attempts++;
                if(v.move(t,temp[k])){
                    accepted++;update(v,i);
                }
            }
        }
        for(int k=i%2;k+1<r;k+=2){
            double z=(1./temp[k]-1./temp[k+1])*(slots[k+1]->score-slots[k]->score);
            if(z<=0||z<neglog()){swap(slots[k],slots[k+1]);exchanges++;}
        }
        if((i&511)==511){
            best.verify(init,t);
            for(auto& c:cand)c.verify(init,t);
            if(i-at>1500&&i%2048==2047){
                for(int k=0;k<r/3;k++){
                    *slots[k]=best;
                    for(int j=0;j<20+3*k;j++)slots[k]->move(t,1e9);
                    update(*slots[k],i);
                }
                changes++;
            }
        }
    }
    best.minimize(t);
    best.verify(init,t);
    for(auto& c:cand)c.verify(init,t);
    cout<<"full "<<n<<" "<<t<<" "<<key<<" "<<attempts<<" "<<accepted<<" "<<exchanges<<" "<<changes<<" "<<at<<" "<<best.score<<'\n';
    for(auto& a:best.rows()){for(int v:a)cout<<(v>0?'+':'-');cout<<"\n";}
    cout.flush();
}
int main(){
    int n,t,r,turns,steps,lo,hi;U seed0;
    while(cin>>n>>t>>r>>turns>>steps>>lo>>hi>>seed0){
        if(n==333)solve<333>(t,r,turns,steps,lo,hi,seed0);
        else if(n==37)solve<37>(t,r,turns,steps,lo,hi,seed0);
        else if(n==9)solve<9>(t,r,turns,steps,lo,hi,seed0);
        else check(false);
    }
}
