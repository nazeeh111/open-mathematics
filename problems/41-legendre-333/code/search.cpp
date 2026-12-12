// One deterministic search shard. Read two lines of signs on stdin.
// argv: unit, mode (free, fiber or axes), seed, steps. An exact external
// verifier must check both returned rows even when the objective reaches 0.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int N=333;
using Row=array<int,N>;
using Two=array<Row,2>;
static Two x,best;
static U state;
static U next_number() {
    U z=(state+=0x9e3779b97f4a7c15ULL);
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;
    return z^(z>>31);
}
static int pick(int n){return int(next_number()%n);}
static void need(bool x){if(!x){cerr<<"invalid search state or parameters\n";exit(1);}}
static int lag(int i,int j){int d=abs(i-j);return min(d,N-d);}
static int error(const Two& rows,int s) {
    int r=-165;
    for(auto& a:rows)for(int i=0;i<N;++i)r+=a[i]*a[(i+s)%N];
    return r;
}
struct Fiber {
    int j,sgn,k; // base index, exceptional bit and coordinate
};
int main(int argc,char** argv) {
    need(argc==5);
    int h=atoi(argv[1]),steps=atoi(argv[4]);
    string mode=argv[2];state=strtoull(argv[3],nullptr,10);
    bool free_move=mode=="free",axes=mode=="axes";
    need(h==1||h==121||h==211);
    need((free_move&&h==1)||(!free_move&&h!=1&&(axes||mode=="fiber")));
    need(steps>=100&&steps<=100000000);
    vector<Fiber> sites[2],fixed[2];
    for(int r=0;r<2;++r) {
        string s;
        cin>>s;need(s.size()==N);
        for(int i=0;i<N;++i){
            need(s[i]=='+'||s[i]=='-');
            x[r][i]=s[i]=='-';
        }
        need(accumulate(x[r].begin(),x[r].end(),0)==166);
        for(int i=0;i<N;++i)need(x[r][i]==x[r][h*i%N]);
        if(!free_move)for(int j=1;j<37;++j) {
            if(j>j*h%37||j>j*h*h%37)continue;
            for(int t=0;t<3;++t) {
                int base=(37*t+297*j)%N;
                int u=0;
                for(int q=0;q<3;++q)u+=x[r][(base+111*q)%N];
                if(u==0||u==3)continue;
                int k=0;while(x[r][(base+111*k)%N]!=(u==1))++k;
                (t?sites[r]:fixed[r]).push_back({base,u==1,k});
            }
        }
        if(!free_move)need(!sites[r].empty());
    }
    auto original=x;
    int shifts[167]={},res[167]={},n=0;
    for(int s=1;s<=166;++s) {
        if(s>lag(0,h*s%N)||s>lag(0,h*h*s%N))continue;
        shifts[n++]=s;res[s]=error(x,s);
    }
    // Minimize the sum over representatives. For axes the nonunit lag
    // objective is primary. A zero of that objective is only a partial result.
    auto loss=[&](int s,int z){return axes&&gcd(s,N)==1?0:z*z;};
    int cost=0;
    for(int t=0;t<n;++t)cost+=loss(shifts[t],res[shifts[t]]);
    int record=cost,accepted=0;
    best=x;
    for(int it=0;it<steps&&record;++it){
        int r=pick(2);
        auto& v=x[r];
        int flip[12],nf=0;
        Fiber *p=nullptr,*q=nullptr;
        int to=0,other=0;
        if(free_move) {
            int a=pick(N),b=pick(N);
            while(v[a]==v[b])b=pick(N);
            flip[0]=a;flip[1]=b;nf=2;
        }else{
            if(pick(5)==0&&fixed[r].size()>=2) {
                p=&fixed[r][pick(int(fixed[r].size()))];
                q=&fixed[r][pick(int(fixed[r].size()))];
                if(p==q)continue;
                if(p->sgn==q->sgn) {
                    if(p->k==q->k)continue;
                    to=q->k;other=p->k;
                }else{
                    if(p->k!=q->k)continue;
                    to=other=(p->k+1+pick(2))%3;
                }
            }else{
                p=&sites[r][pick(int(sites[r].size()))];
                to=(p->k+1+pick(2))%3;
            }
            auto add_flip=[&](Fiber* a,int k) {
                int u=(a->j+111*a->k)%N,w=(a->j+111*k)%N;
                need(v[u]==a->sgn&&v[w]!=a->sgn);
                for(int i=0;i<3;++i){
                    flip[nf++]=u;flip[nf++]=w;
                    u=u*h%N;w=w*h%N;
                }
            };
            add_flip(p,to);if(q)add_flip(q,other);
        }
        int delta[167]={};
        for(int i=0;i<nf;++i) {
            int u=flip[i],d=1-2*v[u];
            for(int j=0;j<i;++j){
                int w=flip[j];need(w!=u);
                delta[lag(u,w)]+=d*(1-2*v[w]);
            }
            for(int t=0;t<n;++t) {
                int s=shifts[t];
                delta[s]+=d*(v[(u+s)%N]+v[(u+N-s)%N]);
            }
        }
        int change=0;
        for(int i=0;i<n;++i) {
            int s=shifts[i];
            change+=loss(s,res[s]+delta[s])-loss(s,res[s]);
        }
        // Integer threshold schedule. Reset the temperature periodically.
        int span=10000;
        int u=span-1-(it%span);
        int cap=int((axes?120LL:360LL)*u*u*u/(int64_t(span)*span*span));
        if(change<=0||(change<cap&&pick(cap)>=change)){
            ++accepted;
            for(int j=0;j<nf;++j)v[flip[j]]^=1;
            if(p)p->k=to;
            if(q)q->k=other;
            cost+=change;
            for(int t=0;t<n;++t)res[shifts[t]]+=delta[shifts[t]];
            if(cost<record){best=x;record=cost;}
        }
        if(it%4096==0)
            for(int t=0;t<n;++t)need(error(x,shifts[t])==res[shifts[t]]);
    }
    int obj=0,energy=0,miss=0,nonunit=0;
    for(int t=0;t<n;++t)obj+=loss(shifts[t],error(best,shifts[t]));
    need(obj==record);
    for(int s=1;s<=166;++s){
        int a=error(best,s);energy+=a*a;miss+=a!=0;
        if(gcd(s,N)!=1)nonunit+=a!=0;
    }
    for(int r=0;r<2;++r){
        need(accumulate(best[r].begin(),best[r].end(),0)==166);
        if(!free_move)for(int m:{9,111})for(int j=0;j<m;++j){
            int z=0;
            for(int i=j;i<N;i+=m)z+=best[r][i]-original[r][i];
            need(z==0);
        }
    }
    cout<<h<<" "<<mode<<" "<<argv[3]<<" "<<steps<<" "<<accepted<<" "<<record<<" "
        <<energy<<" "<<miss<<" "<<nonunit<<"\n";
    for(auto& row:best){for(int z:row)cout<<(z?'-':'+');cout<<"\n";}
}
