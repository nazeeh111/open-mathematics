// Independent multiset/permutation enumeration. Evaluate norms by CRT
// from the actual 37 letters. Use residue counts for the 37-symbol.
#include "audit_arith.hpp"
#include <cmath>
#include <sstream>
#include <string>
using namespace std;
using namespace audit;
using Vec=array<int,12>;
using I=int64_t;
static Vec word,cy,sn;
static int ctr,ind[37],energy;
static U stats[8];
static vector<string> hits;
static constexpr I pr[2]={14800001,14800223},root0[2]={6929419,8960772};
static I tab[2][12];
static I inv;
static void prepare(){
    int s,a[333];require(bool(cin>>s)&&s==25846028);
    for(int& v:a)require(bool(cin>>v));
    for(int i=0,j=1;i<36;i++,j=(2*j)%37){
        int k=i%12;ind[j]=k;
        I c=a[9*j],n=1000000000000LL-c*c;
        I b=sqrt(double(n));
        while((b+1)*(b+1)<=n)b++;
        while(b*b>n)b--;
        cy[k]+=int(c); sn[k]+=int(j<=18?b:-b);
    }
    for(int k=0;k<2;k++){
        for(int j=2;j*j<=pr[k];j++)require(pr[k]%j);
        I t=1;
        for(int j=1;j<=36;j++){
            t=t*root0[k]%pr[k];
            require(t!=1);
            tab[k][ind[j]]+=t;
        }
        require(t*root0[k]%pr[k]==1);
    }
    inv=power(Large(pr[1]),pr[0],pr[1]-2);
    require(inv*pr[0]%pr[1]==1);
    I b=1;for(int j=0;j<6;j++)b*=167;
    require(2*b<pr[0]*pr[1]);
}
static bool bound(){
    for(int i=5;i>=0;i--){
        I a=ctr*1000000,b=0;
        for(int j=0;j<12;j++){
            a+=cy[(i+j)%12]*word[j];
            b+=sn[(i+j)%12]*word[j];
        }
        if(a*a+b*b>25851000LL*25851000)return false;
    }
    return true;
}
static I field(){
    I ans[2];
    for(int h=0;h<2;h++){
        I a[12],p=pr[h];
        for(int i=0;i<12;i++){
            I v=ctr;
            for(int j=0;j<12;j++)v+=word[j]*tab[h][(i+j)%12];
            a[i]=(p+v%p)%p;
        }
        I u=1;
        for(int i=0;i<6;i++){
            I d= (a[i]*a[i+6])%p;
            while(d%4)d+=p;
            u=u*(167+p-d/4)%p;
        }
        ans[h]=u;
    }
    I v=ans[0]+pr[0]*(((pr[1]+ans[1]-ans[0])*inv)%pr[1]);
    if(v>pr[0]*pr[1]/2)v-=pr[0]*pr[1];
    require(abs(v)<=21691961596369LL);
    return v;
}
static W evaluate(const Large& m,W t){
    W a=m.of(m.p*12+ctr);
    W z=t;
    for(int j=1;j<=36;j++,z=m.mul(z,t)){
        W d=m.of(12*m.p+word[ind[j]]);
        a=m.add(a,m.mul(z,d));
    }
    return a;
}
static bool eligible(const Factors& ps){
    array<U,37> counts{};counts[0]=1;U fixed=1;
    for(auto [p,a]:ps)if(p%37==1){
        auto [u,k]=character(p);
        W x=raised(p,a,u),q=1;
        for(int j=0;j<a;j++)q*=p;
        Large m(q);int total=0;
        for(int i=0;i<6;i++){
            int h=1<<i;
            W z=evaluate(m,power(m,x,h));
            W w=evaluate(m,power(m,x,37-h));
            W r=(q+668-m.mul(z,w))%q;
            int v=0;
            while(v<a&&r%p==0)r/=p,++v;
            if(!v)continue;
            total+=v;fixed*=v+1;
            for(int g:{h,h*10,h*26}){
                int t=k;
                for(int j=0;j<31;j++)t=t*(g%37)%37;
                auto old=counts;counts.fill(0);
                for(int j=0;j<37;j++)
                    for(int b=0;b<=v;b++)counts[(j+b*t)%37]+=old[j];
            }
        }
        require(total==a);
    }
    require(counts[0]>=fixed);
    return counts[0]>fixed;
}
static void check(){
    int period=12;
    for(int i=1;i<12;i++)if(word[i]==word[0]){
        int j=1;
        while(j<12&&word[j]==word[(j+i)%12])++j;
        if(j==12){period=i;break;}
        if(word[j]>word[(j+i)%12])return;
    }
    stats[0]++;stats[1]+=period;
    if(!bound())return;
    stats[2]++;
    I n=field();
    if(n<=0)return;
    stats[3]++;
    auto ps=factor(n);
    W last=0;
    int split=0;
    for(auto [p,e]:ps){
        int d=order(p);
        int f=d/gcd(6,d);require(e%f==0);
        if(d%2==0&&(e/f)%2)return;
        if(d==1)last=p,split+=e;
    }
    stats[4]++;
    if(!split)return;
    stats[5]++;
    if(split==1&&character(last).second)return;
    stats[6]++;
    if(!eligible(ps))return;
    stats[7]++;
    ostringstream r;
    for(int b:word)r<<(b+9)/2;
    r<<(ctr+9)/2<<" "<<n;
    for(auto [p,e]:ps)for(int j=0;j<e;j++)r<<" "<<U(p);
    hits.push_back(r.str());
}
static void multiset0(int i,int small,int s,int q){
    if(q<0||s<(12-i)*small||s>(12-i)*9||s*s>q*(12-i))return;
    if(i==12){
        if(s||q)return;
        do{check();}while(next_permutation(word.begin()+1,word.end()));
        return;
    }
    for(int j=small;j<=9;j+=2){
        word[i]=j;
        multiset0(i+1,j,s-j,q-j*j);
    }
}
int main(int argc,char** argv){
    require(argc==2);
    energy=37+24*atoi(argv[1]);
    require(37<=energy&&energy<=613);
    prepare();
    for(ctr=-9;ctr<=9;ctr+=2)if((ctr-1)%3==0)
        multiset0(0,-9,(1-ctr)/3,(energy-ctr*ctr)/3);
    sort(hits.begin(),hits.end());
    for(auto& h:hits)cout<<h<<"\n";
    cout<<"done "<<energy;for(U v:stats)cout<<" "<<v;cout<<endl;
}
