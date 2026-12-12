// Enumerate all first 111-words fixed by H6 on the second coordinate.
// Output every word requiring a prime-ideal choice, with factorizations.
// The norm uses the multiplication table of the six periods, and trial
// division is exact, including at the largest prime factor.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;

using I=int64_t;
using Z=__int128_t;
using U=uint64_t;
using Triple=array<int,3>;
static constexpr Triple sums[5]={{13,-15,3},{-9,-1,11},{-11,1,11},{-13,-1,15},{-1,-1,3}};
static int orbit[37],rep[7],cosine[6],structure[6][6][6];
static Triple columns[7];
static string word;
static vector<Triple> letters[10];
static vector<int> primes;
static void demand(bool b){if(!b){cerr<<"invalid six-orbit data\n";abort();}}

struct Fact {
    vector<U> factors;
    int action;
};
static map<U,Fact> cache;
static void process(U p,int e,Fact& rec){
    demand(p!=37&&p!=3);
    rec.factors.insert(rec.factors.end(),e,p);
    int d=1,t=p%37;
    while(t!=1){t=t*int(p%37)%37;d++;}
    int f=d/gcd(d,6);
    demand(e%f==0);
    // -1 lies in the decomposition group iff p is -1 modulo three
    // and the order modulo 37 is twice an odd number.
    if(p%3==2&&d%4==2&&(e/f)%2)rec.action=-1;
    if(rec.action==0&&d%3!=0)rec.action=1;
}
static const Fact& factor(U n){
    auto it=cache.find(n);
    if(it!=cache.end())return it->second;
    Fact& rec=cache[n];rec.action=0;
    for(U p:primes){
        if(p*p>n)break;
        if(n%p)continue;
        int e=0;
        do{n/=p;e++;}while(n%p==0);
        process(p,e,rec);
    }
    if(n>1)process(n,1,rec);
    return rec;
}
static int dot(int p,int q,int a,int b){return (p-q)*a+q*b;}
static U norm(const int p[7],const int q[7]){
    int row[7];
    for(int k=0;k<7;k++){
        int v=k==6?167:0;
        for(int j=0;j<37;j++){
            int i=orbit[j],l=orbit[(j+rep[k])%37];
            v-=dot(p[i],q[i],p[l],q[l]);
        }
        row[k]=v;
    }
    // Use -1=sum eta_i. At the end all six coefficients must agree.
    Z u[6];
    for(int i=0;i<6;i++)u[i]=row[i]-row[6];
    for(int k=1;k<6;k++){
        Z v[6]={};
        for(int i=0;i<6;i++)for(int j=0;j<6;j++){
            Z a=u[i]*(row[(j+k)%6]-row[6]);
            for(int h=0;h<6;h++)v[h]+=a*structure[i][j][h];
        }
        for(int i=0;i<6;i++)u[i]=v[i];
    }
    for(int i=1;i<6;i++)demand(u[i]==u[0]);
    if(u[0]>=0)return 0;
    demand(-u[0]<=Z(5000000)*5000000);
    return U(-u[0]);
}
static U rows,spectral,pinned,open;
static void test(){
    int p[7],q[7];
    for(int i=0;i<7;i++){
        p[i]=(columns[i][0]-columns[i][2])/2;
        q[i]=(columns[i][1]-columns[i][2])/2;
    }
    rows++;
    for(int i=0;i<6;i++){
        I a=p[6]*1000000,b=q[6]*1000000;
        for(int j=0;j<6;j++){
            a+=p[j]*cosine[(j+i)%6];
            b+=q[j]*cosine[(j+i)%6];
        }
        if(a*a+b*b-a*b>167010000000000LL)return;
    }
    U n=norm(p,q);
    if(!n)return;
    spectral++;
    const auto& info=factor(n);
    if(info.action<0)return;
    if(!info.action){pinned++;return;}
    open++;
    cout<<word<<" ";
    for(auto& t:columns)for(int y:t)cout<<(3+y)/2;
    cout<<" "<<n;
    for(U p:info.factors)cout<<" "<<p;
    cout<<"\n";
}
static void list(int i,int x,int y){
    if(max(abs(x),abs(y))>3*(6-i))return;
    if(i==6){test();return;}
    for(auto t:letters[word[i]-'0']){
        columns[i]=t;
        list(i+1,x-t[0],y-t[1]);
    }
}
int main(int argc,char**argv){
    if(argc!=2)return 1;
    int group=atoi(argv[1]);demand(group>=0&&group<5);
    ios::sync_with_stdio(false);cin.tie(nullptr);
    vector<bool> composite(5000001);
    for(int i=2;i<=5000000;i++)if(!composite[i]){
        primes.push_back(i);
        for(int j=i+i;j<=5000000;j+=i)composite[j]=true;
    }
    for(int j=0;j<3;j++){
        int t=sums[group][j];
        while(t>6)t-=12;
        while(t< -6)t+=12;
        columns[6][j]=t;
    }
    int cut,cs[333];demand(bool(cin>>cut)&&cut==25846028);
    for(int& x:cs)demand(bool(cin>>x)&&abs(x)<=1000000);
    orbit[0]=6;
    for(int i=0,y=1;i<36;i++,y=2*y%37){
        orbit[y]=i%6;cosine[i%6]+=cs[9*y];
        if(i<6)rep[i]=y;
    }
    for(int i=1;i<37;i++)for(int j=1;j<37;j++){
        int k=(i+j)%37;
        if(!k)for(int t=0;t<6;t++)--structure[orbit[i]][orbit[j]][t];
        else if(rep[orbit[k]]==k)++structure[orbit[i]][orbit[j]][orbit[k]];
    }
    for(int a=-3;a<=3;a+=2)for(int b=-3;b<=3;b+=2)for(int c=-3;c<=3;c+=2)
        letters[(a+b+c+9)/2].push_back({a,b,c});
    int count=0;
    while(cin>>word){
        demand(word.size()==6);
        int s=0;for(char x:word){demand(x>='0'&&x<='9');s+=2*(x-'0')-9;}
        demand(!s);
        list(0,(sums[group][0]-columns[6][0])/6,(sums[group][1]-columns[6][1])/6);
        count++;
    }
    demand(count==61);
    cout<<"first "<<group<<" "<<rows<<" "<<spectral<<" "<<pinned<<" "<<open<<endl;
}
