// Ordinary weight twenty classes at spacing five. Each input is one
// normalized integral image over the forty positions. Test a necessary
// class in every feasible shift. Emit normalized pairs for the support
// test. No series extrapolation or hash of polynomial coefficients.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using U=uint64_t;
using Pair=array<int8_t,16>;
int norm1(const Pair& p){int s=0;for(int x:p)s+=abs(x);return s;}
int mod5(int v){int x=v%5;return x<0?x+5:x;}
int slots(int first,int last,int j){
    int start=first+((j-first)%8+8)%8;
    return start>last?0:1+(last-start)/8;
}
bool possible(Pair z,int lo,int hi,int maxwt){
    int least=0,most=0;
    for(int j=0;j<16;j++){
        int n=slots(lo,hi,j%8),v=abs(z[j]);
        if(v>n)return false;
        least+=v;most+=n-((n-v)&1);
    }
    return least<=maxwt&&maxwt<=most&&!((least-maxwt)&1);
}
struct Four {int a,b,c,d,w;};
vector<Four> choices[5][5];
void init(){
    for(int a=-1;a<=1;a++)for(int b=-1;b<=1;b++)
    for(int c=-1;c<=1;c++)for(int d=-1;d<=1;d++){
        int w=abs(a)+abs(b)+abs(c)+abs(d);
        for(int k=w;k<=4;k++)choices[mod5(a-b+c+d)][k].push_back({a,b,c,d,w});
    }
}
struct Target {
    int length;bool zero;Pair z;
    int wt()const{return norm1(z)%2?25:20;}
    bool operator<(const Target& b)const{
        return make_tuple(wt(),-norm1(z),length,!zero,z)<make_tuple(b.wt(),-norm1(b.z),b.length,!b.zero,b.z);
    }
};
set<Target> tasks;
U records=0,jobs=0,feasible=0,leaves=0,nodes=0,completed=0;
void consider(int t,int d,int s,const string& w){
    for(int i=0;i<min(s,5);i++)if(!((t>>i|t>>((169-d-i)%5))&1))return;
    jobs++;
    vector<Target> cases;
    for(int r=0;r<5;r++)if(t>>r&1){
        Pair x;
        int k=16*cases.size();
        for(int i=0;i<8;i++){
            x[i]=w[k+i]-'I';
            x[i+8]=w[k+8+(i+s/5)%8]-'I';
        }
        Target g{1+(168-s-r)/5,!r,x};
        assert(g.length>=10&&g.length<=34);
        if(!possible(x,0,g.length-1,g.wt()))return;
        cases.push_back(g);
    }
    sort(cases.begin(),cases.end());
    assert(cases.size()==4&&cases[2].wt()==20&&cases[3].wt()==25);
    tasks.insert(cases[0]);feasible++;
}
using Words=pair<string,string>;
set<Words> solutions;
struct Class {
    int d;
    int a[34]{},b[34]{};
    void finish(int i,int j,const Pair& x,int budget){
        leaves++;
        for(int k=i;k<=j;k++){
            a[k]=x[k%8];b[k]=x[k%8+8];
            budget-=abs(a[k])+abs(b[k]);
        }
        assert(budget==0);
        for(int lag=1;lag<=j;lag++){
            int u=0;
            for(int k=0;k+lag<=d;k++)u+=a[k]*a[k+lag]+b[k]*b[k+lag];
            if(u%5)return;
        }
        completed++;
        Words v,w;
        for(int k=0;k<=d;k++){
            v.first+=char('0'+mod5(a[k]));v.second+=char('0'+mod5(b[k]));
            w.first+=char('0'+mod5(a[d-k]));w.second+=char('0'+mod5(-b[d-k]));
        }
        solutions.insert(min(v,w));
    }
    void grow(int i,int budget,int need,Pair z){
        ++nodes;
        int j=d-i,n=j-i+1;
        if(n<=8){if(budget==need)finish(i,j,z,budget);return;}
        int off=0;
        for(int k=1;k<i;k++)off+=a[k]*a[k+j]+b[k]*b[k+j];
        int r=i&7,s=j&7;
        int c=slots(i+1,j-1,r),h=slots(i+1,j-1,s);
        int base=need-abs(z[r])-abs(z[r+8]);
        if(r!=s)base-=abs(z[s])+abs(z[s+8]);
        if(base>budget)return;
        for(auto q:choices[mod5(-off)][min(4,budget-base)]){
            int rem=budget-q.w;
            if(rem>2*(n-2))continue;
            int x=z[r]-q.a,y=z[r+8]-q.b;
            if(r==s)x-=q.c,y-=q.d;
            if(abs(x)>c||abs(y)>c)continue;
            int t=base+abs(x)+abs(y);if(t>rem)continue;
            Pair v=z;
            v[r]=x;v[r+8]=y;
            if(r!=s){
                int u=z[s]-q.c,w=z[s+8]-q.d;
                if(abs(u)>h||abs(w)>h)continue;
                t+=abs(u)+abs(w);
                if(t>rem)continue;
                v[s]=u;v[s+8]=w;
            }
            a[i]=q.a;b[i]=q.b;a[j]=q.c;b[j]=q.d;
            grow(i+1,rem,t,v);
        }
    }
    void run(const Pair& residual){
        a[0]=b[0]=a[d]=1;b[d]=-1;
        grow(1,16,norm1(residual),residual);
    }
};
void solve(int d){
    set<Pair> work;
    for(const Target& g:tasks){
        if(g.length<=d)continue;
        for(int i=0;i+d<g.length&&(!i||!g.zero);i++){
            if(!possible(g.z,i,i+d,20))continue;
            for(int x:{-1,1})for(int y:{-1,1})for(int swap=0;swap<=1;swap++){
                Pair t;
                int s=8*swap;
                for(int k=0;k<8;k++){
                    t[k]=x*g.z[s+(i+k)%8];
                    t[k+8]=y*g.z[8-s+(i+k)%8];
                }
                // Removing endpoints commutes with simultaneous reversal
                // and negation of the second row.
                --t[0];--t[8];--t[d%8];++t[d%8+8];
                if(!possible(t,1,d-1,16))continue;
                Pair r;
                for(int k=0;k<8;k++){
                    r[k]=t[(d-k)%8];r[k+8]=-t[8+(d-k)%8];
                }
                work.insert(min(t,r));
            }
        }
    }
    for(auto& target:work){Class cl{d};cl.run(target);}
    cerr<<"span "<<d<<" tasks "<<work.size()<<" nodes "<<nodes<<" leaves "<<leaves
        <<" hits "<<completed<<" unique "<<solutions.size()<<" CPU "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
int main(int argc,char**argv){
    if(argc!=1&&argc!=3)return 2;
    int lo=argc==3?atoi(argv[1]):9,hi=argc==3?atoi(argv[2]):33;
    assert(9<=lo&&lo<=hi&&hi<=33);
    int t,d;U key;string w;
    init();
    while(cin>>t>>d>>key>>w){
        assert(w.size()==64&&1<=d&&d<=4&&__builtin_popcount(t)==4);
        U p=0;
        for(int i=0;i<64;i++)p|=U((w[i]-'I')&1)<<i;
        assert(p==key);
        for(int s=d;s<=85;s+=5)consider(t,d,s,w);
        ++records;
    }
    assert(cin.eof());
    cerr<<"records "<<records<<" jobs "<<jobs<<" feasible "<<feasible<<" targets "<<tasks.size()<<endl;
    for(int i=lo;i<=hi;i++)solve(i);
    for(const auto& q:solutions)cout<<q.first<<" "<<q.second<<"\n";
    return !cout.flush();
}
