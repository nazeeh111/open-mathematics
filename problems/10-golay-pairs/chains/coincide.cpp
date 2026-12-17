// Coincidences of two scaled binary-polynomial supports. Input comes from
// the signed catalog through check.py. No floating point scale comparisons.
#ifdef NDEBUG
#error Enable assertions.
#endif
#include <cassert>
#include <algorithm>
#include <string>
#include <set>
#include <vector>
#include <map>
#include <tuple>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <ctime>
using namespace std;
using X=vector<int>;
using Count=uint64_t;
X ex(string s){X a;for(int i=0;i<int(s.size());i++)if(s[i]=='1')a.push_back(i);return a;}
X rev(X a){int L=a.back();for(int& i:a)i=L-i;reverse(a.begin(),a.end());return a;}
X mult(const X& a,const X& b,int m,int l){
    X v;for(int x:a)for(int y:b)v.push_back(x*m+y*l);
    sort(v.begin(),v.end());int n=0;
    for(int i:v){if(n&&v[n-1]==i)n--;else v[n++]=i;}
    v.resize(n);assert(!v.empty());return v;
}
int overlap(const X& a,const X& b){
    int best=0,x[131]={};for(int i:a)for(int j:b)best=max(best,++x[i-j+65]);return best;
}
vector<X> allowed;
set<X> lookup;

struct Target {int index,w;X a,b;};
using Record=tuple<int,int,int,int,int,int,int,int,int,int>;
set<Record> matches;
Count cases=0,comparisons=0,small=0,disjoint=0;
void check(int idx,int orientation,int p,int m,int l,int d,X v,int den=1){
    if(v.size()>7||!(v.size()%2))return;
    ++small;
    sort(v.begin(),v.end());
    int k=0,e=v[0];
    for(int& x:v){x-=e;k=gcd(k,x);}
    if(k)for(int& x:v)x/=k;
    if(!lookup.count(v))return;
    auto i=find(allowed.begin(),allowed.end(),v)-allowed.begin();
    matches.emplace(idx,orientation,p,int(i),m*den,l*den,d,e,k,den);
}
void nooverlap(int idx,int orientation,int p,int m,int l,X v,X w){
    // Match two points in the larger summand to the final word.
    bool flip=v.size()<w.size();
    if(flip)v.swap(w);
    assert(v.size()>=2);
    ++disjoint;
    for(const auto& q:allowed)if(q.size()==v.size()+w.size()){
        for(int i=0;i<int(q.size());i++)for(int j=i+1;j<int(q.size());j++){
            int k=v[1]-v[0],den=q[j]-q[i],g=gcd(k,den);
            k/=g;den/=g;
            int e=den*v[0]-q[i]*k;
            X x=v,u=q;
            for(int& t:x)t*=den;
            for(int& t:u)t=t*k+e;
            X t;set_difference(u.begin(),u.end(),x.begin(),x.end(),back_inserter(t));
            if(t.size()!=w.size())continue;
            int d=t[0]-den*w[0];bool ok=true;
            for(int z=0;z<int(w.size());z++)if(den*w[z]+d!=t[z])ok=false;
            if(ok){
                if(flip){d=-d;for(int& a:u)a+=d;}
                check(idx,orientation,p,m,l,d,u,den);
            }
        }
    }
}
void test(int idx,int r,int p,const X& a,const X& b,int m,int l){
    ++cases;
    X v=mult(a,allowed[p],m,l),w=mult(b,rev(allowed[p]),m,l);
    int n=int(v.size()+w.size());
    assert(n%2==1);
    if(n<=7)nooverlap(idx,r,p,m,l,v,w);
    // Both products contain at most 17*7 terms. The byte counts cannot wrap.
    int need=max(1,(n-7)/2);if(need>int(min(v.size(),w.size())))return;
    // Both summed supports have span <=2*32*10+2*10*32.
    static unsigned char hist[3001]{};
    X ids;ids.reserve(v.size()*w.size());
    for(int i:v)for(int j:w){
        int k=1500+i-j;assert(k>=0&&k<=3000);
        if(!hist[k]++)ids.push_back(k);
    }
    comparisons+=ids.size();
    for(int k:ids){
        int count=hist[k];hist[k]=0;
        if(count<need)continue;
        int d=k-1500;
        X u=w,c;for(int& t:u)t+=d;
        set_symmetric_difference(v.begin(),v.end(),u.begin(),u.end(),back_inserter(c));
        assert(int(c.size())==n-2*count);
        check(idx,r,p,m,l,d,c);
    }
}
int main(){
    int j,w;string a,b;
    vector<Target> rows;
    while(cin>>j>>w>>a>>b&&j)rows.push_back({j,w,ex(a),ex(b)});
    while(cin>>a){allowed.push_back(ex(a));lookup.insert(allowed.back());}
    assert(allowed.size()==33&&allowed[0]==X{0}&&lookup.size()==33);
    for(const X& a:allowed){
        assert(!a.empty()&&a.front()==0&&a.back()<=10&&a.size()<=7);
        int g=0;
        for(int t:a)g=gcd(g,t);
        assert((a.size()==1&&!g)||(a.size()>1&&g==1));
    }
    for(auto &row:rows){
       assert(row.w==5||row.w==13||row.w==17);
       for(int r=0;r<4;r++){
          X x=r&1?rev(row.a):row.a,y=r&2?rev(row.b):row.b;
          int D=x.back();
          assert(D<=32&&y.back()==D&&int(x.size()+y.size())==row.w);
          int O=overlap(x,y);
          test(row.index,r,0,x,y,1,0);
          for(int i=1;i<int(allowed.size());i++){
             int F=allowed[i].back();
             int lower=row.w*int(allowed[i].size())-2*O*overlap(allowed[i],rev(allowed[i]));
             if(lower<=7)assert(row.w==5&&allowed[i].size()==3&&F>=3&&lower==7&&D==2);
             for(int m=1;m<=2*F;m++)for(int l=1;l<=2*D;l++)if(gcd(m,l)==1)
                 test(row.index,r,i,x,y,m,l);
          }
       }
       cerr<<row.index<<" cases "<<cases<<" differences "<<comparisons<<" sparse "<<small<<" separate "<<disjoint<<" hits "<<matches.size()<<" CPU "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    assert(cin.eof());
    for(auto [u,r,p,q,m,l,d,e,k,den]:matches){
        cout<<u<<" "<<r<<" "<<p<<" "<<q<<" "<<m<<" "<<l<<" "<<d<<" "<<e<<" "<<k<<" "<<den<<"\n";
    }
    return !cout.flush();
}
