// Spacing five. Reconstruct T from two inward lists. For the central
// class join on the supports of both products at each end. Once one
// C support is known, use its low and high ends as separate keys.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;
using Mask=uint64_t;
using Count=uint64_t;
int weight(Mask x){return __builtin_popcountll(x);}
Mask ones(int n){assert(0<=n&&n<=34);return (Mask(1)<<n)-1;}
int width(Mask m){return m?64-__builtin_clzll(m):0;}
Mask reversed(Mask m,int l){
    assert(m<=ones(l));
    Mask u=0;
    for(int i=0;i<l;i++,m>>=1)u=(u<<1)|(m&1);
    return u;
}
bool good(int digit){return digit==0||digit==1||digit==4;}
struct Half {
    uint8_t a[34]{},b[34]{};
    Mask x=0,y=0;
    Mask id(int length)const{return x|(y<<length);}
};
struct Level {
    vector<Half> all;
    vector<int> by_x, by_y;
    bool sorted=false;
    void index(){
        if(sorted)return;
        for(int i=0;i<int(all.size());i++){
            by_x.push_back(i);by_y.push_back(i);
        }
        sort(by_x.begin(),by_x.end(),[&](int a,int b){return all[a].x<all[b].x;});
        sort(by_y.begin(),by_y.end(),[&](int a,int b){return all[a].y<all[b].y;});
        sorted=true;
    }
};
struct Ratio {
    string p,q;
    int f;
    Level half[18];
    vector<Mask> starts;
    map<Mask,vector<Mask>> cache;
    Count joins=0;
    void extend(int n){
        auto& in=half[n-1].all;
        auto& out=half[n].all;
        int i=n-1;
        for(auto& v:in)for(int t=0;t<5;t++){
            if(!i&&t!=1)continue;
            int a=(v.a[i]+t)%5,b=(v.b[i]+t)%5;
            if(!good(a)||!good(b))continue;
            auto w=v;
            if(a)w.x|=Mask(1)<<i;
            if(b)w.y|=Mask(1)<<i;
            for(int j=0;j<=f;j++){
                w.a[i+j]=(w.a[i+j]+t*(p[j]-'0'))%5;
                w.b[i+j]=(w.b[i+j]+t*(q[j]-'0'))%5;
            }
            out.push_back(w);
        }
    }
    // Left and right multiplier lengths are a and b respectively.
    // Writing it as A+e*z^(a+b-1) B* gives the right product blocks
    // sigma*z^(f+a+b-1) (Q B,-P B)*, for either sign sigma.
    bool join(const Half& v,const Half& w,int a,int b,int s,Mask& x,Mask& y){
        ++joins;
        x=v.x;y=v.y;
        for(int i=0;i<f;i++){
            int k=f+b-1-i;
            int u=(5+v.a[a+i]+s*w.b[k])%5;
            if(!good(u))return false;
            int z=(5+v.b[a+i]-s*w.a[k])%5;
            if(!good(z))return false;
            if(u)x|=Mask(1)<<(a+i);
            if(z)y|=Mask(1)<<(a+i);
        }
        x|=reversed(w.y,b)<<(a+f);
        y|=reversed(w.x,b)<<(a+f);
        assert((weight(x)+weight(y))%5==0);
        return weight(x)+weight(y)>=15;
    }
    void anchors(int m){
        int a=(m+1)/2,b=m/2,w=f+m;
        auto& L=half[a].all;auto& R=half[b].all;
        vector<pair<Mask,int>> right;
        for(int i=0;i<int(R.size());i++)right.emplace_back(R[i].id(b),i);
        sort(right.begin(),right.end());
        for(auto& l:L){
            Mask key=(l.x&ones(b))|((l.y&ones(b))<<b);
            auto it=lower_bound(right.begin(),right.end(),make_pair(key,-1));
            while(it!=right.end()&&it->first==key){
                for(int sign:{-1,1}){
                    Mask x,y;
                    if(join(l,R[it->second],a,b,sign,x,y)&&x==reversed(y,w)){
                        assert(weight(x)%5==0);
                        if(weight(x)>=15)starts.push_back(x);
                    }
                }
                ++it;
            }
        }
    }
    void init(string u,string v){
        p=u;q=v;f=p.size()-1;
        assert(2<=f&&f<=32&&p.size()==q.size()&&p[0]=='1'&&q[0]=='1');
        assert((p[f]=='2'||p[f]=='3')&&p[f]+q[f]=='2'+'3');
        for(int j=0;j<=f;j++)assert(q[j]-'0'==(q[f]-'0')*(p[f-j]-'0')%5);
        half[0].all.emplace_back();
        for(int n=1;n<=(35-f)/2;n++)extend(n);
        for(int m=2;m<=34-f;m++)anchors(m);
        sort(starts.begin(),starts.end());
        starts.erase(unique(starts.begin(),starts.end()),starts.end());
    }
    const vector<Mask>& edges(Mask x){
        assert(x&1);
        auto [it,fresh]=cache.try_emplace(x);
        auto& cand=it->second;
        int m=width(x)-f;
        if(!fresh||m<2)return cand;
        int a=(m+1)/2,b=m/2;
        auto& L=half[a];auto& R=half[b];
        L.index();R.index();
        Mask lo=x&ones(a),hi=reversed(x>>(a+f),b);
        auto l=lower_bound(L.by_x.begin(),L.by_x.end(),lo,[&](int i,Mask v){return L.all[i].x<v;});
        auto r=lower_bound(R.by_y.begin(),R.by_y.end(),hi,[&](int i,Mask v){return R.all[i].y<v;});
        for(;l!=L.by_x.end()&&L.all[*l].x==lo;++l){
            for(auto k=r;k!=R.by_y.end()&&R.all[*k].y==hi;++k){
                for(int sign:{-1,1}){
                    Mask got,y;
                    if(join(L.all[*l],R.all[*k],a,b,sign,got,y)&&got==x)cand.push_back(y);
                }
            }
        }
        sort(cand.begin(),cand.end());
        cand.erase(unique(cand.begin(),cand.end()),cand.end());
        return cand;
    }
};
struct Test {
    int s,a,b,c,d,e;
    int len[5],required[5];
    Count initial=0,paths=0;
    int M(int j)const{return (169-s-j)%5;}
    int R(int j)const{return 4-j;}
    Mask opposite(Mask x)const{return ones(34)^reversed(x,34);}
    Test(int shift):s(shift){
        a=-1;
        for(int i=0;i<5;i++){
            len[i]=(174-s-i)/5;
            required[i]=(s+4-i)/5;
            if(M(i)==i)a=i;
        }
        assert(a>=0);
        b=R(a);c=M(b);d=R(c);e=M(d);
        set<int> ids={a,b,c,d,e};
        assert(ids.size()==5&&R(e)==e);
    }
    bool fits(int j,Mask x)const{
        return width(x)<=len[j]&&((~x)&ones(required[j]))==0;
    }
    vector<Mask> passes(Ratio& book,int j,Mask x)const{
        vector<Mask> next;
        if(!fits(j,x))return next;
        if(!x){
            if(fits(M(j),0))next.push_back(0);
            return next;
        }
        int lo=__builtin_ctzll(x);
        for(Mask y:book.edges(x>>lo)){
            Mask q=reversed(y<<lo,len[j]);
            if(fits(M(j),q))next.push_back(q);
        }
        return next;
    }
    void test(Ratio& book,Mask x){
        if(!fits(a,x))return;
        initial+=bool(x);
        for(auto z:passes(book,b,opposite(x))){
            for(auto w:passes(book,d,opposite(z)))if(opposite(w)==w){
                paths++;cout<<"PATH "<<s<<" "<<book.p<<" "<<book.q<<" "<<x<<" "<<z<<" "<<w<<endl;
            }
        }
    }
    void run(Ratio& book){
        if(len[0]<book.f+2)return;
        test(book,0);
        for(auto x:book.starts){
            int slack=len[a]-width(x);
            if(slack>=0&&!(slack%2))test(book,x<<(slack/2));
        }
    }
};
int main(){
    vector<Test> tasks;
    for(int s=1;s<=85;s++)if(s%5)tasks.emplace_back(s);
    assert(tasks.size()==68);
    string p,q;
    set<pair<string,string>> seen;
    Count n=0,units=0,repeated=0,fixed=0,queries=0,joins=0;
    map<int,int> strides;
    while(cin>>p>>q){
        assert(seen.emplace(p,q).second);
        if(p.size()==2){units++;continue;}
        int g=0;
        for(int k=1;k<int(p.size());k++)if(p[k]!='0')g=gcd(g,k);
        if(g>1){strides[g]++;repeated++;continue;}
        Ratio current;
        current.init(p,q);
        for(auto& t:tasks)t.run(current);
        n++;fixed+=current.starts.size();queries+=current.cache.size();joins+=current.joins;
        if(!(n%1000))cerr<<n<<" "<<fixed<<" "<<joins<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    assert(cin.eof());
    Count starts=0,paths=0;
    for(auto [g,k]:strides)cout<<"multiple "<<g<<" "<<k<<"\n";
    for(auto& t:tasks){starts+=t.initial;paths+=t.paths;}
    cout<<"directions "<<seen.size()<<" linear "<<units<<" repeated "<<repeated<<" tested "<<n
        <<" fixed "<<fixed<<" queries "<<queries<<" joins "<<joins<<" starts "<<starts<<" paths "<<paths<<endl;
    return paths?1:0;
}
