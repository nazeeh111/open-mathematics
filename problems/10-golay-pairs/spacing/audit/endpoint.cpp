// Independent h=6 quotient and endpoint check. Compile with c++ -std=c++17 -O3.
// Read selected.txt and compare with exceptions.txt. No production code required.
#include <cassert>
#include <ctime>
#include <algorithm>
#include <cstdint>
#include <array>
#include <vector>
#include <iostream>
#include <fstream>
#include <map>
#include <tuple>
#include <set>
#include <string>
#include <limits>
#include <unordered_map>
#include <cstdlib>
#ifdef NDEBUG
#error Assertions are used throughout this verifier.
#endif
using namespace std;
using U=uint64_t;
using Letter=int8_t;
using Pair=array<Letter,16>;
using Poly=array<int,28>;
using Data=tuple<int,int,U,string,int,U>;
double cpu(){return double(clock())/CLOCKS_PER_SEC;}
int mod5(int a){return (a%5+5)%5;}
int L1(const Pair& a){int n=0;for(int x:a)n+=abs(x);return n;}
U pack(const Pair& a){
    U t=0;for(int x:a){assert(-4<=x&&x<=4);t=t*9+(4+x);}return t;
}
U series(const Poly& a,const Poly& b){
    Poly x=b;
    assert(a[0]==1&&b[0]==1);
    U code=0;
    for(int i=0;i<28;i++){
        x[i]=mod5(x[i]);
        if(i)code=5*code+x[i];
        for(int j=1;j<28-i;j++)x[i+j]-=a[j]*x[i];
    }
    return code;
}
Poly decode(U c){
    Poly a{};a[0]=1;
    for(int i=27;i>0;i--){a[i]=int(c%5);c/=5;}
    assert(!c);return a;
}
// A bin of n sites with desired sum a needs >= |a| signs and can hold
// <= n - ((n-|a|) mod 2). Track both lower and upper slack in pairs.
int maximum(int n,int a){return n-((n-abs(a))&1);}
struct Slack{int low,high;};
Slack initial(const Pair& x,int weight,int first,int last){
    int lo=0,hi=0;
    for(int i=0;i<16;i++){
        int n=0;
        for(int j=i%8;j<=last;j+=8)n+=j>=first;
        if(abs(x[i])>n)return {-1,-1};
        lo+=abs(x[i]);hi+=maximum(n,x[i]);
    }
    if((weight-lo)%2)return {-1,-1};
    return {(weight-lo)/2,(hi-weight)/2};
}
struct Choice {
    Letter a,b,c,d,low,high;
};
struct Options {
    Choice v[20];int n=0;
    void add(int a,int b,int c,int d,int x,int y){
        assert(n<20&&x>=0&&y>=0);
        v[n++]={Letter(a),Letter(b),Letter(c),Letter(d),Letter(x),Letter(y)};
    }
};
struct Block {
    int n;bool same;
    vector<array<Options,5>> ops;
    int idx(int a,int b,int c,int d)const{
        int r=2*n+1,t=(a+n)*r+b+n;
        return same?t:(t*r+c+n)*r+d+n;
    }
    void init(int size,bool overlap){
        n=size;same=overlap;
        ops.resize(1+idx(n,n,n,n));
        for(int i=0;i<(int)ops.size();i++){
            int a0[4]{};
            int dim=same?2:4,step=same?2:1;
            int k=i;
            for(int h=dim-1;h>=0;h--){a0[h]=k%(2*n+1)-n;k/=2*n+1;}
            for(int x=-1;x<=1;x++)for(int y=-1;y<=1;y++)
            for(int z=-1;z<=1;z++)for(int w=-1;w<=1;w++){
                int taken[]={x+(same?z:0),y+(same?w:0),z,w};
                int delta=abs(x)+abs(y)+abs(z)+abs(w),lo=delta,hi=-delta;
                bool good=true;
                for(int h=0;h<dim;h++){
                    int t=a0[h],u=t-taken[h];
                    if(abs(u)>n-step){good=false;break;}
                    lo+=abs(u)-abs(t);
                    hi+=maximum(n,t)-maximum(n-step,u);
                }
                if(!good)continue;
                assert(!(lo%2)&&!(hi%2));
                ops[i][mod5(x-y+z+w)].add(x,y,z,w,lo/2,hi/2);
            }
        }
    }
};
Block tables[5][2];
Options follower[5][9][9][5];
void tables_init(){
    for(int n=2;n<=4;n++)for(int overlap=0;overlap<2;overlap++)tables[n][overlap].init(n,overlap);
    for(int n=1;n<=4;n++)for(int p=-n;p<=n;p++)for(int q=-n;q<=n;q++)
    for(int a=-1;a<=1;a++)for(int b=-1;b<=1;b++){
        if(abs(p-a)>=n||abs(q-b)>=n)continue;
        int cost=abs(a)+abs(b);
        int lo=cost+abs(p-a)+abs(q-b)-abs(p)-abs(q);
        int hi=maximum(n,p)+maximum(n,q)-maximum(n-1,p-a)-maximum(n-1,q-b)-cost;
        assert(!(lo%2)&&!(hi%2));
        follower[n][p+4][q+4][mod5(b-a)].add(a,b,0,0,lo/2,hi/2);
    }
}
struct Group {
    Pair x;
    int width;
    bool zero;
    int weight()const{return L1(x)%2?25:20;}
    int key()const{return width*2+int(zero);}
    bool operator<(const Group& b)const{
        int a0=L1(x),b0=L1(b.x);
        return make_tuple(a0%2,-a0,width,!zero,x)<make_tuple(b0%2,-b0,b.width,!b.zero,b.x);
    }
};
U nodes=0,forced=0,normed=0,foll=0,computations=0;
struct Follower {
    int L;
    Poly x{},r{};
    bool first;
    bool step(int i,int budget,int lo,int hi,const Pair& target){
        foll++;
        if(i==L||budget<2)return false;
        int residue=i%8,other=residue+8,n=(L-i+7)/8;
        int f=0;
        for(int h=0;h<i;h++)f+=x[h]*r[i-h];
        const Options& o=follower[n][target[residue]+4][target[other]+4][mod5(f)];
        for(int k=0;k<o.n;k++){
            auto c=o.v[k];
            if(c.low>lo||c.high>hi||(!i&&first&&!c.a))continue;
            int weight=budget-abs(c.a)-abs(c.b);
            // At budget zero the residual minimum and upper bounds
            // ensure exact targets. The used pair must end oppositely.
            if(!weight){
                if(c.a&&c.a==-c.b)return true;
                continue;
            }
            if(weight==1)continue;
            Pair next=target;next[residue]-=c.a;next[other]-=c.b;
            x[i]=c.a;
            if(step(i+1,weight,lo-c.low,hi-c.high,next))return true;
        }
        return false;
    }
    bool possible(Group g,U encoded){
        first=g.zero;L=g.width;r=decode(encoded/2);
        if(encoded&1)for(int i=8;i<16;i++)g.x[i]=-g.x[i];
        auto p=initial(g.x,g.weight(),0,L-1);
        return p.low>=0&&p.high>=0&&step(0,g.weight(),p.low,p.high,g.x);
    }
};
// In the anchor always normalize endpoints to (1,1), (1,-1).
// Swap the rows when necessary and store both series orientations.
using Result=pair<U,U>;
struct Anchor {
    int d;
    vector<Result> out;
    Poly a{},b{};
    void search(int i,Pair x,int lo,int hi){
        nodes++;
        int j=d-i,n=j-i+1;
        if(n<=8){
            forced++;assert(!lo&&!hi);
            for(int h=i;h<=j;h++){a[h]=x[h%8];b[h]=x[h%8+8];}
            // All larger lags were installed while the ends were exposed.
            for(int k=j;k>0;k--){
                int u=0;
                for(int h=0;h+k<=d;h++)u+=a[h]*a[h+k]+b[h]*b[h+k];
                if(u%5)return;
            }
            int weight=0;
            for(int h=0;h<=d;h++)weight+=abs(a[h])+abs(b[h]);
            assert(weight==20);
            normed++;
            out.emplace_back(series(a,b),series(b,a));
            return;
        }
        int m=i%8,r=j%8;
        int lag=0;
        for(int k=1;k<i;k++)lag+=a[k]*a[j+k]+b[k]*b[j+k];
        auto& t=tables[(n+7)/8][m==r];
        int idx=t.idx(x[m],x[8+m],x[r],x[8+r]);
        auto& o=t.ops[idx][mod5(-lag)];
        for(int k=0;k<o.n;k++){
            auto c=o.v[k];
            if(c.low>lo||c.high>hi)continue;
            Pair v=x;v[m]-=c.a;v[m+8]-=c.b;v[r]-=c.c;v[r+8]-=c.d;
            a[i]=c.a;b[i]=c.b;a[j]=c.c;b[j]=c.d;
            search(i+1,v,lo-c.low,hi-c.high);
        }
    }
    vector<Result> run(int span,Pair t,Slack p){
        d=span;a[0]=b[0]=a[d]=1;b[d]=-1;
        search(1,t,p.low,p.high);
        return out;
    }
};
unordered_map<U,vector<Result>> spanmemo[28];
map<Group,vector<U>> groupmemo;
map<pair<Group,U>,bool> othermemo;
vector<U> anchor(const Group& g){
    vector<U> accepted;
    assert(g.weight()==20);
    for(int d=9;d<g.width;d++){
        int end=g.zero?0:min(7,g.width-1-d); // folded targets repeat with period 8
        for(int i=0;i<=end;i++)for(int signA:{1,-1})for(int signB:{1,-1})for(int sw:{0,1}){
            Pair target;
            for(int k=0;k<8;k++){
                target[sw*8+k]=signA*g.x[(i+k)%8];
                target[(1-sw)*8+k]=signB*g.x[8+(i+k)%8];
            }
            // The transformation A(y),B(y) -> y^d A(1/y), -y^d B(1/y)
            // preserves the normalized endpoints and inverts the quotient.
            Pair reversed;
            for(int k=0;k<8;k++){
                reversed[k]=target[(d-k)%8];
                reversed[k+8]=-target[8+(d-k)%8];
            }
            bool invert=sw;
            if(reversed<target){target=reversed;invert=!invert;}
            U key=pack(target);
            target[0]--;target[8]--;target[d%8]--;target[8+d%8]++;
            auto p=initial(target,16,1,d-1);
            if(p.low<0||p.high<0)continue;
            auto& mem=spanmemo[d];
            auto it=mem.find(key);
            if(it==mem.end()){
                Anchor test;computations++;
                it=mem.emplace(key,test.run(d,target,p)).first;
            }
            for(auto q:it->second)accepted.push_back((invert?q.second:q.first)*2+(signA!=signB));
        }
    }
    sort(accepted.begin(),accepted.end());accepted.erase(unique(accepted.begin(),accepted.end()),accepted.end());
    return accepted;
}
Group fold(const Poly& a,const Poly& b,int L,int shift,int p,int q){
    Group g{{},L,!shift};
    for(int k=0;k<28;k++){
        assert(abs(a[k])<=1&&abs(b[k])<=1);
        if(k+shift>=L)assert(!a[k]&&!b[k]);
        g.x[(k+shift)%8]+=p*a[k];g.x[(k+shift)%8+8]+=q*b[k];
    }
    return g;
}
int controls(){
    int passed=0;
    auto exercise=[&](const Poly& a,const Poly& b,int L,int shift,bool leader){
        for(int k=0;k<28;k++){
            int c=0;for(int i=0;i+k<28;i++)c+=a[i]*a[i+k]+b[i]*b[i+k];
            if(!k)assert(c==(leader?20:25));
            assert(c%5==0);
        }
        for(int p:{1,-1})for(int q:{1,-1}){
            auto g=fold(a,b,L,shift,p,q);
            U v=2*series(a,b)+(p!=q);
            if(leader){
                auto z=anchor(g);
                assert(find(z.begin(),z.end(),v)!=z.end());
            }
            assert(Follower().possible(g,v));
            // A unit series forces identical rows and cannot end oppositely.
            assert(!Follower().possible(g,0));
            passed++;
        }
    };
    // The length-ten example in the draft yields a weight-20 class of minimum width.
    Poly a{1,1,-1,-1,1,1,1,-1,1,-1}, b{1,-1,-1,1,-1,1,1,1,1,1};
    exercise(a,b,10,0,true);
    exercise(b,a,13,3,true);
    for(int r:{1,7,9})for(int n:{4,5}){
        Poly u{},v{};
        for(int j=0;j<n;j++){
            int i=(r==1?3*j:j),s=j%2?-1:1;
            u[i]=v[i]=s;u[i+r]=-s;u[i+2*r]=-s;v[i+2*r]=s;
        }
        int width=r==1?3*n:n+2*r;
        exercise(u,v,width,0,n==4);
        if(r==7&&n==4)exercise(v,u,28,10,true);
    }
    return passed;
}
set<Data> recorded,observed;
int classify(U code,int& r,int& c){
    auto a=decode(code/2);
    int hits=0;
    for(int k=1;k<28;k++)for(int t:{2,-2}){
        bool valid=true;
        for(int i=1;i<28;i++){
            int z=a[i]+(i>=k?t*a[i-k]:0)+(i==k?t:0);
            if(z%5!=0){valid=false;break;}
        }
        if(valid){r=k;c=t;hits++;}
    }
    return hits;
}
void exceptions(){
    ifstream in("exceptions.txt");assert(in);
    int t,d,s;U key,code;string word;
    map<pair<int,int>,int> counts;
    while(in>>t>>d>>key>>word>>s>>code){
        assert(recorded.emplace(t,d,key,word,s,code).second);
        int r=0,c=0;assert(classify(code,r,c)==1);
        counts[{r,c}]++;
    }
    assert(in.eof()&&recorded.size()==82);
    for(auto [q,n]:counts)cout<<"binomial "<<q.first<<" "<<q.second<<" "<<n<<endl;
}
U alljobs=0,feasible=0,nonempty=0,visited=0;
void one(int mask,int d,U key,const string& w,int s){
    assert(d>0&&s>0&&s<=85&&s%6==d);
    for(int j=0;j<s;j++){
        int a=j%6,b=(169-d-j)%6;
        if(!(mask>>a&1)&&!(mask>>b&1))return;
    }
    alljobs++;
    array<Group,4> g;
    int n=0;
    for(int r=0;r<6;r++)if(mask>>r&1){
        Pair x;
        for(int k=0;k<8;k++){
            x[k]=w[n*16+k]-'I';
            x[8+k]=w[n*16+8+(k+s/6)%8]-'I';
        }
        g[n]={x,1+(168-s-r)/6,r==0};
        assert(g[n].width<=28&&g[n].width>=10);
        auto p=initial(x,g[n].weight(),0,g[n].width-1);
        if(p.low<0||p.high<0)return;
        n++;
    }
    assert(n==4);
    sort(g.begin(),g.end());
    assert(g[0].weight()==20&&g[2].weight()==20&&g[3].weight()==25);
    feasible++;
    auto it=groupmemo.find(g[0]);
    if(it==groupmemo.end())it=groupmemo.emplace(g[0],anchor(g[0])).first;
    auto& list=it->second;
    if(list.size())nonempty++;
    for(auto code:list){
        bool ok=true;
        for(int i:{1,2,3}){
            auto k=make_pair(g[i],code);
            auto jt=othermemo.find(k);
            if(jt==othermemo.end())jt=othermemo.emplace(k,Follower().possible(g[i],code)).first;
            if(!jt->second){ok=false;break;}
        }
        if(ok)observed.emplace(mask,d,key,w,s,code);
    }
}
void report(){
    cout<<"records "<<visited<<" jobs "<<alljobs<<" feasible "<<feasible<<" anchor targets "<<groupmemo.size()
        <<" spans "<<computations<<" nodes "<<nodes<<" forced "<<forced<<" norms "<<normed<<" nonempty "<<nonempty
        <<" followers "<<foll<<" survivors "<<observed.size()<<" CPU "<<cpu()<<endl;
}
int main(int argc,char** argv){
    tables_init();
    int k=controls();cout<<"control groups "<<k<<" CPU "<<cpu()<<endl;
    exceptions();
    set<tuple<int,int,U,string,int>> probes;
    for(auto& [t,d,key,w,s,code]:recorded)if(probes.emplace(t,d,key,w,s).second)one(t,d,key,w,s);
    report();assert(recorded==observed);
    cout<<"all recorded survivors regenerated"<<endl;
    if(argc>1&&string(argv[1])=="controls")return 0;
    alljobs=feasible=nonempty=0;observed.clear();
    ifstream in("selected.txt");assert(in);
    int t,d;U key;string w;
    while(in>>t>>d>>key>>w){
        assert(w.size()==64);
        U mask=0;for(int i=0;i<64;i++)mask|=(U(w[i]-'I')&1)<<i;
        assert(mask==key);
        for(int s=d;s<=85;s+=6)one(t,d,key,w,s);
        visited++;
        if(!(visited%500)||visited==1||visited==100)report();
        if(argc>1&&cpu()>atoi(argv[1])){report();return 2;}
    }
    report();
    assert(in.eof()&&visited==18740);
    if(recorded!=observed){
        for(auto& [t,d,key,w,s,c]:observed)if(!recorded.count(make_tuple(t,d,key,w,s,c)))
            cout<<"extra "<<t<<" "<<d<<" "<<key<<" "<<w<<" "<<s<<" "<<c<<endl;
        for(auto& [t,d,key,w,s,c]:recorded)if(!observed.count(make_tuple(t,d,key,w,s,c)))
            cout<<"missing "<<t<<" "<<d<<" "<<key<<" "<<w<<" "<<s<<" "<<c<<endl;
        return 1;
    }
    cout<<"PASS matched all exception records and binomials CPU "<<cpu()<<endl;
}
