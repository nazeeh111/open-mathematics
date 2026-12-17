// Supports of ternary channels C and D and the directed cyclic constraint.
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
#include <vector>
using namespace std;
using Bits=uint32_t;
using Count=uint64_t;
const int Max=30;
inline Bits ones(int n){assert(0<=n&&n<32);return (Bits(1)<<n)-1;}
inline Bits reverse_bits(Bits v,int n){
    Bits t=0;
    for(int k=0;k<n;k++){t=t*2+(v&1);v>>=1;}
    assert(!v);return t;
}
int sign(Bits x,Bits m,int i){return int(x>>i&1)-2*int(m>>i&1);}
struct Record {
    int d;
    Bits x,y;
    bool operator<(const Record& r)const{
        return tie(d,x,y)<tie(r.d,r.x,r.y);
    }
};
struct Library {
    int shortest=1000;
    bool small=false;
    set<Record> words;
};
int M=25;

using Digits=vector<int>;
void trim(Digits& v){while(!v.empty()&&v.back()==0)v.pop_back();}
Digits divmod5(Digits a,Digits b,bool quo){
    int inv[5]={0,1,3,2,4};trim(a);trim(b);assert(!b.empty());
    if(a.size()<b.size())return quo?Digits{}:a;
    Digits q(a.size()-b.size()+1);
    while(a.size()>=b.size()){
        int at=a.size()-b.size(),f=a.back()*inv[b.back()]%5;
        q[at]=f;
        for(int k=0;k<(int)b.size();k++)a[at+k]=(a[at+k]+20-b[k]*f)%5;
        trim(a);
    }
    return quo?q:a;
}
Digits gcd5(Digits a,Digits b){
    while(!b.empty()){Digits c=divmod5(a,b,false);a=b;b=c;}
    int inv[5]={0,1,3,2,4},f=inv[a.front()];for(auto &w:a)w=w*f%5;
    return a;
}
set<Digits> inputs;
void read_words(int maxdegree){
    string z;
    int next=7; Count num=0;
    while(cin>>z){
        if(z=="group"){
            int d;Count nodes,leaves,accepted;
            cin>>d>>nodes>>leaves>>accepted;
            assert(cin && d==next && num==accepted && nodes>0 && leaves>=accepted);
            next++;num=0;continue;
        }
        assert(z=="pair");
        int d,w;Bits a,b,m,n;
        cin>>d>>w>>a>>b>>m>>n;assert(cin&&d==next&&d<=maxdegree&&w==15);
        num++;
        assert(a<=ones(d+1)&&b<=ones(d+1)&&(m&~a)==0&&(n&~b)==0);
        assert((a&b&1)&&!((m|n)&1)&&(a&b)>>d&&!(m>>d)&&(n>>d));
        assert(__builtin_popcount(a)+__builtin_popcount(b)==15);

        Digits p,q;
        for(int j=0;j<=d;j++){
            p.push_back((5+sign(a,m,j))%5);
            q.push_back((5+sign(b,n,j))%5);
        }
        auto t=gcd5(p,q),P=divmod5(p,t,true),Q=divmod5(q,t,true);
        assert(P.size()==Q.size()&&P.front()==1&&Q.front()==1);
        assert(P.back()+Q.back()==5&&abs(P.back()-Q.back())==1);
        for(int j=0;j<(int)P.size();j++)assert((P[j]*Q.back())%5==Q[P.size()-1-j]);
        for(int j=0;j<=d;j++){
            int t=0;
            for(int k=j;k<=d;k++)t+=p[k]*p[k-j]+q[k]*q[k-j];
            assert(t%5==0);
        }
        inputs.insert(P);inputs.insert(Q);
    }
    assert(cin.eof()&&next==maxdegree+1&&!num);
}
struct Scan{
 int n=170,h,s,g,L;
 int length[Max],cols[Max],rev[Max],to[Max],sh[Max];
 Bits c[Max];
 Count calls=0,found=0,starts=0,ratios=0;
 using Map=map<Bits,vector<Bits>>;
 const Map *edges[Max];
 void accept(){
    string mask;
    for(int i=0;i<n;i++)mask+=char('0'+((c[i%h]>>(i/h))&1));
    for(int i=0;i<n;i++)assert(mask[i]!=mask[n-1-i]);
    assert(int(mask.find('0'))==s);
    cout<<"hit "<<h<<' '<<s<<' '<<mask.substr(0,85)<<'\n';found++;
 }
 void run(int j,Bits x) {
    ++calls;
    if(x>ones(length[j]))return;
    if(c[j]!=UINT32_MAX){if(c[j]==x)accept();return;}
    int k=rev[j];
    Bits y=ones(cols[j])^reverse_bits(x,cols[j]);
    if(y>ones(length[k])||(k==j&&x!=y))return;
    if(c[k]!=UINT32_MAX&&c[k]!=y)return;
    auto &graph=*edges[j];
    auto it=graph.find(x);
    if(it==graph.end())return;
    c[j]=x;
    if(g==2)c[k]=y;
    int p=to[j];
    for(Bits z:it->second){
        assert(sh[j]<32 && (z<<sh[j])<=ones(cols[p]));
        Bits e=ones(cols[p])^(z<<sh[j]);
        if(e<=ones(length[p]))run(p,e);
    }
    c[j]=UINT32_MAX;
    if(g==2)c[k]=UINT32_MAX;
 }
 void init(int hh,int ss){
    h=hh;s=ss;g=gcd(h,s);L=170-s;
    for(int i=0;i<h;i++){
        length[i]=(L+h-1-i)/h;cols[i]=(170+h-1-i)/h;
        rev[i]=(169-i)%h;to[i]=(i+s)%h;sh[i]=(i+s)/h;c[i]=UINT32_MAX;
    }
 }
 void process(const Library& lib,Map *cache){
    if(length[0]<lib.shortest)return;
    ++ratios;
    for(int j=0;j<h;j++){
        auto &z=cache[length[j]];
        if(z.empty()){
            z[0].push_back(0);
            for(auto &a:lib.words){
                if(a.d>=length[j])break;
                for(int t=0;t+a.d<length[j];t++)z[a.x<<t].push_back(a.y<<t);
            }
        }
        edges[j]=&z;
    }
    for(auto &it:*edges[0])if(it.first&1){++starts;run(0,it.first);}
 }
};

struct Gen {
    Digits p,q;
    int e,Mx;
    Library lib;
    int s[32]{};
    Count calls=0,tests=0,hits=0;
    int reduce(int k){int r=k%5;return r<0?r+5:r;}
    void visit(int i,Bits x,Bits y,int w){
        ++calls;
        int a=0,b=0;
        for(int j=1;j<=min(e,i);j++){a+=s[i-j]*p[j];b+=s[i-j]*q[j];}
        for(int u=0;u<=4;u+=(u==1?3:1)){
            int f=reduce(u-a),v=reduce(b+f);
            assert(0<=f&&f<5&&0<=v&&v<5);
            if(v==2||v==3)continue;
            int wt=w+(u!=0)+(v!=0);
            Bits xx=x|(Bits(u!=0)<<i),yy=y|(Bits(v!=0)<<i);
            s[i]=f;
            if(f==2||f==3){
                ++tests;
                int W=wt;Bits X=xx,Y=yy;
                int m=0;
                for(int j=1;j<=e;j++){
                    int l=0,r=0;
                    for(int k=j;k<=min(e,i+j);k++)l+=s[i+j-k]*p[k],r+=s[i+j-k]*q[k];
                    l%=5;r%=5;if(l==2||l==3||r==2||r==3)break;
                    X|=Bits(l!=0)<<(i+j);Y|=Bits(r!=0)<<(i+j);W+=(l!=0)+(r!=0);m++;
                }
                if(m==e){
                    assert(W%5==0);
                    if(W<15){lib.small=true;return;}
                    lib.words.insert({i+e,X,Y});lib.shortest=min(lib.shortest,i+e+1);hits++;
                }
            }
            if(i+e+1<Mx){
               visit(i+1,xx,yy,wt);if(lib.small)return;
            }
        }
    }
    void gen(const Digits& a,int width){
        p=a;e=p.size()-1;Mx=width;assert(e>0&&width<=30);
        q.clear();for(auto i=p.rbegin();i!=p.rend();i++)q.push_back(*i*(5-p.back())%5);
        assert(p[0]==1&&q[0]==1);
        s[0]=1;
        if(e==1){lib.small=true;return;}
        if(e+1<Mx)visit(1,1,1,2);
    }
};
#ifdef NDEBUG
#error Enable assertions for this proof.
#endif
int main(int argc,char**argv){
    if(argc!=4)return 1;
    int low=atoi(argv[1]),high=atoi(argv[2]),maxdegree=atoi(argv[3]);
    assert(6<=low&&low<=high&&high<=20&&maxdegree>=7&&maxdegree<=29);
    M=(169+low-1)/low;
    read_words(maxdegree);
    cerr<<"input "<<inputs.size()<<" width "<<M<<endl;
    vector<Scan> jobs;
    for(int h=low;h<=high;h++)for(int s=1;s<=85;s++)if(gcd(h,s)<=2){
        jobs.emplace_back();jobs.back().init(h,s);
    }
    Count calls=0,tests=0,hits=0,small=0,ng=0;
    map<int,int> hist;
    for(auto &p:inputs){
        ++ng;
        Gen v;v.gen(p,M);calls+=v.calls;tests+=v.tests;hits+=v.hits;
        if(v.lib.small){small++;continue;}
        ++hist[p.size()-1];
        Scan::Map cache[Max+1];
        for(auto& job:jobs)job.process(v.lib,cache);
        if((ng%10000)==0)cerr<<ng<<" "<<calls<<" "<<hits<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    for(auto [i,n]:hist)cout<<"degree "<<i<<" "<<n<<"\n";
    for(auto& job:jobs)cout<<"case "<<job.h<<" "<<job.s<<" "<<job.ratios<<" "<<job.starts<<" "<<job.calls<<" "<<job.found<<"\n";
    cout<<"end "<<jobs.size()<<" "<<ng<<" "<<small<<" "<<calls<<" "<<tests<<" "<<hits<<endl;
    cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
