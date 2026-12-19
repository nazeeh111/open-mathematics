// Enumeration using the remainder on a fixed binary polynomial.
// Assertions are part of the certificate and must stay active.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <bitset>
#include <cassert>
#include <ctime>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int cap=1100;
int N=169,M=85;
using B=bitset<cap>;
B J=(~B())>>(cap-N-1);
struct Ray{
    int n=0,pos[16]{},f=0,index=0,dil=0,degree=0;
    bool pure;
    B v,rev;
    int floor[5]{};
    Ray(const string& word,int k,int number,bool top):index(number),dil(k),pure(top){
        for(int i=0;i<int(word.size());i++)if(word[i]=='1'){pos[n++]=k*i;v[k*i]=true;}
        degree=word.size()-1;f=k*degree;
        for(int j=0;j<n;j++)rev[f-pos[j]]=true;
        assert(n<=9&&v[0]&&v[f]);
        // If k*degree > L, both input supports lie in at most w residue classes mod k.
        for(int a=1;a<=9;a+=2){
            int low=M==85?(M+2*a-1)/(2*a)-1:0;
            floor[a/2]=min(degree,low)*k;
        }
    }
};
vector<Ray> all;
int deg(const B& a,int n){
    while(n>=0&&!a[n])--n;
    return n;
}
B sumprod(B a,B b,int width){
    B c;
    for(int i=0;i<=width;i++)if(b[i])c^=a<<i;
    return c;
}
B reverse(B v,int last){
    B b;for(int i=0;i<=last;i++)b[i]=v[last-i];
    return b;
}
string chr(const B& a){
    string v;for(int j=0;j<=N;j++)v+=a[j]?'1':'0';
    return v;
}
bool inverse(B u,B& v){
    B a=u,b=J,x(1),y;
    int f=deg(a,N),g=N;
    while(f>0&&g>0){
        if(f<g){swap(a,b);swap(x,y);swap(f,g);}
        a^=b<<(f-g);x^=y<<(f-g);f=deg(a,f-1);
    }
    if(f==0)v=x;else if(g==0)v=y;else return false;
    assert((v>>N).none());
    // Multiplication by z^N is rotation by -1 modulo z^(N+1)+1.
    bool lo=v[0];v>>=1;v[N]=lo;
    if(!v[0])v^=J;
    return true;
}
U examined=0,screen=0,divisible=0,unit=0,hits=0,valid=0;
set<string> keep;

struct Trial{
    const Ray& p;
    int t,dim;
    B den,fixed;
    U z[cap],a[cap],target;
    Trial(const Ray& v,int gap):p(v),t(gap),dim(p.f+t),den((p.v<<t)^p.rev),fixed(sumprod(J,p.rev,p.f)){
        assert(den[dim]&&den[0]&&dim+N+1<cap);
        U seed=74797;
        for(int j=0;j<dim;j++){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;z[j]=seed;}
        int loc[40]{},count=0;
        for(int j=0;j<dim;j++)if(den[j])loc[count++]=j;
        for(int j=0;j<=N;j++){
            U v=0;
            for(int i=0;i<count;i++)v^=z[j+loc[i]];
            z[j+dim]=v;
        }
        target=0;
        for(int j=0;j<=dim+N;j++){
            a[j]=z[j]^z[dim+N-j];
            if(fixed[j])target^=z[j];
        }
    }
    void check(const Ray& q,int L,int e){
        ++screen;
        int s=N-t-L,w=e+t,g=dim+N-w-q.f;
        assert(s>=1&&s<=M&&e>=1&&e<=L+abs(p.f-q.f)&&g>=0);
        B u,r=fixed^(q.v<<w)^(q.rev<<g);
        for(int j=0;j<=N;j++)if(r[j]){r^=den<<j;u[j]=true;}
        if(r.any())return;
        ++divisible;
        assert((u^reverse(u,N))==J);
        if(!u[0]||deg(u,N)!=N-t)return;
        B v;if(!inverse(u,v))return;
        ++unit;
        if(deg(v,N)!=N-s||(v^reverse(v,N))!=J)return;
        B x=u&v;
        if((sumprod(u,v,N)^sumprod(J,x,N))!=(B(1)<<N))return;
        ++hits;
        B y=(u^x)>>s;
        if(deg(x,N)!=L||deg(y,N)!=L||!x[0]||!y[0])return;
        B r0=sumprod(x,p.v,p.f)^sumprod(reverse(y,L),p.rev,p.f);
        if(r0!=(q.v<<e))return;
        B r1=sumprod(y,p.v,p.f)^sumprod(reverse(x,L),p.rev,p.f);
        if(r1!=(q.rev<<(L+p.f-e-q.f)))return;
        ++valid;
        keep.insert(chr(u));
        cout<<"hit "<<p.index<<" "<<p.dil<<" "<<q.index<<" "<<q.dil
           <<" "<<s<<" "<<t<<" "<<L<<" "<<e<<" "<<chr(u)<<" "<<chr(v)<<endl;
    }
    template<int K>void one(const Ray& q){
        int F=p.f,G=q.f,lo=max({(M-1)/2,N-t-M,p.floor[q.n/2],q.floor[p.n/2],G-F+2}),hi=N-t-1;
        if(lo>hi)return;
        int e0=(max(lo,F-G)+F-G+1)/2,e1=(hi+F-G)/2;
        if(e0<=e1){
            examined+=e1+1-e0;
            for(int e=e0;e<=e1;e++){
                U v=target;int j=e+t;
                for(int k=0;k<K;k++)v^=a[j+q.pos[k]];
                if(!v)check(q,2*e+G-F,e);
            }
        }
        int h=min(hi,F-G-1);
        if(h>=lo){
            U u=target;for(int k=0;k<K;k++)u^=a[t+F-G+q.pos[k]];
            examined+=2*(h+1-lo);
            for(int L=lo;L<=h;L++){
                U v=target;for(int k=0;k<K;k++)v^=a[t+L+q.pos[k]];
                if(!v)check(q,L,L);
                if(!u)check(q,L,F-G);
            }
        }
    }
    void run(){
      for(const auto& q:all)if(p.pure||q.pure){
        switch(q.n){
          case 1:one<1>(q);break;case 3:one<3>(q);break;case 5:one<5>(q);break;
          case 7:one<7>(q);break;case 9:one<9>(q);break;default:abort();
        }
      }
    }
};
int main(int argc,char**argv){
    assert(argc==1||argc==2);
    if(argc==2){
        // Real length-10 and length-26 controls at the supplied scales only.
        M=stoi(argv[1]);assert(M==5||M==13);
        N=2*M-1;J=(~B())>>(cap-N-1);
    }
    string w;int k,i=0;
    while(cin>>w>>k){
        int degree=w.size()-1;
        assert(w=="1"||degree>=3);
        int end=argc==2||w=="1"?1:167/min(4,degree);
        for(int d=1;d<=end;d++)all.emplace_back(w,d,i,k);
        ++i;
    }
    assert(cin.eof());

    cerr<<i<<" words "<<all.size()<<" scaled"<<endl;
    int num=0;
    for(auto& p:all){
        for(int t=1;t<=M;t++)Trial(p,t).run();
        if(++num%200==0)cerr<<num<<" checked "<<examined<<" matches "<<screen<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    cout<<"words "<<i<<" scales "<<num<<" trials "<<examined<<" checksum "<<screen
        <<" first "<<divisible<<" unit "<<unit<<" parity "<<hits<<" valid "<<valid
        <<" distinct "<<keep.size()<<endl;
    cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
