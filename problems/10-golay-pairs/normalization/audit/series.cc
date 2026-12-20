// Check both output masks independently from the two transport equations.
// A short tail of a reciprocal power series speeds up the first test.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
namespace {
using Word=uint64_t;
constexpr int width=2048;
using Poly=bitset<width>;
int m=85,N=169;
Poly J;
int highest(const Poly& v,int top){
    assert(top<width);
    while(top>=0&&!v[top])--top;
    return top;
}
Poly flip(const Poly& v,int last){
    Poly r;
    for(int i=0;i<=last;++i)r[i]=v[last-i];
    return r;
}
Poly product(const Poly& a,const Poly& b,int top){
    Poly r;
    for(int i=0;i<=top;++i)if(b[i])r^=a<<i;
    return r;
}
struct Direction{
    int id,d,k;
    bool pure;
    vector<int> support;
    Poly f,g;
    Direction(int i,const string& v,int step,int tag):
        id(i),d((int(v.size())-1)*step),k(step),pure(tag==1){
        assert(d<640);
        for(int j=0;j<=d;j+=step)if(v[j/step]=='1'){
            support.push_back(j);f.set(j);g.set(d-j);
        }
        assert(f[0]&&f[d]&&support.size()<=9&&support.size()%2);
    }
    int minimum(int sites)const{
        // Find by counting, including the case d <= L itself.
        int L=0;
        while(m==85&&L<d&&2*sites*(1+L/k)<m)L+=k;
        return L;
    }
};
vector<Direction> catalog;
Word trials=0,tail=0,first=0,second=0,valid=0;
bool divide(Poly z,const Poly& d,int degree,int expected,Poly& v){
    if(!d.any()||!z[degree+expected]||(z>>(degree+expected+1)).any())return false;
    for(int i=expected;i>=0;--i)if(z[i+degree]){
        v.set(i);z^=d<<i;
    }
    return z.none();
}
string print(const Poly& p){
    string s;
    for(int i=0;i<=N;++i)s+=p[i]?'1':'0';
    return s;
}
struct Test{
    const Direction& p;
    int t,F,D;
    Poly den,front;
    Word paired[width],goal;
    Test(const Direction& a,int gap):p(a),t(gap),F(a.d),D(F+t),
            den(p.g^(p.f<<t)),front(product(J,p.g,F)){
        // U has degree N-t. Read coefficients N+F, N+F-1, ...
        // past that degree, at most 64 of them.
        vector<int> taps;
        for(int i=1;i<=D;++i)if(den[i])taps.push_back(i);
        assert(den[0]&&den[D]&&D+N<width);
        Word low[width]{},window=0;
        Word mask=D>=64?~Word(0):(Word(1)<<D)-1;
        Poly series;
        for(int i=0;i<=N+F;i++){
            int digit=i==0;
            for(int r:taps){
                if(r>i)break;
                digit^=series[i-r];
            }
            series[i]=digit;
            window=window*2+digit;
            low[N+F-i]=window&mask;
        }
        goal=0;
        for(int j=0;j<=N+D;j++){
            if(front[j])goal^=low[j];
            paired[j]=low[j]^low[N+D-j];
        }
    }
    void verify(const Direction& q,int L,int e){
        ++tail;
        int h=L+F-e-q.d,s=N-L-t;
        assert(h>0&&s>0&&e>0&&s<=m);
        Poly z=front^(q.f<<(t+e))^(q.g<<(s+t+h)),U,V;
        if(!divide(z,den,D,N-t,U))return;
        ++first;
        // Inverse equation on interchanging both coordinates:
        // (z^(s+h) q# + z^e q) V = z^e q J + z^(s+L) p# + z^N p.
        Poly back=(q.g<<(s+h))^(q.f<<e);
        Poly y=(product(J,q.f,q.d)<<e)^(p.g<<(s+L))^(p.f<<N);
        if(back.none()){
            // At length 170 the distinct small terms cannot cancel J.
            assert(y.any());return;
        }
        if(!divide(y,back,highest(back,q.d+max(s+h,e)),N-s,V))return;
        ++second;
        if(!U[0]||!V[0]||(U^flip(U,N))!=J||(V^flip(V,N))!=J)return;
        Poly a=U&V,b=(U^a)>>s;
        if(highest(a,N)!=L||highest(b,N)!=L||!a[0]||!b[0])return;
        if((a^(b<<s))!=U||(a^(flip(b,L)<<t))!=V)return;
        Poly w=a|(b<<s);
        if((a&(b<<s)).any()||(w&flip(w,N)).any()||int(w.count())!=m)return;
        if((product(a,flip(a,L),L)^product(b,flip(b,L),L))!=(Poly(1)<<L))return;
        if((product(p.f,a,L)^product(p.g,flip(b,L),L))!=(q.f<<e))return;
        if((product(p.f,b,L)^product(p.g,flip(a,L),L))!=(q.g<<h))return;
        ++valid;
        cout<<"hit "<<p.id<<" "<<p.k<<" "<<q.id<<" "<<q.k<<" "<<s<<" "<<t
            <<" "<<L<<" "<<e<<" "<<print(U)<<" "<<print(V)<<'\n';
    }
    void screen(const Direction& q,int L,int e){
        Word a=goal;
        for(int i:q.support)a^=paired[t+e+i];
        if(!a)verify(q,L,e);
    }
    void run(){
        for(const auto& q:catalog)if(p.pure||q.pure){
            int mn=max({(m-1)/2,N-t-m,p.minimum(int(q.support.size())),
                    q.minimum(int(p.support.size()))});
            int x=F-q.d;
            int lo=max({mn,x,2-x}),hi=N-t-1;
            // Descend by L rather than e.
            if(hi>=lo){
                int last=hi-((hi+x)&1);
                if(last>=lo){
                    trials+=(last-lo)/2+1;
                    for(int L=last;L>=lo;L-=2)screen(q,L,(L+x)/2);
                }
            }
            int end=min(hi,x-1);
            if(mn<=end){
                trials+=2*(end-mn+1);
                for(int L=end;L>=mn;L--){
                    screen(q,L,x);
                    screen(q,L,L);
                }
            }
        }
    }
};
}
int main(int argc,char**argv){
    assert(argc==1||argc==2);
    if(argc==2){
        m=stoi(argv[1]);assert(m==5||m==13);
        N=2*m-1;
    }
    for(int i=0;i<=N;i++)J.set(i);
    string w;
    int tag,index=0;
    while(cin>>w>>tag){
        int d=int(w.size())-1;
        assert(d>=3||w=="1");
        if(argc==2){
            catalog.emplace_back(index++,w,1,tag);
            continue;
        }
        int k=1;
        // At most nine occupied sites in the other polynomial.
        while(!d||d*k<=N-2||18*(1+(N-2)/k)>=m){
            catalog.emplace_back(index,w,k,tag);
            if(!d)break;
            ++k;
        }
        ++index;
    }
    assert(cin.eof());
    for(const auto& p:catalog){
        for(int t=m;t>=1;t--)Test(p,t).run();
        if(p.k==1)cerr<<p.id<<" "<<trials<<" "<<first<<endl;
    }
    cout<<"words "<<index<<" scales "<<catalog.size()<<" trials "<<trials
        <<" tail "<<tail<<" first "<<first<<" second "<<second<<" valid "<<valid<<"\n";
}
