// Separate audit by distinct-degree factorization in the variable x=z+z^-1.
// Uses the full determinant numerator to reconstruct the top left entry.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <map>
#include <string>
#include <vector>

namespace audit {
using U=uint64_t;
template<int N> struct Bits{
    U v[N]={};
    bool test(int i)const{return (v[i/64]>>(i%64))&1;}
    void flip(int i){assert(i>=0&&i<64*N);v[i/64]^=U(1)<<(i%64);}
    bool empty()const{
        U u=0;
        for(int j=0;j<N;j++)u|=v[j];
        return !u;
    }
    int degree()const{
        for(int i=N-1;i>=0;i--)if(v[i])return i*64+63-__builtin_clzll(v[i]);
        return -1;
    }
    bool operator<(const Bits& y)const{
        for(int j=N-1;j>=0;j--)if(v[j]!=y.v[j])return v[j]<y.v[j];
        return false;
    }
    Bits operator+(const Bits& y)const{
        Bits x;
        for(int j=0;j<N;j++)x.v[j]=v[j]^y.v[j];
        return x;
    }
    Bits up(int i)const{
        int b=i/64,l=i%64;Bits x;
        for(int j=b;j<N;j++)x.v[j]=v[j-b]<<l;
        if(l)for(int j=b+1;j<N;j++)x.v[j]|=v[j-1-b]>>(64-l);
        return x;
    }
    Bits down(int i)const{
        int b=i/64,l=i%64;Bits x;
        for(int j=b;j<N;j++)x.v[j-b]=v[j]>>l;
        if(l)for(int j=b+1;j<N;j++)x.v[j-b-1]|=v[j]<<(64-l);
        return x;
    }
    Bits operator*(const Bits& y)const{
        assert(degree()+y.degree()<64*N);
        Bits u;
        for(int i=0;i<N;i++)for(U p=y.v[i];p;p&=p-1)
            u=u+up(64*i+__builtin_ctzll(p));
        return u;
    }
    Bits divide(const Bits& y,bool exact)const{
        Bits a=*this,q;
        int d=y.degree(),t;assert(d>=0);
        while((t=a.degree())>=d){
            if(exact)q.flip(t-d);
            a=a+y.up(t-d);
        }
        if(!exact)return a;
        assert(a.empty());
        return q;
    }
};
using Small=Bits<3>;
using Wide=Bits<6>;
template<int N> Bits<N> at(int i){Bits<N> a;a.flip(i);return a;}
Small one=at<3>(0),x=at<3>(1);
Wide unit=at<6>(0);
Small gcd(Small a,Small b){
    while(!b.empty()){Small r=a.divide(b,false);a=b;b=r;}
    return a;
}
U interleave[256];
Small square(Small a,Small p){
    Wide b;
    for(int i=0;i<6;i++){
        U y=a.v[i/2]>>(32*(i&1));
        for(int j=0;j<4;j++)b.v[i]|=interleave[(y>>(j*8))&255]<<(j*16);
    }
    int d=p.degree(),k;
    while((k=b.degree())>=d){
        int i=(k-d)/64,h=(k-d)%64;
        U lo=p.v[0],mid=p.v[1],hi=p.v[2];
        b.v[i]^=lo<<h;b.v[i+1]^=mid<<h;b.v[i+2]^=hi<<h;
        if(h){
            b.v[i+1]^=lo>>(64-h);
            b.v[i+2]^=mid>>(64-h);
            b.v[i+3]^=hi>>(64-h);
        }
    }
    return {{b.v[0],b.v[1],b.v[2]}};
}
using Map=std::map<Small,int>;
void same(Small f,int d,int e,Map& out){
    if(f.degree()==d){out[f]+=e;return;}
    assert(f.degree()%d==0);
    // On each field the absolute trace is onto. A basis must
    // separate at least two components.
    for(int i=1;i<f.degree();i++){
        Small g=at<3>(i),t=g;
        for(int j=1;j<d;j++){g=square(g,f);t=t+g;}
        if(t.degree()<=0)continue;
        Small h=gcd(f,t);assert(h.degree()>0&&h.degree()<f.degree());
        same(h,d,e,out);same(f.divide(h,true),d,e,out);
        return;
    }
    std::abort();
}
void split(Small f,int e,Map& out){
    if(f.degree()==0)return;
    Small deriv;
    for(int j=0;j<3;j++)deriv.v[j]=(f.v[j]>>1)&0x5555555555555555ULL;
    Small g=gcd(f,deriv);
    if(g.degree()>0){
        Small root;
        for(int i=0;i<=g.degree();i++)if(g.test(i)){assert(!(i%2));root.flip(i/2);}
        split(root,2*e,out);
        f=f.divide(g,true);
    }
    Small a=x;
    for(int d=1;2*d<=f.degree();d++){
        a=square(a,f);
        Small h=gcd(f,a+x);
        if(h.degree()){
            same(h,d,e,out);
            f=f.divide(h,true);
            a=a.divide(f,false);
        }
    }
    if(f.degree()>0)out[f]+=e;
}

// 1+z^i = z^floor(i/2) (1+z)^(i mod 2) B_i(x).
Small B[171];
Wide expand(Small v){
    int d=v.degree();
    Wide p=unit;
    for(int j=1;j<=d;j++){
        p=p+p.up(2);
        if(v.test(d-j))p.flip(j);
    }
    return p;
}
Wide reverse(Wide z,int d){
    Wide ret;
    for(int j=0;j<=d;j++)if(z.test(j))ret.flip(d-j);
    return ret;
}
int m,N;
Wide J;
Small interval;
void prepare(){
    for(int j=0;j<=N;j++)J.flip(j);
    for(int i=0;i<256;i++)for(int j=0;j<8;j++)if((i>>j)&1)interleave[i]|=U(1)<<(2*j);
    B[0]={};B[1]=one;B[2]=x;
    for(int i=3;i<=N;i++)B[i]=i%2?B[i-2]+B[i-1]:B[i-2].up(1)+B[i-4];
    for(int i=1;i<=N;i++){
        Wide r=expand(B[i]);if(i%2)r=r+r.up(1);
        assert((r+unit+unit.up(i)).empty());
    }
    interval=B[m]*B[m];
    Wide w=expand(interval);
    assert((w+w.up(1)+J).empty());
}
struct Group{
    int step,n,rem;
    std::vector<Wide> powers;
};
U total=0,choices=0,attempts=0,gate=0,success=0;
std::string bitword(Wide z){
    std::string s;
    for(int j=0;j<=N;j++)s+=z.test(j)?'1':'0';
    return s;
}
// Fold in decreasing degrees. The low r coefficients are the
// cyclic reduction; the higher coefficients encode the quotient.
bool strip(const Wide& a,int r,Wide& q){
    Wide b=a;
    for(int k=r;k<384;k*=2)b=b+b.down(k);
    q=b.down(r);
    return (a+q+q.up(r)).empty();
}
struct Job{
    int s,t,L,w,E,F,low,high;
    std::vector<Group> g;
    Wide W,Numer;
    void check(Wide right,int d)const{
        ++attempts;
        int v=(N-s-F)/2-d;
        assert(v>0&&v<w);
        Wide Y=right.up(v);if(F)Y=Y+Y.up(1);
        // Y=A+B+z^t(B#+A#). Reconstruct A+B before computing X.
        Wide R,T;
        if(!strip(Y+W.up(t),t,R)||!strip(J+Y.up(s),s,T))return;
        ++gate;
        Wide X=Numer.divide(Y,true),tmp,A;
        Wide r=J+X.up(t)+Y.up(s)+W.up(s+t);
        if(!strip(r,s,tmp)||!strip(tmp,t,A))return;
        Wide b=R+A;
        if(A.degree()!=L||b.degree()!=L||!A.test(0)||!b.test(0))return;
        if(!(A+b+reverse(A+b,L)+W).empty())return;
        if(!(A*reverse(A,L)+b*reverse(b,L)+unit.up(L)).empty())return;
        Wide V=A+reverse(b,L).up(t),U=A+b.up(s);
        if(!(V+T).empty())return;
        for(int j=0;j<m;j++){
            int hits=0;
            for(int k:{j,N-j})hits+=int(A.test(k))+int(k>=s&&b.test(k-s));
            if(hits!=1)return;
        }
        ++success;
        std::printf("hit %d %d %d %d %d %d %s %s\n",m,s,t,L,w,
            __builtin_popcountll(W.v[0])+__builtin_popcountll(W.v[1])+__builtin_popcountll(W.v[2]),
            bitword(U).c_str(),bitword(V).c_str());
    }
    void walk(int j,int d,Wide v)const{
        if(j==int(g.size())){check(v,d);return;}
        const Group& a=g[j];
        for(int k=0;k<=a.n;k++){
            int nd=d+k*a.step;
            if(nd>high)break;
            if(nd+a.rem<low)continue;
            walk(j+1,nd,k?v*a.powers[k]:v);
        }
    }
    void test(int delta,int other=0){
        ++total;
        int h=L-2*w;
        W=(unit+unit.up(h)).up(w);
        if(delta)W=W+unit.up(w+delta)+unit.up(L-w-delta);
        if(other)W=W+unit.up(w+other)+unit.up(L-w-other);
        // Compress the two terms separately by the binomial formula.
        // Both have the same center. A spare pair (1+z)^2 contributes x.
        Small a=delta?B[delta]*B[h-delta]:B[h];
        int extra=(1+(delta%2)+((h-delta)%2)-E-F)/2;
        if(other){
            a=B[h]+B[h-2*delta]+B[h-2*other];
            extra=(1+h%2-E-F)/2;
        }
        assert(extra>=0);
        Small x1=(interval*a).up(extra),x2=B[s]*B[t];
        if(!E&&!F)x2=x2.up(1);
        if(E&&F){assert(!x2.test(0));x2=x2.down(1);}
        Small f=x1+x2;
        Numer=J*W+(unit+unit.up(s)+unit.up(t)+unit.up(s+t)).up(L);
        int d=f.degree();
        assert(d*2+E+F==N+h);
        Map factors;
        split(f,1,factors);
        U ct=1;int rem=d;
        g.clear();
        Wide test=unit;
        for(auto p=factors.rbegin();p!=factors.rend();++p){
            int k=p->second,b=p->first.degree();
            rem-=k*b;ct*=k+1;
            g.push_back({b,k,rem,{unit}});
            Wide a=expand(p->first);
            auto& t=g.back().powers;
            for(int j=0;j<k;j++)t.push_back(t.back()*a);
            test=test*t[k];
        }
        for(int j=0;j<E+F;j++)test=test+test.up(1);
        assert(rem==0&&(test.up(w)+Numer).empty());
        choices+=ct;
        high=(N-s-F)/2-1;low=high+2-w;
        walk(0,0,unit);
    }
    void run(int i,int j,int k){
        s=i;t=j;L=N-i-j;E=(N-t)%2;F=(N-s)%2;
        for(w=(L-1)/2;w>=2;--w){
            if(k==2)test(0);
            else for(int u=1;u+w<L-u-w;u++){
                if(k==4)test(u);
                else for(int v=u+1;v+w<L-v-w;v++)test(u,v);
            }
        }
    }
};
int program(int argc,char**argv){
    assert(argc>=3&&argc<=5);
    m=std::atoi(argv[1]);N=2*m-1;
    int wt=std::atoi(argv[2]);
    assert(m>=5&&m<=85&&m%2==1&&(wt==2||wt==4||wt==6));
    int bound=argc>=4?std::atoi(argv[3]):m,bottom=argc>=5?std::atoi(argv[4]):1;
    assert(1<=bottom&&bottom<=bound&&bound<=m);
    prepare();
    Job z;
    for(int t=m;t>=2;--t){
        for(int s=bottom;s<t&&s<=bound;++s){
            if(N-s-t<(m-1)/2)break;
            z.run(s,t,wt);
        }
        if(t%5==0)std::fprintf(stderr,"%d %llu %llu %llu %llu cpu %.6f\n",t,
            (unsigned long long)total,(unsigned long long)choices,(unsigned long long)attempts,
            (unsigned long long)success,double(clock())/CLOCKS_PER_SEC);
    }
    std::printf("summary %llu polys %llu act %llu passed %llu keep %llu\n",
        (unsigned long long)total,(unsigned long long)choices,(unsigned long long)attempts,
        (unsigned long long)gate,(unsigned long long)success);
    return 0;
}
}
int main(int argc,char**argv){return audit::program(argc,argv);}
