#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <fstream>
#include <map>
#include <string>
#include <vector>
#include <sstream>
#include <set>
using namespace std;
using U=uint64_t;
using T=array<int,3>;
using R=array<int,6>;
using W=array<int,9>;
using Z=array<int,12>;
using P=array<int,5>;
struct Pair {int f;W x,y;};
int m(int t){return (t%3+3)%3;}
int at[37],depth[37],eps37[37];
void init(){
    at[0]=6;
    for(int e=0;e<6;++e)for(int d=0,j=1<<e;d<3;++d,j=j*10%37){
        at[j]=at[37-j]=e;
        depth[j]=depth[37-j]=d;
        eps37[j]=1;eps37[37-j]=-1;
    }
}

// Inspect the correlation symmetry on one sign word with a fixed sum
// on each fibre of length three. The variable at each mixed site is
// the position of its minority sign. The field lags belong to C37.
using A=array<int,111>;
using V=vector<int>;
using Mat=vector<V>;
int dot(const V&a,const V&b){int x=0; for(int i=0;i<(int)a.size();i++)x+=a[i]*b[i];return m(x);}
struct Lin{
    Mat a;int r=0,n;
    V piv,free;
    Lin(Mat X,int nc):a(X),n(nc){
        for(int j=0;j<n;j++){
            int i=r;
            while(i<(int)a.size()&&!a[i][j])i++;
            if(i==(int)a.size()){free.push_back(j);continue;}
            swap(a[r],a[i]);
            if(a[r][j]==2)for(int&v:a[r])v=m(-v);
            for(int z=0;z<(int)a.size();z++)if(z!=r&&a[z][j]){
                int c=a[z][j];
                for(int l=0;l<(int)a[z].size();l++)a[z][l]=m(a[z][l]-c*a[r][l]);
            }
            piv.push_back(j);++r;
        }
    }
    V dir(int j){
        V v(n);v[j]=1;
        for(int k=0;k<r;k++)v[piv[k]]=m(-a[k][j]);
        for(const V&u:a)assert(!dot(v,u));return v;
    }
};
int pw[20]={1};
A add(const A&a,const A&b,int c=1){A x;for(int i=0;i<111;i++)x[i]=m(a[i]+c*b[i]);return x;}
A combination(const vector<A>&v,const V&c){A a{};assert(c.size()<=v.size());for(int i=0;i<(int)c.size();i++)if(c[i])a=add(a,v[i],c[i]);return a;}
int nex(int p,int h,int d){return ((p/37+h)%3)*37+(p+d)%37;}
struct Forms{
    int l[2][18]{},q[2][18]{};
};
struct Data{
    A R{},id{};int t,k,n,N,K;
    vector<A> u,v,w;
    V rep,mir,fr;
    int eval(const A&a,int h,int d,int& q)const{
        int l=0;q=0;
        for(int i=0;i<111;i++){
            int j=nex(i,h,d),c=R[i]*R[j],z=a[j]-a[i]-(i/37+h>=3);
            l+=c*z;q+=c*z*z;
        }
        return l;
    }
    Forms value(const A&a)const{
        Forms F;int i=0;
        for(int b=0;b<6;b++)for(int o=0;o<3;o++){
            int j=(o==2?37-(1<<b):1<<b);
            int l[3],q[3];
            for(int d=0;d<3;d++,j=j*10%37)l[d]=eval(a,o!=0,j,q[d]);
            // Coefficients at k and k^2 on the trit k.
            F.l[0][i]=m(l[2]-l[1]);F.l[1][i]=m(-l[0]-l[1]-l[2]);
            F.q[0][i]=m(q[2]-q[1]);F.q[1][i]=m(-q[0]-q[1]-q[2]);++i;
        }
        return F;
    }
    void prepare(int label){
        t=label;int block[6][7];
        for(int a=0;a<=label/2;a++){
            cin>>k;assert(k==a);
            for(auto&r:block)for(int&x:r)cin>>x;
        }
        assert(cin);vector<A>offset,b1,b2;int c=0;
        for(int i=0;i<3;i++){
            for(int j=0;j<37;j++)R[37*i+j]=block[3*(label%2)+i][at[j]];
            if(abs(R[37*i])==1&&++c>2){A z{};z[37*i]=1;offset.push_back(z);}
            for(int j=0;j<6;j++)if(abs(R[37*i+(1<<j)])==1)for(int s:{1,-1}){
                A x{},y{},z{};
                int h=(37+s*(1<<j))%37;
                rep.push_back(37*i+h);
                for(int l=0;l<3;l++,h=h*10%37){
                    int r=37*i+h;
                    x[r]=1;y[r]=l;z[r]=l*l%3;
                    id[r]=u.size();
                }
                u.push_back(x);b1.push_back(y);b2.push_back(z);
            }
        }
        n=u.size();
        u.insert(u.end(),offset.begin(),offset.end());N=u.size();
        assert(c==2+label%2&&N<=31&&n>=24&&n<=30);
        for(int p:rep)mir.push_back(id[p/37*37+37-p%37]);
        b1.insert(b1.end(),b2.begin(),b2.end());
        Mat mx(36,V(2*n));
        for(int j=0;j<2*n;j++){
            auto f=value(b1[j]);
            for(int a=0;a<36;a++)mx[a][j]=f.l[a/18][a%18];
        }
        Lin M(mx,2*n);
        for(int j:M.free)if(j<n){v.push_back(combination(b1,M.dir(j)));fr.push_back(j);}
                     else{w.push_back(combination(b1,M.dir(j)));}
        K=v.size();
        assert((int)w.size()==K&&K<=12);
        for(int j=0;j<K;j++){
            for(A a:{v[j],w[j]}){
                auto z=value(a);for(auto&h:z.l)for(int b:h)assert(!b);
            }
            for(int i=0;i<n;++i){
                int p=rep[i],p1=p/37*37+(p*10%37),p2=p/37*37+(p*26%37);
                assert(m(-w[j][p1]-w[j][p2])==v[j][p1]);
            }
        }
    }
};

using B=uint32_t;

U inv(U a){return (a<<32)|(a>>32);}
U plus3(U x,U y){return inv(x&y)|((x^y)&inv(~(x|y)));}
U negadd(U x,U y){return plus3(x,inv(y));}
U by(U a,int c){return !c?0:c==1?a:inv(a);}
B nonz(U a){return B(a|a>>32);}
int val(U a,int i){return int((a>>i)&1)+2*int((a>>(i+32))&1);}
U unit(int i){return U(1)<<i;}
struct Two{ U x=0,y=0; };
Two sum2(Two a,Two b){return {plus3(a.x,b.x),plus3(a.y,b.y)};}
Two neg2(Two a){return {inv(a.x),inv(a.y)};}
Two packed(const Forms&f){
    Two c;
    for(int i=0;i<18;i++){
        c.x|=by(unit(i),f.q[0][i]);
        c.y|=by(unit(i),f.q[1][i]);
    }
    return c;
}
struct Solver{
    int r=0;B used=0;U h[18]{},key[18]{},kernel[31]{};
    Two reduce(U c,U p=0)const{
        B hset=used;
        while(hset){
            int j=__builtin_ctz(hset);hset&=hset-1;
            int d=val(c,j);
            if(d){c=negadd(c,by(h[j],d));p=negadd(p,by(key[j],d));}
        }
        return {c,p};
    }
    int basis(const U*col,int n){
        used=0;r=0;int e=0;
        for(int i=0;i<n;i++){
            auto z=reduce(col[i],unit(i));U a=z.x,b=z.y;
            if(!a){kernel[e++]=b;continue;}
            int p=__builtin_ctz(nonz(a));
            used|=B(1)<<p;
            if(val(a,p)==2){a=inv(a);b=inv(b);}
            h[p]=a;key[p]=b;++r;
        }
        assert(r+e==n);return e;
    }
};
U applycols(const U*a,U v){
    U z=0;
    B bits=nonz(v);
    while(bits){int i=__builtin_ctz(bits);bits&=bits-1;
        z=plus3(z,((v>>i)&1)?a[i]:inv(a[i]));
    }
    return z;
}
struct Table:Data{
    Two g[24]{},f[24][24]{},p[24][31]{};
    U reflect[12]{};
    void make(int label){
        prepare(label);
        vector<A> base=v;base.insert(base.end(),w.begin(),w.end());
        for(auto&x:u) {
            auto q=value(x);auto y=packed(q);assert(!y.x&&!y.y);
            for(auto&a:q.l)for(int i:a)assert(!i);
        }
        for(int i=0;i<2*K;i++){
            g[i]=packed(value(base[i]));
            for(int j=0;j<=i;j++){
                Two t=packed(value(add(base[i],base[j])));
                f[i][j]=f[j][i]=sum2(t,neg2(sum2(g[i],g[j])));
            }
            for(int j=0;j<N;j++){
                auto h=sum2(packed(value(add(base[i],u[j]))),neg2(g[i]));
                p[i][j]=h;
                if(i<K)assert(!h.y);
            }
        }
        for(int i=0;i<K;i++){
            for(int j=0;j<K;j++){
                int z=rep[mir[fr[j]]],l=z/37*37+10*z%37;
                reflect[i]|=by(unit(j),v[i][l]);
            }
        }
        for(int j=0;j<K;j++)assert(applycols(reflect,reflect[j])==unit(j));
    }
    int ternary(U z)const{
        int ret=0;
        for(int i=K-1;i>=0;i--)ret=3*ret+val(z,i);return ret;
    }
    U decode(int j)const{
        U z=0;
        for(int i=0;i<K;i++,j/=3)z|=by(unit(i),j%3);
        return z;
    }
    Two calc(U a,U b=0)const{
        Two z;
        for(int i=0;i<2*K;i++){
            int d=val(i<K?a:b,i%K);if(!d)continue;
            Two x=g[i];if(d==2)x=sum2(neg2(x),f[i][i]);
            for(int j=0;j<i;j++){
                int e=val(j<K?a:b,j%K);
                if(e)x=sum2(x,d==e?f[i][j]:neg2(f[i][j]));
            }
            z=sum2(z,x);
        }
        return z;
    }
    A phase(U a,U b,U c)const{
        A z{};
        auto plus=[&](const vector<A>&space,U t){
            for(int i=0;i<(int)space.size();i++)if(val(t,i))z=add(z,space[i],val(t,i));
        };
        plus(v,a);plus(w,b);plus(u,c);return z;
    }
    template<class V>void row(U a,int lo,V what)const{
        for(int j=0;j<N;j++){
            Two tmp{};
            for(int i=0;i<K;i++)if(val(a,i))tmp=sum2(tmp,val(a,i)==1?p[lo+i][j]:neg2(p[lo+i][j]));
            what(j,tmp);
        }
    }
};

struct Family{
    Two q{};
    U col[31];
};
struct Fast{
    U h[18];
    bool member(U*col,int n,U v){
        B present=0;
        for(int i=0;i<=n;i++){
            U t=(i<n?col[i]:v);
            while(t){
                int j=__builtin_ctz(nonz(t));
                if(!(present>>j&1)){
                    if(i==n)return false;
                    present|=B(1)<<j;
                    h[j]=(t>>j&1)?t:inv(t);
                    break;
                }
                U p=(t>>j&1)?inv(h[j]):h[j];
                t=plus3(t,p);
            }
        }
        return true;
    }
};
struct Range:Table{
    vector<Two> qv;
    vector<U> digit;
    int h0,h1;
    int here[31];
    // One pass through the reduction map for each of the four groups.
    Two cvt[4][1024];
    Family table[2][729]{};
    U checked=0,expected=0,pass2=0,pass1=0,exact=0,small=0,hit=0,open=0;
    U widths[32]{},ranks[19]{},sumkey=0;
    int tag=-1;
    bool deep=false;
    void start(int label){
        make(label);
        h0=K/2;h1=K-h0;
        for(int i=0;i<pw[K];i++){
            U a=decode(i);digit.push_back(a);qv.push_back(calc(a));
            assert(ternary(a)==i);
        }
    }
    void setup_map(const Solver&s){
        for(int j=0;j<4;j++){
            Two* t=cvt[j];
            t[0]={};
            int top=min(5,18-5*j);
            for(int i=0;i<top;i++){
                Two plus=s.reduce(unit(i+5*j));
                for(int l=0;l<(1<<i);l++)for(int h=0;h<(1<<i);h++)if(!(h&l)){
                    int code=l|(h<<5);
                    t[code|(1<<i)]=sum2(t[code],plus);
                    t[code|(32<<i)]=sum2(t[code],neg2(plus));
                }
            }
        }
    }
    Two reduce_map(U x)const{
        Two a[4];
        for(int j=0;j<4;j++){
            U y=x>>(5*j);
            a[j]=cvt[j][(y&31)|((y>>27)&992)];
        }
        return sum2(sum2(a[0],a[1]),sum2(a[2],a[3]));
    }
    void expand(Family&z,U*l,const Solver&M,int e){
        for(int j=0;j<e;j++)z.col[j]=applycols(l,M.kernel[j]);
        for(int i=0;i<M.r;i++)z.col[e+i]=l[here[i]];
    }
    void layout(U b,const Solver&M,int e,U *left){
        for(int i=0;i<N;i++)here[i]=-1;
        B free=0;
        for(int i=0;i<e;i++)free|=B(1)<<(31-__builtin_clz(nonz(M.kernel[i])));
        int z=0;
        for(int i=0;i<N;i++)if(!(free>>i&1))here[z++]=i;
        assert(z==M.r);
        table[0][0].q=calc(0,b);
        expand(table[0][0],left,M,e);
        table[1][0]=Family{};
        for(int h=0;h<2;h++){
            Family *t=table[h];
            for(int u=0;u<(h?h1:h0);u++){
                int i=u+h*h0;
                U l[31];for(int j=0;j<N;j++)l[j]=p[i][j].x;
                Family f{};
                for(int j=0;j<K;j++)if(val(b,j))f.q=sum2(f.q,val(b,j)==1?this->f[i][K+j]:neg2(this->f[i][K+j]));
                expand(f,l,M,e);
                for(int a=0;a<pw[u];a++){
                    auto &one=t[pw[u]+a], &two=t[2*pw[u]+a];
                    one.q=sum2(t[a].q,f.q);
                    two.q=sum2(t[a].q,neg2(f.q));
                    for(int j=0;j<N;j++){
                        one.col[j]=plus3(t[a].col[j],f.col[j]);
                        two.col[j]=negadd(t[a].col[j],f.col[j]);
                    }
                }
            }
        }
    }
    void signs(U a,U b,U off){
        ++exact;
        auto z=phase(a,b,off);
        if((exact&(exact-1))==0){
            auto q=value(z);
            for(int i=0;i<2;i++)for(int j=0;j<18;j++)assert(!q.q[i][j]&&!q.l[i][j]);
        }
        U words[9]{};
        for(int i=0;i<111;i++){
            int t=i/37,j=i%37,x=R[i],d=z[i];
            for(int r=0;r<3;r++){
                int s=(abs(x)==3?x/3:r==d?-x:x);
                if(s<0)words[t+3*r]|=unit(j);
            }
        }
        int norm=0,total=0;
        for(U v:words){int x=37-2*__builtin_popcountll(v);total+=x;norm+=x*x;}
        assert(total==1);if(norm>585)return;
        ++small;
        for(int h=0;h<=4;h++)for(int r=0;r<(h?12:6);r++){
            int j=1<<(r%6);if(r>=6)j=37-j;
            int e=-1;
            for(int k=0;k<3;k++,j=10*j%37){
                int c=0;
                for(int i=0;i<9;i++){
                    U v=words[(i+h)%9];
                    c+=__builtin_popcountll(words[i]&((v>>j)|(v<<(37-j))));
                }
                if(e<0)e=c;else if(e!=c)return;
            }
        }
        ++hit;
        cout<<"hit "<<t<<" "<<tag<<" "<<ternary(a);
        for(U v:words)cout<<" "<<v;
        cout<<endl;
    }
    void restore(U a,U b,U off,const U*dirs,int m){
        if(!m){signs(a,b,off);return;}
        --m;
        restore(a,b,off,dirs,m);
        restore(a,b,plus3(off,dirs[m]),dirs,m);
        restore(a,b,negadd(off,dirs[m]),dirs,m);
    }
    void finish(U a,U b,int dim,Two high,U*mat,int e,U low,const Solver&M){
        Solver S;
        int null=S.basis(mat,e);
        auto sol=S.reduce(low);
        assert(sol.x==0);
        U off=plus3(high.y,applycols(M.kernel,sol.y)),dirs[31];
        for(int j=0;j<null;j++)dirs[j]=applycols(M.kernel,S.kernel[j]);
        if(pass1<3){auto verify=value(phase(a,b,off));for(auto&h:verify.q)for(int n:h)assert(!n);}
        ++pass1;++widths[null];sumkey+=U(dim*7+null+1)*U(1+tag)+ternary(a);
        if(null>11&&!deep){
            ++open;
            cout<<"wide "<<t<<" "<<tag<<" "<<ternary(a)<<" "<<null<<endl;
        }else restore(a,b,off,dirs,null);
    }
    void run(int x){
        tag=x;U b=digit[x],rb=applycols(reflect,b);
        if(ternary(rb)<x)return;
        U e2[31],e1[31];row(b,K,[&](int i,Two c){e2[i]=c.y;e1[i]=c.x;});
        Solver M;int e=M.basis(e2,N);
        ++ranks[M.r];
        setup_map(M);layout(b,M,e,e1);
        int idx=x?__builtin_ctz(nonz(b)):K;
        int step=pw[idx];
        expected+=pw[K-(x!=0)]-(x==0);
        U mat[31];
        for(int p=0;p<pw[K];p+=3*step){
            for(int q=p;q<p+step;++q){
                if(!x&&!q)continue;
                ++checked;
                auto &l=table[0][q%pw[h0]], &r=table[1][q/pw[h0]];
                Two y=sum2(qv[q],sum2(l.q,r.q));
                Two g=reduce_map(y.y);
                if(g.x)continue;
                ++pass2;
                U z=y.x;
                for(int i=0;i<M.r;i++){
                    U u=plus3(l.col[e+i],r.col[e+i]);
                    z=plus3(z,by(u,val(g.y,here[i])));
                }
                for(int j=0;j<e;j++)mat[j]=plus3(l.col[j],r.col[j]);
                Fast F;
                if(F.member(mat,e,z)){
                    finish(digit[q],b,M.r,g,mat,e,z,M);
                }
            }
        }
    }
    void print(int lo,int hi)const{
        assert(checked==expected);
        cout<<"done "<<t<<" "<<lo<<" "<<hi<<" "<<n<<" "<<N<<" "<<K
            <<" "<<checked<<" "<<pass2<<" "<<pass1<<" "<<exact<<" "<<small<<" "<<hit
            <<" "<<open<<" "<<sumkey;
        for(auto x:ranks)cout<<" "<<x;
        for(auto x:widths)cout<<" "<<x;
        cout<<endl;
    }
};
int main(int argc,char**argv){
    init();for(int i=1;i<20;i++)pw[i]=3*pw[i-1];
    assert(argc>=4);
    int label=atoi(argv[1]);Range r;r.start(label);r.deep=argc>4;
    cerr<<"prep "<<double(clock())/CLOCKS_PER_SEC<<endl;
    int lo=atoi(argv[2]),hi=min(pw[r.K],atoi(argv[3]));assert(lo>=0&&lo<hi);
    // Positive control. Evaluate a known sign word with a=b=0.
    if(argc==6&&string(argv[4])=="control"){
        U k=strtoull(argv[5],nullptr,10),off=0;
        for(int j=0;j<r.N;j++,k/=3)off|=by(unit(j),k%3);
        assert(!k);r.tag=0;r.signs(0,0,off);assert(r.hit==1);
        return 0;
    }
    for(int i=lo;i<hi;i++)r.run(i);
    r.print(lo,hi);
    cerr<<"total "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
