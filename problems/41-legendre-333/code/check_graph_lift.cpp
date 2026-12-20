// Independent graph calculation. Symbolic signed products and six half planes.
// Build the retained side by placing the exceptional sign in each triple.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
static int action;
using U=uint64_t;
using Bits=bitset<333>;
using X=array<int,9>;
using P=array<int,111>;
using I=array<int,3>;
static void need(bool yes){if(!yes){cerr<<"phase check failed\n";exit(2);}}
[[maybe_unused]] static int mod(int z){return (z%3+3)%3;}
[[maybe_unused]] static int ipow(int h){int n=1;while(h--)n*=3;return n;}
static int centre(int y){int r=y%6;if(r<0)r+=6;need(r==1||r==5);return r==1?1:-1;}
[[maybe_unused]] static int sum(const Bits& a,int s){
    return 333-2*int((a^((a>>s)|(a<<(333-s)))).count());
}
static X short_word(const Bits& a){
    X x{};
    for(int i=0;i<333;i++)x[i%9]+=a[i]?-1:1;
    return x;
}
static void check(const Bits& bits,const P& p,const X& x){
    need(short_word(bits)==x);
    for(int i=0;i<333;i++)need(bits[i]==bits[(10+111*action)*i%333]);
    for(int i=0;i<111;i++)
        need(p[i]==3-2*(int(bits[i])+int(bits[i+111])+int(bits[i+222])));
}
static int lag[18],orb[37],spin[37];
static void prepare(){
    int k=0;
    for(int s=1;s<111;s++)if(s%37){
        int a=s;
        for(int d:{1,10,100}){
            int z=s*d%111;
            a=min({a,z,111-z});
        }
        if(a==s){need(k<18);lag[k++]=a;}
    }
    need(k==18);
    orb[0]=12;
    for(int i=0,j=1;i<36;i++,j=j*2%37){orb[j]=i%12;spin[j]=2*(i/12)%3;}
}
struct Initial {
    vector<Bits> group[3];
    struct Node{
        int coeff;array<Bits,3> mask;
    };
    vector<Node> mixed;
    int t;
    void visit(int i,I goal,Bits word){
        if(i==int(mixed.size())){
            if(goal==I{})group[t].push_back(word);
            return;
        }
        auto& v=mixed[i];
        for(int h=0;h<3;h++){
            int k=v.coeff>0?h:2-h;
            if(t==1&&!i&&k)continue;
            auto x=goal;
            if(!t)x[k]-=v.coeff;
            visit(i+1,x,word|v.mask[k]);
        }
    }
    void init(const P& v,const X& x){
        for(t=0;t<3;t++){
            I goal{};
            Bits start;
            int baseline=0;
            for(int i=t;i<333;i+=3){
                if(i%37==0){start[i]=t?v[i%111]<0:centre(x[i%9])<0;continue;}
                if(abs(v[i%111])==3)start[i]=v[i%111]<0;
            }
            mixed.clear();
            for(int h=0;h<12;h++){
                Node u{};
                for(int i=t;i<333;i+=3)if(orb[i%37]==h){
                    u.coeff=v[i%111];
                    if(abs(u.coeff)==1)for(int z=0;z<3;z++)
                        u.mask[z][i]=(mod((i%9)/3-action*spin[i%37]*t)==z)==(u.coeff>0);
                }
                baseline+=u.coeff<0;
                if(abs(u.coeff)==1)mixed.push_back(u);
            }
            if(!t)for(int h=0;h<3;h++){
                int y=x[t+3*h];
                int z=37-y-2*(centre(y)<0);
                need(z%6==0);goal[h]=z/6-baseline;
            }
            visit(0,goal,start);
        }
    }
    Bits get(const I& v)const{
        Bits b;
        for(int j=0;j<3;j++){
            need(v[j]>=0&&v[j]<int(group[j].size()));
            b|=group[j][v[j]];
        }
        return b;
    }
};

// Independent phase check for projected templates at order 111.
// Sites of a triple are indexed by the residue modulo 111. We expand
// each sign correlation symbolically and use ordinary arithmetic mod 3.
// The 19 coordinates are packed in 3-bit lanes. On adding two trits,
// the bit 2 of the sum plus 1 detects exactly the lanes needing subtraction.
static constexpr int m=19,M=32,F=6,T=729,N=2187;
static constexpr U ones=((U(1)<<63)-1)/7;
static U add(U x,U y){U t=x+y;return t-3*(((t+ones)>>2)&ones);}
static U mul(U x,int k){return k==0?0:k==1?x:add(x,x);}
static U slot(int j,int k){return U(mod(k))<<(3*j);}
static int read(U a,int j){return int((a>>(3*j))&7);}
using V=array<int,M>;
struct Term{int a,b,c,s;}; // s (x_b - x_a + c)^2 with -1 indexing zero
struct Form{
    int n=0,who[111],alpha[111];
    P p;
    X y;
    int constant[m]{},intercept[m]{};
    int linear[m][M]{};
    vector<Term> polys[m];
    void addsite(int j,int i,int value){if(i>=0)linear[j][i]+=value;}
    void build(const P& data,const X& sums){
        p=data;y=sums;
        fill(who,who+111,-1);
        fill(alpha,alpha+111,0);
        for(int i=110;i>=0;i--){
            if(i%37==0){
                if(abs(p[i])==1){
                    int c=0;
                    for(int k=0;k<3;k++)if(centre(y[i%3+3*k])==-p[i]){alpha[i]=k;c++;}
                    need(c==1);
                }
                continue;
            }
            if(i>10*i%111||i>100*i%111)continue;
            int t=i%3,a=p[i];
            if(!t)constant[18]+=2*(a<0);
            if(abs(a)==3)continue;
            need(n<M);
            for(int k=0,j=i;k<3;k++,j=10*j%111){
                who[j]=n;alpha[j]=mod(action*k*t);
            }
            if(!t){polys[18].push_back({-1,n,0,a});linear[18][n]=a;}
            n++;
        }
        need(n>=27&&n<=32);
        for(int j=0;j<18;j++)for(int i=0;i<111;i++){
            int u=(i+lag[j])%111;
            int h=abs(p[i])==1,k=abs(p[u])==1;
            if(!h||!k){
                if(h!=k)constant[j]+=p[i]*p[u]/3;
                continue;
            }
            int c=alpha[u]-alpha[i]-(i%3+lag[j])/3;
            int s=-p[i]*p[u];
            polys[j].push_back({who[i],who[u],c,s});
            intercept[j]+=s*(1-2*c);
            addsite(j,who[i],2*s);
            addsite(j,who[u],-2*s);
        }
    }
    Bits word(const V& t)const{
        Bits b;
        for(int i=0;i<333;i++){
            int u=i%111,q=p[u];
            int h=who[u]<0?alpha[u]:mod(t[who[u]]+alpha[u]);
            b[i]=abs(q)==3?q<0:((i%9)/3==h)==(q>0);
        }
        return b;
    }
};
struct Change{
    int n;
    V column[M]{}; // coefficient vector for each x_i in the new basis
    void reduce(const Form& f){
        n=f.n;
        int a[m][M+m]{},idx[M]{};
        for(int j=0;j<m;j++){
            for(int i=0;i<n;i++)a[j][i]=mod(f.linear[j][i]);
            a[j][n+j]=1;
        }
        for(int i=0;i<n;i++)idx[i]=i;
        for(int j=0;j<m;j++){
            int col=j;
            while(col<n&&!a[j][col])col++;
            need(col<n);
            for(int t=0;t<m;t++)swap(a[t][j],a[t][col]);
            swap(idx[j],idx[col]);
            if(a[j][j]!=1)for(int l=0;l<n+m;l++)a[j][l]=mod(-a[j][l]);
            for(int t=0;t<m;t++)if(t!=j){
                int z=a[t][j];
                for(int l=0;l<n+m;l++)a[t][l]=mod(a[t][l]-z*a[j][l]);
            }
        }
        for(int i=m;i<n;i++)column[idx[i]][i]=1;
        for(int i=0;i<m;i++){
            for(int j=0;j<m;j++)column[idx[i]][j]=a[i][n+j];
            for(int j=m;j<n;j++)column[idx[i]][j]=mod(-a[i][j]);
        }
    }
    V recover(const V& z)const{
        V x{};
        for(int i=0;i<n;i++){
            for(int j=0;j<n;j++)x[i]+=column[i][j]*z[j];
            x[i]=mod(x[i]);
        }
        return x;
    }
};
struct Expanded{
    U c=0,l[M]{},q[M][M]{};
    void convert(const Form& f,const Change& g){
        for(int j=0;j<m;j++){
            int k=f.constant[j];
            int linear[M]{},square[M][M]{};
            for(auto t:f.polys[j]){
                V a{};
                for(int i=0;i<f.n;i++)
                    a[i]=(t.b<0?0:g.column[t.b][i])-(t.a<0?0:g.column[t.a][i]);
                k+=t.c*t.c*t.s;
                for(int i=0;i<f.n;i++)if(a[i]){
                    int y=t.s*a[i];
                    linear[i]+=2*y*t.c;
                    square[i][i]+=y*a[i];
                    for(int r=0;r<i;r++)square[r][i]+=2*y*a[r];
                }
            }
            c|=slot(j,k);
            for(int i=0;i<f.n;i++){
                l[i]|=slot(j,linear[i]);
                for(int r=0;r<=i;r++)q[r][i]|=slot(j,square[r][i]);
            }
        }
    }
};
static V digs(int first,int val){
    V z{};
    while(val){z[first++]=val%3;val/=3;}
    return z;
}
struct Section{
    U h=0,weight[M]{};
    void init(const Expanded& e,int n,const V& v,int first,int last,bool lin){
        for(int i=first;i<last;i++)if(v[i]){
            if(lin)h=add(h,mul(e.l[i],v[i]));
            h=add(h,e.q[i][i]);
            for(int k=i+1;k<last;k++)h=add(h,mul(e.q[i][k],v[i]*v[k]%3));
            for(int k=last;k<n;k++)weight[k]=add(weight[k],mul(e.q[i][k],v[i]));
        }
    }
};
using Set=bitset<T>;
static int digits[T][F];
static Set dots[T][3];
static void startup(){
    prepare();
    for(int i=0;i<T;i++){
        int v=i;
        for(int j=0;j<F;j++){digits[i][j]=v%3;v/=3;}
    }
    for(int i=0;i<T;i++)for(int l=0;l<T;l++){
        int d=0;
        for(int j=0;j<F;j++)d+=digits[i][j]*digits[l][j];
        dots[i][d%3].set(l);
    }
}
constexpr int tested=6;
struct Suffix{
    int cut;
    U pure[T];
    // first six constraints, indexed by affine part
    using Chunks=array<U,12>;
    vector<Chunks> table[tested];
    void init(const Expanded& e,int n){
        cut=n-F;
        Set layers[tested][3]{};
        for(int i=0;i<T;i++){
            Section s;
            s.init(e,n,digs(cut,i),cut,n,false);
            pure[i]=s.h;
            for(int j=0;j<tested;j++)layers[j][read(s.h,j)].set(i);
        }
        for(int j=0;j<tested;j++){
            table[j].resize(3*T);
            for(int i=0;i<T;i++)for(int b=0;b<3;b++){
                Set mask;
                for(int a=0;a<3;a++)mask|=layers[j][a]&dots[i][mod(-b-a)];
                for(int t=0;t<12;t++){
                    table[j][3*i+b][t]=(mask&Set(~U(0))).to_ullong();
                    mask>>=64;
                }
            }
        }
    }
    template<class Fn>void seek(U rhs,const U* w,Fn fn)const{
        Chunks mask{};
        for(int j=0;j<tested;j++){
            int k=0;
            for(int l=F-1;l>=0;l--)k=3*k+read(w[l],j);
            auto& layer=table[j][3*k+read(rhs,j)];
            if(!j)mask=layer;
            else for(int l=0;l<12;l++)mask[l]&=layer[l];
        }
        // Enumerate only its set bits without assuming a bitset memory layout.
        for(int j=0;j<T;j+=64){
            for(U p=mask[j/64];p;p&=p-1){
                int k=j+__builtin_ctzll(p);
                U q=add(rhs,pure[k]);
                for(int l=0;l<F;l++)q=add(q,mul(w[l],digits[k][l]));
                if(!q)fn(k);
            }
        }
    }
};
struct Right{
    V z{};
    U negated=0;
    void measured(const Bits& a,bool direct){
        for(int j=0;j<18;j++){
            int h=sum(a,lag[j]),k=sum(a,lag[j]+111);
            z[j]=direct?k-h:h-k;
            negated|=slot(j,direct?-h:h+2);
        }
    }
    void counts(const X& x,int j,int u,int v){
        (void)x;
        z[18+j]=u-v;
        negated|=slot(18+j,-u-v);
    }
    void margin(const X& x){
        int count[9];
        for(int i=0;i<9;i+=3){
            int s=37-x[i]-2*(centre(x[i])<0);need(s%6==0);count[i]=s/6;
        }
        counts(x,0,count[3],count[6]);
    }
};
struct Engine{
    Form f;
    Change g;
    Expanded e;
    vector<Section> lookup[3],pre;
    Suffix tail;
    U testedRows=0,matches=0,exact=0,all=0;
    void init(const P& b,const X& y){
        f.build(b,y);
        g.reduce(f);
        e.convert(f,g);
        tail.init(e,f.n);
        for(int k=0;k<3;k++){
            lookup[k].resize(N);
            for(int i=0;i<N;i++)
                lookup[k][i].init(e,f.n,digs(7*k,i),7*k,min(m,7*k+7),true);
        }
        pre.resize(ipow(tail.cut-m));
        for(int i=0;i<int(pre.size());i++)pre[i].init(e,f.n,digs(m,i),m,tail.cut,false);
    }
    template<class Fn> void solve(Right t,Fn fn)const{
        int code[3]{};
        for(int i=m-1;i>=0;i--){
            t.z[i]=mod(t.z[i]-f.intercept[i]);
            code[i/7]=3*code[i/7]+t.z[i];
        }
        auto& a=lookup[0][code[0]];
        auto& b=lookup[1][code[1]];
        auto& c=lookup[2][code[2]];
        U base=add(e.c,add(t.negated,add(c.h,add(b.h,a.h))));
        for(int i=7;i<14;i++)base=add(base,mul(a.weight[i],t.z[i]));
        for(int i=14;i<m;i++)base=add(base,mul(add(a.weight[i],b.weight[i]),t.z[i]));
        U w[M];
        for(int i=m;i<f.n;i++)
            w[i]=add(add(e.l[i],a.weight[i]),add(b.weight[i],c.weight[i]));
        for(int i=0;i<int(pre.size());i++){
            auto& p=pre[i];
            U v=add(base,p.h);
            int z=i;
            for(int k=m;k<tail.cut;k++){
                v=add(v,mul(w[k],z%3));z/=3;
            }
            U slope[F];
            for(int k=0;k<F;k++)slope[k]=add(w[tail.cut+k],p.weight[tail.cut+k]);
            tail.seek(v,slope,[&](int last){
                V result=t.z;
                int j=i;
                for(int k=m;k<tail.cut;k++){result[k]=j%3;j/=3;}
                for(int k=0;k<F;k++)result[tail.cut+k]=digits[last][k];
                fn(g.recover(result));
            });
        }
    }
    void planted(){
        U seed=173;
        for(int j=0;j<5;j++){
            V x{};
            for(int i=0;i<f.n;i++){
                seed=seed*6364136223846793005ULL+1442695040888963407ULL;
                x[i]=int((seed>>30)%3);
            }
            auto w=f.word(x);
            auto y=short_word(w);
            check(w,f.p,y);
            Right t;
            t.measured(w,true);t.margin(y);
            bool found=false;
            solve(t,[&](const V& v){if(x==v)found=true;});
            need(found);
        }
    }
    void run(const X& y,const Bits& a,const Right& rhs){
        testedRows++;
        Right t=rhs;t.margin(y);
        solve(t,[&](const V& v){
            matches++;
            Bits b=f.word(v);auto x=short_word(b);
            check(b,f.p,x);
            Right q;q.measured(b,true);q.margin(x);
            for(int j=0;j<m;j++)need(mod(t.z[j]-q.z[j])==0);
            need(t.negated==q.negated);
            int lag0=0;
            if(x==y){
                exact++;
                for(int d=1;d<333;d++)if(sum(a,d)+sum(b,d)!=-2){lag0=d;break;}
                if(!lag0)all++;
            }
            if(x!=y)return;
            cout<<"hit ";
            for(int i=0;i<333;i++)cout<<(a[i]?'-':'+');
            cout<<" ";
            for(int i=0;i<333;i++)cout<<(b[i]?'-':'+');
            cout<<" "<<lag0<<" "<<(lag0?sum(a,lag0)+sum(b,lag0):0)<<"\n";
        });
    }
};

using Z=int64_t;
static constexpr int R=25846362,scale=500000;
static int cs[333];
static int binof(int x){return x<0?-((-x+scale-1)/scale):x/scale;}
struct Plane{
    int bottom,top,width;
    vector<U> table;
    const U* cap(int h)const{
        int a=min(top,binof(h));
        return a<bottom?nullptr:&table[(a-bottom)*width];
    }
    void init(const vector<int>& data){
        int n=int(data.size());
        width=(n+63)/64;
        bottom=binof(*min_element(data.begin(),data.end()));
        top=binof(*max_element(data.begin(),data.end()));
        table.resize((top+1-bottom)*width);
        for(int j=0;j<n;j++){
            int k=binof(data[j])-bottom;
            table[k*width+j/64]|=U(1)<<(j%64);
        }
        for(int j=width;j<int(table.size());j++)table[j]|=table[j-width];
    }
};
struct Freq{int x,y;};
using Forms=array<Freq,36>;
static void transform(const vector<Bits>& blocks,int t,int tail,vector<Forms>& z){
    z.resize(blocks.size());
    // The direct character (1+3l, 2^h) is rotated by -l times the
    // tail index in units of 120 degrees. On the tail l is irrelevant.
    for(int h=0,f=1;h<12;h++,f=f*2%37)for(int l=0;l<(t==tail?1:3);l++){
        int x[333]{},y[333]{};
        for(int i=t;i<333;i+=3){
            int a=((37+9*f+111*l)*i+111*l*(3-tail))%333;
            x[i]=cs[a];y[i]=cs[(a+111)%333];
        }
        for(size_t j=0;j<z.size();j++){
            int a=0,b=0;
            for(int i=t;i<333;i+=3){
                int s=blocks[j][i]?-1:1;
                a+=s*x[i];b+=s*y[i];
            }
            z[j][12*l+h]={a,b};
        }
    }
}
struct Job{
    int id,lo,hi;
    X y;P other;Engine engine;
    U fp=0,squares=0;
    static U hash(const Bits& a){
        U q=0;
        for(int d=0;d<6;d++){
            U z=0;
            for(int k=0;k<64&&64*d+k<333;k++)if(a[64*d+k])z|=U(1)<<k;
            q=q*100003+z;
        }
        return q;
    }
    X x;P data;
    Initial init;
    U visits=0,kept=0;
    int order[3]={0,1,2};
    vector<Forms> d[3];
    Plane axis[12][6];
    void preparePlanes(){
        for(int h=0;h<12;h++){
            vector<int> w[6];
            for(auto& z:d[2]){
                auto [a,b]=z[h];
                int j=0;
                for(int t:{a,-a,b,-b,a+b,-a-b})w[j++].push_back(t);
            }
            for(int i=0;i<6;i++)axis[h][i].init(w[i]);
        }
    }
    void pair(int i,int j){
        int n=int(d[2].size());
        visits+=n;
        Forms g;
        int hi=0,ht=-1000000000;
        const U* pointers[72];int m=0;
        for(int h=0;h<12;h++){
            int a[3],b[3],c[3];
            for(int q=0;q<3;q++){
                int z=12*q+h;
                a[q]=d[0][i][z].x+d[1][j][z].x;
                b[q]=d[0][i][z].y+d[1][j][z].y;
                c[q]=a[q]+b[q];g[z]={a[q],b[q]};
            }
            int k=0;
            for(auto w:{a,b,c}){
                int lo=min({w[0],w[1],w[2]}),up=max({w[0],w[1],w[2]});
                for(int v:{up,-lo}){
                    auto& p=axis[h][k++];
                    if(R-v>=p.top*scale)continue;
                    const U* z=p.cap(R-v);
                    if(!z)return;
                    if(v>ht){ht=v;hi=m;}
                    pointers[m++]=z;
                }
            }
        }
        if(m)swap(pointers[0],pointers[hi]);
        for(int h=0;64*h<n;h++){
            U w=m?pointers[0][h]:~U(0);
            for(int l=1;l<m&&w;l++)w&=pointers[l][h];
            if(!m&&n-64*h<64)w&=(U(1)<<(n-64*h))-1;
            while(w){
                int k=h*64+__builtin_ctzll(w);w&=w-1;
                need(k<n);
                bool good=true;
                for(int t=0;t<36;t++){
                    int f=t%12;
                    Z u=g[t].x+d[2][k][f].x,v=g[t].y+d[2][k][f].y;
                    if(3*u*u+(u+2*v)*(u+2*v)>3*Z(R)*R){good=false;break;}
                }
                if(good){
                    I v{};
                    v[order[0]]=i;v[order[1]]=j;v[order[2]]=k;
                    Bits a=init.get(v);
                    if((kept&(kept-1))==0)check(a,data,x);
                    U f=hash(a);fp+=f;squares+=f*f;
                    Right r;r.measured(a,false);engine.run(y,a,r);
                    kept++;
                }
            }
        }
    }
    void run(){
        init.init(data,x);
        auto& b=init.group;
        sort(order,order+3,[&](int i,int j){
            return b[i].size()==b[j].size()?i<j:b[i].size()<b[j].size();
        });
        cout<<"trial "<<id<<"\nblocks 0";
        for(int t=0;t<3;t++){
            cout<<" "<<b[t].size();need(!b[t].empty());
            transform(b[order[t]],order[t],order[2],d[t]);
        }
        cout<<"\n";
        preparePlanes();
        need(0<=lo&&lo<hi&&hi<=int(d[0].size()));
        engine.init(other,y);engine.planted();
        for(int i=lo;i<hi;i++)
            for(int j=0;j<int(d[1].size());j++)pair(i,j);
        need(kept==engine.testedRows);
        cout<<"audit "<<id<<" "<<action<<" "<<lo<<" "<<hi<<" "<<visits<<" "<<kept<<" "<<fp<<" "<<squares<<" "<<engine.matches<<" "<<engine.exact<<" "<<engine.all<<endl;
    }
};

int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    startup();
    int v,id;need(bool(cin>>v)&&v==25846028);
    for(auto& i:cs)need(bool(cin>>i)&&abs(i)<=1000000);
    while(cin>>id){
        auto t=clock();Job w{};w.id=id;
        int interval;need(bool(cin>>action>>w.lo>>w.hi>>interval)&&!interval);
        need(action==1||action==2);
        for(int& x:w.x)need(bool(cin>>x));
        for(int& x:w.data)need(bool(cin>>x));
        for(int& x:w.y)need(bool(cin>>x));
        for(int& x:w.other)need(bool(cin>>x));
        w.run();
        cerr<<id<<" "<<(clock()-t)/double(CLOCKS_PER_SEC)<<endl;
    }
    need(cin.eof());
}
