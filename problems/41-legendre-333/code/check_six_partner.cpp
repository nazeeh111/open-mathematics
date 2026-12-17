// Independent phase check for the nine doubly even projected templates.
// Sites of a triple are indexed by the residue modulo 111. We expand
// each sign correlation symbolically and use ordinary arithmetic mod 3.
#include "audit_six.hpp"
// The 21 coordinates are packed in 3-bit lanes. On adding two trits,
// the bit 2 of the sum plus 1 detects exactly the lanes needing subtraction.
static constexpr int m=21,M=30,F=6,T=729,N=2187;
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
            constant[18+t]+=2*(a<0);
            if(abs(a)==3)continue;
            need(n<M);
            for(int k:{1,10,100})who[i*k%111]=n;
            polys[18+t].push_back({-1,n,0,a});
            linear[18+t][n]=a;
            n++;
        }
        need(n==28||n==30);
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
            int h=who[u]<0?alpha[u]:t[who[u]];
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
        for(int i=0;i<9;i++){
            int s=37-x[i]-2*(centre(x[i])<0);need(s%6==0);count[i]=s/6;
        }
        for(int i=0;i<3;i++)counts(x,i,count[i+3],count[i+6]);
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
                lookup[k][i].init(e,f.n,digs(7*k,i),7*k,7*k+7,true);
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
    void run(int task,int seq,const X& y,const I& k,const Bits& a,const Right& rhs){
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
            cout<<"hit "<<task<<" "<<seq;
            for(int h:k)cout<<" "<<h;
            cout<<" ";
            for(int i=0;i<333;i++)cout<<(b[i]?'-':'+');
            cout<<" "<<lag0<<" "<<(lag0?sum(a,lag0)+sum(b,lag0):0)<<"\n";
        });
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    startup();
    int j;
    while(cin>>j){
        clock_t t=clock();P p,q;X x;
        for(auto& a:p)need(bool(cin>>a));
        for(auto& a:x)need(bool(cin>>a));
        for(auto& a:q)need(bool(cin>>a));
        int n;need(bool(cin>>n)&&n>0);
        vector<X> ys(n);
        for(auto& y:ys)for(int& a:y)need(bool(cin>>a));
        Initial init;init.init(p,x);
        string token;int k;
        need(bool(cin>>token>>k)&&token=="trial"&&j==k);
        need(bool(cin>>token>>k)&&token=="blocks"&&k==0);
        for(auto& l:init.group)need(bool(cin>>k)&&k==int(l.size()));
        vector<I> indices;
        while(cin>>token&&token!="visit"){
            I a{stoi(token),0,0};need(bool(cin>>a[1]>>a[2]));
            indices.push_back(a);
        }
        U count,length;
        need(token=="visit"&&bool(cin>>k>>count>>token>>length));
        need(k==0&&token=="retained"&&length==indices.size());
        for(int i=0;i<n;i++){
            Engine w;w.init(q,ys[i]);w.planted();
            U progress=0;
            for(auto& idx:indices){
                auto bits=init.get(idx);
                if((progress&(progress-1))==0)check(bits,p,x);
                Right r;r.measured(bits,false);
                w.run(j,i,ys[i],idx,bits,r);
                progress++;
            }
            cout<<"examined "<<j<<" "<<i<<" "<<w.f.n<<" "<<w.testedRows<<" "
                <<w.matches<<" "<<w.exact<<" "<<w.all<<endl;
        }
        cerr<<j<<" "<<(clock()-t)/double(CLOCKS_PER_SEC)<<endl;
    }
    need(cin.eof());
}
