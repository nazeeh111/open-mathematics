// Second test of the four-class column condition via integer row differences.
#include <array>
#include <algorithm>
#include <iostream>
#include <string>
#include <vector>
#include <cstdint>
#include <cstdlib>
using namespace std;
using I=uint64_t;
using Bits=uint32_t;
constexpr int N=27,D=18;
using X=array<int,N>;
using Ph=array<array<int,37>,2>;
using Vec=array<I,3>;
using Word=array<Vec,2>;
constexpr int co[2]={2,-1};
void require(bool v){if(!v){cerr<<"bad row difference test\n";exit(3);}}
int m3(int x){return (x%3+3)%3;}
int type0[2][37],cls[37],axes[D],pow3[D+1],nt,ny;
I positive[2],negative[2];
bool mixed;
struct Coord{
    int side=0,j=0,sign=0,pivot=-1,parameter=-1,coeff=0,k=0;
    int value(int t,const X&y)const{
        int z=parameter<0?0:(t/pow3[parameter])%3;
        return m3(sign*(y[pivot]+k+coeff*z));
    }
};
vector<Coord> coord;

int digits[2][3][37];
void values(Ph const&a){
    for(int r:{0,1})for(int t=0;t<3;t++){
        digits[r][t][0]=t?0:co[r];
        for(int j=1;j<37;j++){
            int u=type0[r][j],k=m3(t-a[r][j]);
            if(abs(u)==2)digits[r][t][j]=u/2*(k? -1:2);
            else digits[r][t][j]=u*(k==2?-1:k);
        }
    }
}
int lag(int d,int k){
    int b=0;
    for(int j=0;j<37;j++){
        int i=(j+d)%37;
        for(int r:{0,1})for(int t=0;t<3;t++)
            b+=digits[r][t][j]*digits[r][(t+k)%3][i];
    }
    return b;
}
Ph lift(int key,const X&v){
    Ph a{};
    for(auto &q:coord)a[q.side][q.j]=q.value(key,v);
    return a;
}
void init(string s){
    pow3[0]=1;
    for(int j=0;j<18;j++)pow3[j+1]=3*pow3[j];
    int e=1;
    for(int j=0;j<36;j++,e=e*2%37){
        cls[e]=j%4;
        for(int r:{0,1}){
            auto u=s[r*4+j%4]-'b';
            if(u==2&&(j+r)%2==0)u=-2;
            if(u==-1)negative[r]|=I(1)<<e;
            if(u==1)positive[r]|=I(1)<<e;
            mixed|=abs(u)==2;
            type0[r][e]=u;
        }
    }
    for(int j=0,x=1;j<9;j++,x=x*16%37){
        axes[j]=x;axes[j+9]=2*x%37;
    }
    values(Ph{});
    for(int d:axes){
        vector<int> P,M;
        for(int r:{0,1})for(int b:{1,-1}){
            int j=b==1?d:37-d;
            auto u=type0[r][j];
            if(!u)continue;
            int k=coord.size();coord.push_back({r,j,b});
            if(abs(u)==2)coord[k].pivot=ny++;
            else (m3(b*co[r]*u)==1?P:M).push_back(k);
        }
        int z=m3(lag(d,0));
        if(P.size()==M.size()){
            if(!P.size())require(!z);
            else{
                for(size_t k=0;k<P.size();k++){
                    auto& l=coord[P[k]];
                    l.pivot=coord[M[k]].pivot=ny++;
                    if(k+1==P.size())l.k=z;
                    if(P.size()==2){l.parameter=nt;l.coeff=k?-1:1;}
                }
                if(P.size()==2)nt++;
            }
        }else{
            auto& a=P.empty()?M:P;
            require(a.size()==3&&P.size()+M.size()==3);
            for(int j:a)coord[j].pivot=ny;
            coord[a[2]].k=P.empty()?-z:z;
            coord[a[1]].parameter=coord[a[2]].parameter=nt;
            coord[a[1]].coeff=1;coord[a[2]].coeff=-1;
            ny++;nt++;
        }
    }
    require((nt==18&&ny==18)||(nt==9&&(ny==18||ny==27)));
    // Verify rotation by 16 on the two antipodal classes.
    for(int i=0;i<18;i++)require(axes[i]*16%37==axes[i/9*9+(i+1)%9]);
}
bool canonical(int k){
    for(int j=1;j<9;j++){
        int x=(k%pow3[j])*pow3[9-j]+k/pow3[j];
        if(x<k)return false;
    }
    return true;
}
using Col=array<int,D>;
Col rhs(int key,const X& v){
    values(lift(key,v));
    Col a{};
    for(int d=1;d<=D;d++){
        int u=lag(d,0),w=lag(d,1);
        require(!(u%3)&&!(w%3));
        a[d-1]=m3((w-u)/3);
    }
    return a;
}
struct Basis{
    int h[D][N+D]{},rank=0,piv[D]{};
    vector<X> kernel;
    Col b{};
    Basis(int key){
        b=rhs(key,X{});
        for(int i=0;i<D;i++)h[i][ny+i]=1;
        for(int j=0;j<ny;j++){
            X u{};u[j]=1;auto q=rhs(key,u);
            for(int i=0;i<D;i++)h[i][j]=m3(b[i]-q[i]);
        }
        for(int j=ny-1;j>=0;j--){
            int r=rank;while(r<D&&!h[r][j])r++;
            if(r==D)continue;
            swap(h[r],h[rank]);
            if(h[rank][j]==2)for(int&x:h[rank])x=m3(-x);
            for(int i=0;i<D;i++)if(i!=rank&&h[i][j]){
                int m=h[i][j];
                for(int l=0;l<ny+D;l++)h[i][l]=m3(h[i][l]-m*h[rank][l]);
            }
            piv[rank++]=j;
        }
        for(int j=0;j<ny;j++)if(find(piv,piv+rank,j)==piv+rank){
            X a{};a[j]=1;
            for(int k=0;k<rank;k++)a[piv[k]]=m3(-h[k][j]);
            kernel.push_back(a);
        }
    }
    int project(Col const& c,X& v)const{
        int z=0;
        for(int r=0;r<D;r++){
            int a=0;
            for(int i=0;i<D;i++)a+=c[i]*h[r][ny+i];
            if(r<rank)v[piv[r]]=a%3;
            else z=z*3+a%3;
        }
        return z;
    }
};
Word encode(const Ph& a){
    Word w{};
    for(int r:{0,1})for(int i=1;i<37;i++)if(type0[r][i])w[r][a[r][i]]|=I(1)<<i;
    return w;
}
Ph decode(const Word& w){
    Ph a{};
    for(int r:{0,1})for(int j=1;j<37;j++)for(int t=0;t<3;t++)
        if(w[r][t]>>j&1)a[r][j]=t;
    return a;
}
Word plus0(const Word& a,const Word& b){
    Word v{};
    for(int r:{0,1})for(int t=0;t<3;t++)
        for(int u=0;u<3;u++)v[r][(t+u)%3]|=a[r][t]&b[r][u];
    return v;
}
Word minus0(const Word& b){
    auto a=b;
    for(int i:{0,1})swap(a[i][1],a[i][2]);
    return a;
}
I rot(I x,int d){return (x>>d)|((x&((I(1)<<d)-1))<<(37-d));}
struct Digits{I a,b;};
inline int sign_at(Digits v,int j){return int((v.a>>j)&1)-int((v.b>>j)&1);}
struct WordRows{Digits a[2][3];};
WordRows masks(const Word&v){
    WordRows w{};
    for(int r:{0,1})for(int j=0;j<3;j++){
        I p=v[r][(j+2)%3],q=v[r][(j+1)%3];
        w.a[r][j]={(p&positive[r])|(q&negative[r]),(p&negative[r])|(q&positive[r])};
    }
    return w;
}
int score(const WordRows& v,int d,int k){
    int total=0;
    for(int r:{0,1}){
        auto& x=v.a[r];
        total+=co[r]*(sign_at(x[k],d)+sign_at(x[(3-k)%3],37-d));
        for(int t=0;t<3;t++){
            auto a=x[t],b=x[(t+k)%3];
            I u=rot(b.a,d),w=rot(b.b,d);
            total+=__builtin_popcountll((a.a&u)|(a.b&w))-__builtin_popcountll((a.a&w)|(a.b&u));
        }
    }
    return total;
}
I total=0,feasible=0,dims[19]{},stats[19]{};
int current;
constexpr int checks=7;
void confirm(Word const&w){
    if(mixed)values(decode(w));
    auto u=masks(w);
    for(int d=1;d<=18;d++){
        if(mixed){
            if(lag(d,0)||lag(d,1))return;
        }else if(score(u,d,0)||score(u,d,1))return;
        ++stats[d];
    }
    values(decode(w));
    for(int d=1;d<=36;d++)for(int t=0;t<3;t++)require(lag(d,t)==0);
    cout<<"case "<<current;
    for(auto row:w)for(I a:row)cout<<" "<<a;
    cout<<endl;
}
void check(Word const&w){
    values(decode(w));
    auto u=masks(w);
    for(int d=1;d<=18;d++){
        int a=lag(d,0),b=lag(d,1),c=lag(d,2);
        require(a+b+c==0&&a%3==0&&b%3==0&&(a-b)%9==0);
        if(!mixed)require(a==score(u,d,0)&&b==score(u,d,1)&&c==score(u,d,2));
    }
}
// Pack seven independent polynomial evaluations as trits and use
// the bottom three variables as indices in a 27-element universe.
struct T{
    Bits x=0,y=0;
    T operator+(T q) const{return {(x&~(q.x|q.y))|(q.x&~(x|y))|(y&q.y),
                                   (y&~(q.x|q.y))|(q.y&~(x|y))|(x&q.x)};}
    T neg()const{return {y,x};}
    T operator-(T q)const{return *this+q.neg();}
    T times(int k)const{return k==2?neg():k?*this:T{};}
    T shift(int k)const{return {x<<k,y<<k};}
    int get(int d)const{return ((x>>(4*d))&1)+2*((y>>(4*d))&1);}
    int digit(int d)const{return int(((x>>(4*d))&15)|(((y>>(4*d))&15)<<4));}
};
T probe(Word const&w){
    auto u=masks(w);
    T z;
    for(int d=0;d<checks;d++){
        int b=score(u,d+1,0);require(!(b%3));
        int x=m3(b/3);
        if(x==1)z.x|=Bits(1)<<(4*d);
        if(x==2)z.y|=Bits(1)<<(4*d);
    }
    return z;
}
struct Low{
    int n=0;
    T sq[18]{},h[18][18]{},coef[18]{};
    int digit[18]{};
    Bits table[checks][256]{};
    Word orig,inc[18][3];
    void visit(int k,T z){
        if(k==2){
            stats[0]+=27;
            Bits mask=(Bits(1)<<27)-1;
            for(int i=0;i<checks&&mask;i++)mask&=table[i][z.digit(i)];
            for(;mask;mask&=mask-1){
                int code=__builtin_ctz(mask);
                Word w=orig;
                for(int j=0;j<n;j++){
                    int v=j<3?code/pow3[j]%3:digit[j];
                    if(v)w=plus0(w,inc[j][v]);
                }
                T b=probe(w);
                require(!b.x&&!b.y);
                confirm(w);
            }
            return;
        }
        for(int j=0;j<3;j++){
            digit[k]=j;
            visit(k-1,j?z+sq[k]+coef[k].times(j):z);
            for(int i=3;i<k;i++)coef[i]=coef[i]+h[i][k];
        }
    }
    void go(Word base,vector<Word> const& directions){
        orig=base;n=directions.size();
        require(9<=n&&n<=18);
        T constant=probe(base);
        T initial=constant;
        Word sample=base;
        for(int i=0;i<n;i++){
            inc[i][1]=directions[i];inc[i][2]=minus0(directions[i]);
            T a=probe(plus0(base,inc[i][1]))-constant;
            T b=probe(plus0(base,inc[i][2]))-constant;
            // a=L+Q, b=-L+Q.
            sq[i]=(a+b).neg();coef[i]=b-a;
            if(i<3)initial=initial+coef[i].shift(i+1);
            for(int j=0;j<i;j++){
                T u=probe(plus0(plus0(base,directions[j]),directions[i]));
                h[j][i]=u-constant-a-coef[j]-sq[j];
            }
            sample=plus0(sample,directions[i]);
        }
        check(sample);
        T z=constant;
        for(int j=0;j<n;j++){
            z=z+coef[j]+sq[j];
            for(int i=0;i<j;i++)z=z+h[i][j];
        }
        T exact=probe(sample);
        require(z.x==exact.x&&z.y==exact.y);
        for(int i=3;i<n;i++)for(int j=0;j<3;j++)coef[i]=coef[i]+h[j][i].shift(j+1);
        for(int d=0;d<checks;d++)for(int u=0;u<27;u++){
            int x=u%3,y=u/3%3,t=u/9;
            int v=sq[0].get(d)*x*x+sq[1].get(d)*y*y+sq[2].get(d)*t*t+
                h[0][1].get(d)*x*y+h[0][2].get(d)*x*t+h[1][2].get(d)*y*t;
            for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){
                int k=m3(-v-a*x-b*y-c*t);
                int word=0,j=0;
                for(int f:{k,a,b,c}){if(f)word|=1<<(j+4*(f-1));j++;}
                table[d][word]|=Bits(1)<<u;
            }
        }
        visit(n-1,initial);
    }
};
vector<Word> changes(Basis const&a){
    vector<Word> w;
    auto z=minus0(encode(lift(0,X{})));
    for(auto y:a.kernel)w.push_back(plus0(z,encode(lift(0,y))));
    return w;
}
void nine(int key){
    total++;
    Basis a(key);
    X y{};
    if(a.project(a.b,y))return;
    feasible++;dims[a.kernel.size()]++;
    auto w=encode(lift(key,y));
    check(w);
    if(!mixed){
        Low v;
        v.go(w,changes(a));
    }else{
        require(!a.kernel.size());
        ++stats[0];confirm(w);
    }
}
void eighteen(int lo,int hi){
    Basis a(0);
    int f=int(a.kernel.size());
    require(f<=3&&ny==18&&!mixed);
    vector<Word> null{encode(Ph{})};
    for(auto w:changes(a)){
        int n=null.size();null.resize(n*3);
        for(int i=n;i<n*3;i++)null[i]=plus0(null[i-n],w);
    }
    vector<Word> words;
    vector<int> needs;
    for(int i=0;i<19683;i++){
        Col b=rhs(i*19683,X{});
        X y{};
        for(int j=0;j<D;j++)b[j]=m3(b[j]-a.b[j]);
        int q=a.project(b,y);
        needs.push_back(q);
        words.push_back(plus0(encode(lift(i*19683,y)),minus0(encode(lift(0,X{})))));
    }
    for(current=lo;current<hi;current++)if(canonical(current)){
        total+=19683;
        Col b=rhs(current,X{});
        X y{};
        int r=a.project(b,y),q=0;
        for(int i=0;i<f;i++)q+=m3(-(r/pow3[i]%3))*pow3[i];
        Word u=encode(lift(current,y));
        bool first=true;
        for(int i=0;i<19683;i++)if(needs[i]==q){
            feasible++;dims[f]++;
            Word v=plus0(u,words[i]);
            if(first){check(v);first=false;}
            for(auto &k:null){++stats[0];confirm(plus0(k,v));}
        }
    }
}
int main(int argc,char**argv){
    require(argc==4);
    string name=argv[1];int lo=atoi(argv[2]),hi=atoi(argv[3]);
    require(name.size()==8&&0<=lo&&lo<hi&&hi<=19683);
    init(name);
    if(nt==9){
        for(current=lo;current<hi;current++)if(canonical(current))nine(current);
    }else eighteen(lo,hi);
    I n=0;
    for(int i=0;i<=18;i++)n+=dims[i]*pow3[i];
    require(n==stats[0]);
    cout<<"shard "<<name<<" "<<lo<<" "<<hi<<" "<<total<<" "<<feasible;
    for(I u:dims)cout<<" "<<u;
    for(I u:stats)cout<<" "<<u;
    cout<<endl;
}
