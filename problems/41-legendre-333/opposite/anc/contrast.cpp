// Independent enumeration. Use ordinary triple contrasts and norms in Z,
// modulo 9. A walk by single digit increments updates a cyclic square.
// Solve the remaining linear equations by rows, then sum integer lags.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>
#include <iostream>
#include <cstdint>
using namespace std;
#ifdef NDEBUG
#error Keep assertions enabled
#endif

namespace audit {
using W=uint64_t;
using V=array<int,3>;
using E=pair<V,V>;
int residue(int k){return (k%3+3)%3;}
int difference(V a){return a[1]-a[2];}
int total(V a){return a[0]+a[1]+a[2];}
int sq(int t){return t*t;}
int weight(V a){return sq(a[0])+sq(a[1])+sq(a[2]);}
constexpr W mark(int i){return W(1)<<i;}
constexpr W full=mark(37)-1,half=mark(19)-1,side=half-1;
int pop(W w){return __builtin_popcountll(w);}
int first(W w){return __builtin_ctzll(w);}
int last(W w){return 63-__builtin_clzll(w);}
struct Vec{
    W pos=0,minus=0;
    W mask()const{return pos|minus;}
    int get(int i)const{return ((pos>>i)&1)+2*((minus>>i)&1);}
    Vec cut(W m)const{return {pos&m,minus&m};}
    Vec operator-()const{return {minus,pos};}
    Vec operator+(Vec t)const{
        W l=~mask(),r=~t.mask();
        return {(pos&r)|(t.pos&l)|(minus&t.minus),
            (minus&r)|(t.minus&l)|(pos&t.pos)};
    }
    Vec rot(int j)const{
        return {((pos<<j)&full)|(pos>>(37-j)),
            ((minus<<j)&full)|(minus>>(37-j))};
    }
    void put(int i,int v){
        if(v==1)pos|=mark(i);
        if(v==2)minus|=mark(i);
    }
    int dot(Vec y)const{
        return residue(pop(pos&y.pos)+pop(minus&y.minus)-pop(pos&y.minus)-pop(minus&y.pos));
    }
    Vec mult(Vec t)const{
        Vec ans;
        for(W w=pos;w;w&=w-1)ans=ans+t.rot(first(w));
        for(W w=minus;w;w&=w-1)ans=ans+-t.rot(first(w));
        return ans;
    }
};
Vec mono(int i,int a){Vec p;p.put(i,residue(a));return p;}
struct Choice{
    int energy=0,fix=0,m=0,b=0;
    // fix=-1 means choose v freely with w=m*v+b.  For fixed v, b=-1
    // means all values of w are allowed.
    vector<E> list[3][3];
    void describe(){
        int n=0;
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(!list[i][j].empty())n++;
        for(int a=0;a<3;a++)for(int d=-1;d<3;d++)for(int c=-1;c<3;c++){
            if(c<0 && d<0)continue;
            int agree=0;
            for(int x=0;x<3;x++)for(int y=0;y<3;y++){
                bool legal=(d==-1||d==x)&&(c<0||(a*x+c)%3==y);
                agree+=legal==!list[x][y].empty();
            }
            if(agree==9){fix=d;m=d<0?a:0;b=c;return;}
        }
        cerr<<"unsupported column count "<<n<<endl;abort();
    }
};
struct Choices{
    vector<Choice> by[3][3];
    void init(int x,int y,V h,V k,bool ordinary,bool origin){
        auto generate=[origin](int sum,V u){
            vector<V> list;
            for(int bits=0;bits<64;bits++){
                V v{};
                for(int i=0;i<3;i++)v[i]=2*((bits>>(2*i))&3)-3-u[i];
                if(total(v)!=sum)continue;
                if(origin && v[1]!=v[2])continue;
                bool ok=true;
                for(int i=0;i<3;i++)ok&=abs(v[i]-u[i])<=3;
                if(ok)list.push_back(v);
            }
            return list;
        };
        auto A=generate(x,h),B=generate(y,k);
        for(V a:A)for(V b:B){
            int p=difference(a),q=difference(b);
            if((p+q)%3)continue;
            int l=a[0]-(x+2*int(origin))/3, r=b[0]-(y+2*int(origin))/3;
            int s=residue(p),t=residue(l+r),v=residue(l-r),w=residue((p+q)/3);
            auto &g=by[s][t];
            int e=weight(a)+weight(b)-(origin?0:6);
            auto h0=find_if(g.begin(),g.end(),[&](auto &o){
                if(o.energy!=e)return false;
                return !origin||o.list[v][w].size()!=0;
            });
            if(h0==g.end()){g.emplace_back();h0=g.end()-1;h0->energy=e;}
            h0->list[v][w].push_back({a,b});
        }
        for(int u=0;u<3;u++)for(int v=0;v<3;v++){
            auto &g=by[u][v];
            if(origin&&u){assert(g.empty());continue;}
            sort(g.begin(),g.end(),[](auto &x,auto &y){return x.energy<y.energy;});
            for(auto &c:g)c.describe();
            if(ordinary){
                assert(g.size()==size_t((!u&&!v)?2:1));
                if(u)assert(g[0].energy==16&&g[0].fix==-1);
                else if(v)assert(g[0].energy==24&&g[0].fix>=0&&g[0].b<0);
                else assert(g[0].energy==0&&g[0].fix==0&&g[0].b==0&&
                    g[1].energy==48&&g[1].fix>=0&&g[1].b<0);
            }else if(!origin)for(auto &c:g)assert(c.energy>=6);
        }
    }
};
struct Equation {
    Vec row[19];
    W exposed=0;
    bool feed(Vec v){
        while(v.mask()>1){
            int j=last(v.mask());
            if((v.minus>>j)&1)v=-v;
            if(!row[j].mask()){
                row[j]=v;exposed|=mark(j);
                return true;
            }
            v=v+-row[j];
        }
        return !v.mask();
    }
    Vec solve(Vec x)const{
        x.pos|=1;
        for(W m=exposed;m;m&=m-1){
            int j=first(m);
            x.put(j,residue(-row[j].dot(x)));
        }
        return x.cut(side);
    }
};
struct Profile {
    int label,cap=0;
    V u[37]{},v[37]{};
    Choices table[2][19];
    Vec given,shift;
    W abnormal=0;
    int irregular=0,index[2]{};
    set<pair<int,int>> rows;
    set<int> sums;
    uint64_t results[6]{};
    void input(){
        int a,b,n;
        cin>>label>>a>>b>>n;assert(cin&&n>0&&n<=2);
        u[0]={0,a,-a};v[0]={0,b,-b};
        while(n--){
            int t,j;V z;
            cin>>t>>j>>z[0]>>z[1]>>z[2];assert(cin&&j>0&&j<=18&&!(abnormal&mark(j)));
            assert((t==0||t==1)&&total(z)==0&&weight(z)==2);
            auto &r=t?v:u;
            r[j]=z;r[37-j]={-z[0],-z[2],-z[1]};abnormal|=mark(j);index[irregular++]=j;
        }
        cap=662-36*6;
        Vec e,f,h,k;
        int s=0,t=0;
        for(int j=0;j<37;++j){
            cap-=weight(u[j])+weight(v[j]);
            s+=u[j][1];t+=v[j][1];
            e.put(j,residue(difference(u[j])));f.put(j,residue(difference(v[j])));
            h.put(j,residue(u[j][0]));k.put(j,residue(v[j][0]));
        }
        given=-(e.mult(e)+f.mult(f));
        shift=-(e.mult(h)+f.mult(k));
        for(int h=-21;h<=21;h+=2)for(int l=-21;l<=21;l+=2){
            int r=(1-h)/2,z=(1-l)/2;
            if((r+s)%2&&(z+t)%2&&sq(h)+sq(l)+sq(r+s)+sq(r-s)+sq(z+t)+sq(z-t)==446){
                rows.insert({h,l});sums.insert(residue(h-l));
            }
        }
        assert(!rows.empty());
        set<int> qr;
        for(int j=1;j<37;j++)qr.insert(sq(j)%37);
        for(int m=0;m<2;m++)for(int j=0;j<19;j++){
            int r=qr.count(j)?3:-3;if(m)r=-r;
            table[m][j].init(j?r:1,j?-r:1,u[j],v[j],j&&!(abnormal&mark(j)),j==0);
        }
    }
    Vec d,s,coeff[19];
    int orientation;
    Choice* chosen[19]{};
    int A[111],B[111];
    void check(int j,Vec x,Vec y){
        if(j==19){
            results[3]++;
            int a=0,b=0;
            for(int i=0;i<111;i+=3){a+=A[i];b+=B[i];}
            if(!rows.count({a,b}))return;
            results[4]++;
            for(int h=110;h>=0;h--){
                int total=0;
                for(int i=0;i<111;i++)total+=A[i]*A[(i+h)%111]+B[i]*B[(i+h)%111];
                if(total!=668*int(h==0)-6)return;
            }
            results[5]++;return;
        }
        const auto &list=chosen[j]->list[x.get(j)][y.get(j)];
        if(list.empty())cerr<<"unexpected empty cell "<<label<<" "<<j<<" "<<x.get(j)<<" "<<y.get(j)<<endl;
        assert(!list.empty());
        for(auto p:list){
            for(int t=0;t<3;t++){
                int l=(75*j+37*t)%111;
                A[l]=p.first[t]+u[j][t];B[l]=p.second[t]+v[j][t];
                A[(111-l)%111]=p.first[t]-u[j][t];B[(111-l)%111]=p.second[t]-v[j][t];
            }
            check(j+1,x,y);
        }
    }
    void complete(Vec freeVals,W freeCols,Vec forced,Equation &eq){
        if(freeCols){
            int k=first(freeCols);
            for(int i=0;i<3;i++){
                Vec z=freeVals;z.put(k,i);complete(z,freeCols-mark(k),forced,eq);
            }
            return;
        }
        Vec x=eq.solve(freeVals)+forced,y=shift;
        for(int j=1;j<=18;j++){
            int l=(coeff[j].dot(x)+shift.get(j))%3;
            y.pos&=~mark(j);y.minus&=~mark(j);y.put(j,l);
        }
        results[2]++;
        check(0,x,y);
    }
    void eliminate(){
        results[1]++;
        Vec forced;W unknown=0;
        for(int j=0;j<19;j++){
            int f=chosen[j]->fix;
            if(f==-1)unknown|=mark(j);
            else forced.put(j,f);
        }
        assert(!(unknown&1));
        Equation eq;
        for(int j=1;j<=18;j++){
            const auto &p=*chosen[j];
            if(p.b==-1)continue;
            Vec z=coeff[j]+mono(j,-p.m);
            Vec line=z.cut(unknown);
            line.put(0,residue(z.dot(forced)+shift.get(j)-p.b));
            if(!eq.feed(line))return;
        }
        Vec sumrow{0,unknown};
        int k=forced.get(0)-pop(forced.pos&side)+pop(forced.minus&side);
        for(int val:sums){
            auto m=eq;
            Vec x=sumrow;
            x.put(0,residue(k-val));
            if(m.feed(x))complete({},unknown&~m.exposed,forced,m);
        }
    }
    void extras(int n,W can){
        if(!n){eliminate();return;}
        while(pop(can)>=n){
            int j=last(can);can^=mark(j);
            auto &v=table[orientation][j].by[0][0];
            chosen[j]=&v[1];
            extras(n-1,can);
            chosen[j]=&v[0];
        }
    }
    void outside(int n,W can,int left){
        if(n<0){
            if(left>=0&&left%48==0&&left<=48*pop(can))extras(left/48,can);
            return;
        }
        int j=index[n];
        auto &v=table[orientation][j].by[d.get(j)][s.get(j)];
        for(auto &a:v)if(left>=a.energy){
            chosen[j]=&a;
            outside(n-1,can,left-a.energy);
        }
    }
    void run(Vec x,Vec square){
        results[0]++;
        s=given+-square;
        W nz=x.mask()&side&~abnormal;
        W mid=s.mask()&side&~(nz|abnormal);
        W can=side&~(nz|mid|abnormal);
        int left=cap-2*(16*pop(nz)+24*pop(mid));
        if(left<2*irregular*6)return;
        auto &center=table[0][0].by[0][s.get(0)];
        if(center.empty())return;
        d=x;
        for(int i=1;i<=18;i++){
            // Coefficient of the jth even position in a product with d
            // is d(i-j)+d(i+j), with the single term at j=0.
            Vec y=x.rot(37-i)+-x.rot(i);
            coeff[i]=y.cut(side)+mono(0,x.get(i));
        }
        for(orientation=0;orientation<2;orientation++){
            for(W m=side&~abnormal;m;){
                int j=last(m);m^=mark(j);
                chosen[j]=&table[orientation][j].by[x.get(j)][s.get(j)][0];
            }
            for(auto &g:center)if(g.energy<=left){
                chosen[0]=&g;
                assert(!((left-g.energy)%2));
                outside(irregular-1,can,(left-g.energy)/2);
            }
        }
    }
};
Vec part[19],square[19];
void change(Vec &x,Vec &q,int i){
    q=q+square[i]+-(x.rot(i)+-x.rot(37-i));
    x=x+part[i];
}
}
int main(int argc,char **argv){
    using namespace audit;
    assert(argc==3);
    int start=atoi(argv[1]),stop=atoi(argv[2]),n;
    assert(0<=start&&start<stop&&stop<=729);
    cin>>n;assert(cin && n>0 && n<=64);
    vector<Profile> profiles(n);
    for(auto &p:profiles)p.input();
    for(int i=1;i<=18;i++){
        part[i]=mono(i,1)+mono(37-i,2);
        square[i]=part[i].mult(part[i]);
    }
    for(int c=start;c<stop;c++){
        int val=c;
        Vec x;
        for(int j=13;j<=18;j++){
            for(int k=0;k<val%3;k++)x=x+part[j];
            val/=3;
        }
        Vec z=x.mult(x);
        for(int i=0;i<531441;i++){
            for(auto &p:profiles)p.run(x,z);
            int t=i+1,j=1;
            do{
                change(x,z,j);
                if(t%3)break;
                t/=3;j++;
            }while(j<=12);
        }
        assert((x.mult(x)+-z).mask()==0);
        for(auto &p:profiles){
            assert(p.results[0]==531441);
            cout<<c<<" "<<p.label;
            for(auto &a:p.results){cout<<" "<<a;a=0;}
            cout<<"\n";
        }
        cout<<flush;
    }
}
