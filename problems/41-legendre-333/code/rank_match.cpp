// Restore opposite pairs of entries from one of the two rank congruences.
// All sums of the second congruence are in F_167^6. Keep collisions.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using D=array<int,6>;
struct E {int a=0,b=0;};
static E operator+(E x,E y){return {x.a+y.a,x.b+y.b};}
static E operator-(E x,E y){return {x.a-y.a,x.b-y.b};}
static E operator*(E x,int k){return {x.a*k,x.b*k};}
static bool operator==(E x,E y){return x.a==y.a&&x.b==y.b;}
static E units[7]={{0,0},{1,0},{0,1},{-1,-1},{-1,0},{0,-1},{1,1}};
static E read(char c){int k=c-'a';return {k/5-2,k%5-2};}
static int norm(E y){return y.a*y.a+y.b*y.b-y.a*y.b;}
static void need(bool ok){if(!ok){cerr<<"inconsistent rank lift\n";exit(2);}}
static int mod(int x){return (x%167+167)%167;}
static D operator+(D x,const D& y){for(int i=0;i<6;i++)x[i]=mod(x[i]+y[i]);return x;}
static D operator-(D x,const D& y){for(int i=0;i<6;i++)x[i]=mod(x[i]-y[i]);return x;}
static D mul(D x,int k){for(int i=0;i<6;i++)x[i]=mod(x[i]*k);return x;}
static D unit(int i){D v{};v[i]=1;return v;}
using Center=array<E,3>;
using Pair=array<E,2>;
struct Option {D raw{};U packed=0;Pair a{};};
struct Slot {int j=-1;vector<Option> options;};
constexpr U ones=(U(1)<<50)+(U(1)<<40)+(U(1)<<30)+(U(1)<<20)+(U(1)<<10)+1;
static inline U add(U a,U b){
    U v=a+b;
    return v-(((v+345*ones)>>9)&ones)*167;
}
static inline U neg(U a){return add(167*ones-a,0);}
static U word(D y){U r=0;for(int i=0;i<6;i++)r|=U(mod(y[i]))<<(10*i);return r;}
static int get(U x,int k){return (x>>(10*k))&1023;}
static D col[36];
static D applied(int j,E v){return mul(col[j],v.a)+mul(col[j+18],v.b);}
static D center_term(Center v){
    D s{};
    for(int j=0;j<18;j++)s=s+applied(j,v[j/6]);
    return mul(s,-2);
}
static int sign0,tag;
static vector<Center> centers;
static U counter[10];
struct Change{
    D rows[6];
    int rank=0;
    Change(){for(int i=0;i<6;i++)rows[i]=unit(i);}
    D apply(const D& v)const{
        D y{};
        for(int i=0;i<6;i++){
            int s=0;
            for(int j=0;j<6;j++)s+=rows[i][j]*v[j];
            y[i]=mod(s);
        }
        return y;
    }
    bool append(D v){
        auto x=apply(v);
        int k=rank;
        while(k<6&&!x[k])k++;
        if(k==6)return false;
        swap(rows[k],rows[rank]);swap(x[k],x[rank]);
        int t=1;
        while(mod(t*x[rank])!=1)t++;
        rows[rank]=mul(rows[rank],t);
        for(int i=0;i<6;i++)if(i!=rank&&x[i])rows[i]=rows[i]-mul(rows[rank],x[i]);
        rank++;
        return true;
    }
};
struct Pow{int a=0,b=0;};
static int cs[333];
static Pow coeff[36][39][7];
static void prepare(){
    int cut;need(bool(cin>>cut)&&cut==25846028);
    for(int& x:cs)need(bool(cin>>x)&&abs(x)<=1000000);
    for(int h=0;h<36;h++){
        int k=1+3*(h/12),l=1<<(h%12);
        for(int i=0;i<39;i++)for(int c=1;c<=6;c++){
            // c corresponds to +/- omega^d.
            int t=i/13,j=i%13,sg=c<=3?1:-1,d=(c-1)%3;
            auto& o=coeff[h][i][c];
            for(int g:{1,10,26}){
                int v=j==12?0:g*(1<<j)%37;
                int a=(37*k*t+111*d+9*l*v)%333;
                o.a+=sg*cs[a];o.b+=sg*cs[(a+111)%333];
                if(j==12)break;
            }
        }
    }
}
static int unit_code(E x){
    for(int j=0;j<7;j++)if(units[j]==x)return j;
    need(false);return -1;
}
static int verify_power(const array<int,39>& x){
    for(int h=0;h<36;h++){
        int64_t a=0,b=0;
        for(int i=0;i<39;i++){
            auto w=coeff[h][i][x[i]];
            a+=w.a;b+=w.b;
        }
        if(4*(a*a+a*b+b*b)>3LL*12924000*12924000)return h;
    }
    return -1;
}
struct Cell{U pack;int prev;};
struct Table{
    vector<int> head;
    vector<Cell> data;
    int bits=0,drop=0;
    void init(int n,int rank){
        drop=rank*10;
        bits=9;
        while((1<<bits)<n*2&&bits<20)bits++;
        head.assign(1<<bits,-1);
        data.clear();data.reserve(n);
    }
    int key(U x)const{return int(((x>>drop)*11400714819323198485ULL)>>(64-bits));}
    void insert(U x){
        int k=key(x);
        int f=int(data.size());data.push_back({x,head[k]});head[k]=f;
    }
};
static Table table;
struct Engine{
    int id;
    E fixed[18];
    vector<Slot> a,b,piv;
    Change change;
    U test[2][7]{};
    int porder=0,count=0;
    Engine(int i,const string& s):id(i){
        need(s.size()==18);
        vector<Slot> v;
        for(int j=0;j<18;j++){
            fixed[j]=read(s[j]);
            Slot z;z.j=j;
            for(E x:units)for(E y:units)if(x+y*sign0==fixed[j]){
                E t=x-y*sign0;
                z.options.push_back({applied(j,t),0,{x,y}});
            }
            need(!z.options.empty());
            v.push_back(z);
        }
        sort(v.begin(),v.end(),[](const Slot& x,const Slot& y){
            return x.options.size()==y.options.size()?x.j<y.j:x.options.size()>y.options.size();
        });
        // Reserve one whole Eisenstein coordinate (two independent pivot directions).
        int l=v.front().j;
        need(change.append(col[l])&&change.append(col[l+18]));
        piv.push_back(v.front());v.erase(v.begin());
        // A further two-choice site may use only one more direction.
        for(size_t j=0;j<v.size();j++)if(v[j].options.size()==2){
            auto d=v[j].options[0].raw;
            need(v[j].options[1].raw==mul(d,-1));
            if(change.append(d)){piv.push_back(v[j]);v.erase(v.begin()+j);break;}
        }
        porder=change.rank;
        for(int j=0;j<int(piv.size());j++)for(int k=0;k<int(piv[j].options.size());k++){
            auto& y=piv[j].options[k];
            test[j][k]=word(mul(change.apply(y.raw),-1));
            need(!(test[j][k]>>(porder*10)));
        }
        if(tag==0){
            Slot z;
            for(Center c:centers)z.options.push_back({center_term(c),0,{}});
            a.push_back(z);
        }
        int m=tag?1:int(centers.size()),n=1;
        for(auto& y:v){
            if(m<=n){a.push_back(y);m*=int(y.options.size());}
            else{b.push_back(y);n*=int(y.options.size());}
        }
        reverse(a.begin(),a.end());reverse(b.begin(),b.end());
        if(m>n){swap(a,b);swap(m,n);}
        need(n>0&&n<100000000&&m>0);
        for(auto& y:a)for(auto& z:y.options)z.packed=word(change.apply(z.raw));
        for(auto& y:b)for(auto& z:y.options)z.packed=word(mul(change.apply(z.raw),-1));
        table.init(m,change.rank);
        counter[0]++;counter[1]+=m;counter[2]+=n;
    }
    static void restore(const vector<Slot>& cols,int i,Pair* x,int& c){
        for(auto it=cols.rbegin();it!=cols.rend();++it){
            int n=int(it->options.size()),k=i%n;i/=n;
            if(it->j<0)c=k;
            else x[it->j]=it->options[k].a;
        }
        need(i==0);
    }
    void hit(int i,int k,int g,int h){
        ++counter[4];
        Pair x[18]{};
        int c=tag?0:-1;
        restore(a,i,x,c);restore(b,k,x,c);
        need(c>=0);
        x[piv[0].j]=piv[0].options[g].a;
        if(piv.size()>1)x[piv[1].j]=piv[1].options[h].a;
        D val=tag?D{}:center_term(centers[c]);
        array<int,39> w{};
        int m=0;
        for(int j=0;j<18;j++){
            auto u=x[j][0],v=x[j][1];
            need(u+v*sign0==fixed[j]);
            val=val+applied(j,u-v*sign0);
            int z=j%6+13*(j/6);
            w[z]=unit_code(u);w[z+6]=unit_code(v);
            m+=int(w[z]!=0)+int(w[z+6]!=0);
        }
        need(val==D{});
        for(int t=0;t<3;t++)w[13*t+12]=unit_code(centers[c][t]);
        if(m>27)return;
        ++counter[5];
        int q=0;
        for(int j=0;j<18;j++)q+=norm(x[j][0]-x[j][1]);
        if(tag&&q<=26)return;
        ++counter[6];
        int bad=verify_power(w);
        if(bad<0)++counter[7];
        cout<<"v "<<id<<" "<<m<<" "<<q<<" "<<bad<<" ";
        for(int t:w)cout<<t;
        cout<<"\n";
    }
    void testone(U y){
        int k=count++;
        U mask=(U(1)<<(10*porder))-1;
        for(int i=table.head[table.key(y)];i!=-1;i=table.data[i].prev){
            U a=table.data[i].pack;
            if((a^y)&~mask)continue;
            ++counter[3];
            U r=add(a,neg(y));
            int h=0;
            if(piv.size()==2){
                if(get(r,2)==get(test[1][1],2))h=1;
                else if(get(r,2)!=get(test[1][0],2))continue;
            }
            for(int z=0;z<int(piv[0].options.size());z++){
                if(r==add(test[0][z],test[1][h])){hit(i,k,z,h);break;}
            }
        }
    }
    template<bool initial>void walk(int i,U y){
        auto& list=initial?a:b;
        if(i==int(list.size())){
            if constexpr(initial)table.insert(y);
            else testone(y);
            return;
        }
        for(auto& choice:list[i].options)walk<initial>(i+1,add(y,choice.packed));
    }
    void run(){
        walk<true>(0,0);walk<false>(0,0);
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    prepare();
    int n;need(bool(cin>>tag>>n)&&tag>=0&&tag<=3&&n>=1);
    sign0=tag?1:-1;
    for(auto& x:col)for(int& d:x)need(bool(cin>>d));
    centers.resize(n);
    for(auto& d:centers)for(auto& x:d)need(bool(cin>>x.a>>x.b));
    int j,q;string t;
    auto tm=clock();
    while(cin>>j>>q>>t){
        Engine e(j,t);e.run();
    }
    need(cin.eof());
    cout<<"done "<<tag;
    for(auto d:counter)cout<<" "<<d;
    cout<<endl;
    cerr<<(clock()-tm)/double(CLOCKS_PER_SEC)<<endl;
}
