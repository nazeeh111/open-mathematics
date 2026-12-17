// Integer lift test given candidates on one side and the two margins on the other.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
using Mask=array<U,6>;
using Dbl=array<U,12>;
using A=array<int,111>;
using X=array<int,9>;
using T=array<int,3>;
static void need(bool x){if(!x){cerr<<"inconsistent lift input\n";exit(2);}}
static int mod(int i){return (i%3+3)%3;}
static int crt(int r,int j){return (37*r+297*j)%333;}
static int sig(int x){return (x+600)%6==1?1:-1;}
static void set1(Mask& a,int i){a[i/64]|=U(1)<<(i%64);}
static int get1(const Mask& a,int i){return int(a[i/64]>>(i%64)&1);}
static void joinMask(Mask& a,const Mask& b){for(int i=0;i<6;i++)a[i]|=b[i];}
static Dbl doubled(const Mask& a){
    Dbl out{};
    for(int i=0;i<6;i++){ out[i]|=a[i];out[i+5]|=a[i]<<13;out[i+6]|=a[i]>>51; }
    return out;
}
static inline int countat(const Dbl& x,int d){
    int h=d/64,b=d%64,r=0;
    for(int j=0;j<6;j++){
        U m=x[j];if(j==5)m&=8191;
        U n=x[h+j]>>b;
        if(b)n|=x[h+j+1]<<(64-b);
        r+=__builtin_popcountll(m&n);
    }
    return r;
}
static int rep[13],cls[37],lag[18];
static void init(){
    cls[0]=12;rep[12]=0;
    for(int i=0,j=1;i<36;i++,j=j*2%37){cls[j]=i%12;if(i<12)rep[i]=j;}
    for(int i=0;i<18;i++)lag[i]=crt(i>=6,rep[i<6?i:i-6]);
}
static void verify(const Mask& a,const A& r,const X& x){
    A b{};X c{};
    for(int j=0;j<333;j++){
        int s=get1(a,j);need(s==get1(a,10*j%333));
        b[j%111]+=1-2*s;c[j%9]+=1-2*s;
    }
    need(b==r&&c==x);
}
struct Lists{
    vector<Mask> options[3];
    vector<pair<T,Mask>> cells[13];
    int t;
    void enumerate(int h,T cnt,Mask a){
        if(h==13){
            if(cnt==T{})options[t].push_back(a);
            return;
        }
        for(auto& el:cells[h]){
            auto q=cnt;
            for(int j=0;j<3;j++)q[j]-=el.first[j];
            if(max({abs(q[0]),abs(q[1]),abs(q[2])})>12-h)continue;
            Mask b=a;joinMask(b,el.second);
            enumerate(h+1,q,b);
        }
    }
    void fill(const A& r,const X& x){
        for(t=0;t<3;t++){
            T target{};
            for(int k=0;k<3;k++)target[k]=(x[t+3*k]-sig(x[t+3*k]))/3;
            for(int h=0;h<=12;h++){
                cells[h].clear();
                for(int b=0;b<8;b++){
                    T ts{};Mask m{};bool ok=true;
                    for(int k=0;k<3;k++){
                        ts[k]=((b>>(2-k))&1)?1:-1;
                        if(!h&&ts[k]!=sig(x[t+3*k]))ok=false;
                        if(ts[k]<0)for(int j:{1,10,26})set1(m,crt(t+3*k,h?rep[h-1]*j%37:0));
                    }
                    if(ok&&ts[0]+ts[1]+ts[2]==r[crt(t,h?rep[h-1]:0)%111])
                        cells[h].push_back({h?ts:T{},m});
                }
            }
            enumerate(0,target,Mask{});need(!options[t].empty());
        }
    }
    Mask get(T pos) const{
        Mask a{};
        for(int t=0;t<3;t++){need(pos[t]>=0&&pos[t]<int(options[t].size()));joinMask(a,options[t][pos[t]]);}
        return a;
    }
};
// Two bit planes for vectors over F_3 of length at most 32.
static inline U neg(U a){return (a<<32)|(a>>32);}
static inline U add(U a,U b){U t=a^b;return (t&~neg(t))|neg(a&b);}
static inline U sx(int i,int x){return x?U(1)<<(i+32*(x-1)):0;}
static inline int get(U a,int i){return (a>>i&1)+2*(a>>(i+32)&1);}
static inline U term(U a,int x){return x==1?a:x?neg(a):0;}
static inline U sub(U a,U b){return add(a,neg(b));}
static inline int dot(U a,U b){return mod(__builtin_popcountll(a&b)-__builtin_popcountll(a&neg(b)));}
struct FQ{U f=0,q=0;};
static FQ power(const Mask& y,bool complement){
    auto d=doubled(y);FQ w;
    for(int k=0;k<18;k++){
        int h=countat(d,lag[k]),v=countat(d,(lag[k]+111)%333);
        w.f|=sx(k,mod(complement?h-v:v-h));
        w.q|=sx(k,mod(complement?-h:h));
    }
    return w;
}
static FQ blocks(int b[9]){
    FQ y;
    for(int t=0;t<3;t++){
        y.f|=sx(18+t,mod(b[t+3]-b[t+6]));
        y.q|=sx(18+t,mod(b[t+3]+b[t+6]));
    }
    return y;
}
static FQ targets(const X& x){
    int b[9];
    for(int j=0;j<9;j++){
        int r=37-x[j]-2*(sig(x[j])<0);need(r%6==0);
        b[j]=r/6;
    }
    return blocks(b);
}
struct Domain{
    A r{};X x{};
    Mask basic{};
    int n=0;
    Mask choices[32][3]{};
    void init(const A& b,const X& y){
        r=b;x=y;
        for(int t=0;t<3;t++)for(int m=0;m<=12;m++){
            int h=rep[m],s=r[crt(t,h)%111];
            if(m==12){
                for(int k=0;k<3;k++)if(sig(x[t+3*k])<0)set1(basic,crt(t+3*k,0));
            }else if(abs(s)==3){
                if(s<0)for(int j:{1,10,26})for(int k=0;k<3;k++)set1(basic,crt(t+3*k,j*h%37));
            }else{
                need(n<32&&abs(s)==1);
                for(int a=0;a<3;a++)for(int k=0;k<3;k++)if((s==1)==(k==a))
                    for(int j:{1,10,26})set1(choices[n][a],crt(t+3*k,j*h%37));
                n++;
            }
        }
    }
    Mask sign(U u)const{
        auto m=basic;
        for(int i=0;i<n;i++)joinMask(m,choices[i][get(u,i)]);
        return m;
    }
    FQ value(U u)const{
        Mask m=sign(u);auto y=power(m,false);int b[9]{};
        for(int r=0;r<9;r++)for(int i=0;i<12;i++)b[r]+=get1(m,crt(r,rep[i]));
        auto z=blocks(b);
        return {y.f|z.f,y.q|z.q};
    }
};
struct Affine{
    int rank=0,n=0;
    FQ origin;
    U row[21]{},op[21]{},base[32]{};
    int pivots[21]{};
    void init(const Domain& d){
        n=d.n;origin=d.value(0);
        for(int j=0;j<n;j++){
            U a=sub(d.value(U(1)<<j).f,origin.f);
            for(int i=0;i<21;i++)row[i]|=sx(j,get(a,i));
        }
        for(int i=0;i<21;i++)op[i]=U(1)<<i;
        U skip=0;
        for(int j=0;j<n;j++){
            int k=rank;
            while(k<21&&!get(row[k],j))++k;
            if(k==21)continue;
            int h=rank++;
            swap(row[k],row[h]);swap(op[k],op[h]);
            if(get(row[h],j)==2){row[h]=neg(row[h]);op[h]=neg(op[h]);}
            for(int i=0;i<21;i++)if(i!=h){
                int t=get(row[i],j);
                row[i]=sub(row[i],term(row[h],t));
                op[i]=sub(op[i],term(op[h],t));
            }
            pivots[h]=j;base[h]=U(1)<<j;skip|=base[h];
        }
        int k=rank;
        for(int j=0;j<n;j++)if(!(skip>>j&1)){
            U u=U(1)<<j;
            for(int i=0;i<rank;i++)u|=sx(pivots[i],get(neg(row[i]),j));
            base[k++]=u;
        }
        need(k==n);
    }
    bool solve(U b,U& v)const{
        b=sub(b,origin.f);v=0;
        for(int i=0;i<rank;i++)v|=sx(i,dot(op[i],b));
        for(int i=rank;i<21;i++)if(dot(op[i],b))return false;
        return true;
    }
    U restore(U w)const{
        U x=0;
        for(int i=0;i<n;i++)x=add(x,term(base[i],get(w,i)));
        return x;
    }
};

constexpr int W=5,S=243;
struct Poly{
    int n; U constant,lin[32]{},q[32][32]{};
    void init(const Domain& d,const Affine& m){
        n=m.n;constant=m.origin.q;
        for(int i=0;i<n;i++){
            auto a=d.value(m.base[i]),b=d.value(neg(m.base[i]));
            U p=sub(a.q,constant),r=sub(b.q,constant);
            lin[i]=sub(r,p);q[i][i]=neg(add(p,r));
            need(add(a.f,b.f)==neg(m.origin.f));
            if(i>=m.rank)need(a.f==m.origin.f);
        }
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            U v=add(m.base[i],m.base[j]);
            auto h=d.value(v);
            U g=sub(sub(h.q,constant),add(lin[i],lin[j]));
            q[j][i]=q[i][j]=sub(g,add(q[i][i],q[j][j]));
        }
    }
    U eval(U w,int lo,int hi,bool full) const{
        U z=full?constant:0;
        for(int i=lo;i<hi;i++){
            int x=get(w,i);if(!x)continue;
            U t=full?lin[i]:0;
            for(int k=lo;k<i;k++)t=add(t,term(q[i][k],get(w,k)));
            z=add(z,add(q[i][i],term(t,x)));
        }
        return z;
    }
};
using Bitset=array<U,4>;
struct Pref{U digits,offset,l[W];};
static U digits(int x,int j){
    U u=0;
    while(x){u|=sx(j++,x%3);x/=3;}
    return u;
}
static int ipow(int i){int n=1;while(i--)n*=3;return n;}
static inline int index3(U h,const U* l,int j){
    int b=0;
    for(int k=W-1;k>=0;k--)b=b*3+get(l[k],j);
    return b*3+get(h,j);
}
struct Solver {
    Domain d;
    Affine m;
    Poly p;
    int cut;
    vector<Pref> front;
    Bitset table[21][3*S]{};
    U tail[S]{};
    U stats[6]{};
    U testpoint=0;
    bool planted=false,found=false;
    void init(const A& b,const X& y){
        d.init(b,y);m.init(d);p.init(d,m);
        cut=m.n-W;need(cut>=m.rank&&cut-m.rank<=10);
        for(int i=0;i<ipow(cut-m.rank);i++){
            U v=digits(i,m.rank);
            Pref r{v,p.eval(v,m.rank,cut,false),{}};
            for(int k=0;k<W;k++)for(int j=m.rank;j<cut;j++)
                r.l[k]=add(r.l[k],term(p.q[cut+k][j],get(v,j)));
            front.push_back(r);
        }
        for(int i=0;i<S;i++){
            U v=digits(i,0);tail[i]=digits(i,cut);
            U off=p.eval(tail[i],cut,m.n,false);
            for(int b=0;b<S;b++){
                int w=dot(digits(b,0),v);
                for(int j=0;j<21;j++){
                    int r=mod(-w-get(off,j));
                    table[j][3*b+r][i/64]|=U(1)<<(i%64);
                }
            }
        }
    }
    void point(const Mask& a,const X& y,FQ target,U idx){
        U u=m.restore(idx);auto e=d.value(u);
        need(e.f==target.f&&e.q==target.q);
        if(planted){found|=u==testpoint;return;}
        stats[3]++;
        auto b=d.sign(u);
        X z{};for(int i=0;i<333;i++)z[i%9]+=1-2*get1(b,i);
        if(z!=y)return;
        stats[4]++;verify(b,d.r,y);
        auto p=doubled(a),q=doubled(b);
        for(int s=1;s<333;s++)if(countat(p,s)+countat(q,s)!=165)return;
        stats[5]++;
        cout<<"solution\n";
        for(auto t:{a,b}){for(int i=0;i<333;i++)cout<<(get1(t,i)?'-':'+');cout<<endl;}
    }
    void solve(const Mask& a,const X& y,FQ target,bool brute=false){
        stats[0]++;
        U v;if(!m.solve(target.f,v))return;
        stats[1]++;
        U b=sub(p.eval(v,0,m.rank,true),target.q);
        U l[32]{};
        for(int j=m.rank;j<m.n;j++){
            l[j]=p.lin[j];
            for(int i=0;i<m.rank;i++)l[j]=add(l[j],term(p.q[i][j],get(v,i)));
        }
        if(brute){
            for(int i=0;i<ipow(m.n-m.rank);i++){
                U w=v|digits(i,m.rank);
                if(p.eval(w,0,m.n,true)==target.q)point(a,y,target,w);
            }
            return;
        }
        for(auto& z:front){
            U r=add(b,z.offset);
            for(int j=m.rank;j<cut;j++)r=add(r,term(l[j],get(z.digits,j)));
            U g[W];
            for(int j=0;j<W;j++)g[j]=add(l[cut+j],z.l[j]);
            Bitset keep=table[0][index3(r,g,0)];
            for(int j=1;j<21;j++){
                auto& set=table[j][index3(r,g,j)];
                for(int i=0;i<4;i++)keep[i]&=set[i];
                if(!(keep[0]|keep[1]|keep[2]|keep[3]))break;
            }
            for(int j=0;j<4;j++)for(U set=keep[j];set;set&=set-1){
                int i=64*j+__builtin_ctzll(set);
                need(i<S);point(a,y,target,v|z.digits|tail[i]);
            }
        }
    }
    void controls(){
        planted=true;
        U seed=17;
        for(int j=0;j<12;j++){
            testpoint=0;
            for(int k=0;k<m.n;k++){seed=seed*6364136223846793005ULL+1;testpoint|=sx(k,(seed>>44)%3);}
            auto e=d.value(testpoint);found=false;
            solve(Mask{},d.x,e);need(found);
        }
        planted=false;
        fill(stats,stats+6,0);
    }
};
static void run(int task,const A& a,const X& x,const A& b,const vector<X>& ys){
    Lists ls;ls.fill(a,x);
    string token;int idx;
    need(bool(cin>>token>>idx)&&token=="trial"&&idx==task);
    need(bool(cin>>token>>idx)&&token=="blocks"&&idx==0);
    for(auto& l:ls.options){int sz;need(bool(cin>>sz)&&sz==int(l.size()));}
    vector<T> hits;
    for(;;){
        need(bool(cin>>token));if(token=="visit")break;
        T keys{stoi(token),0,0};need(bool(cin>>keys[1]>>keys[2]));
        hits.push_back(keys);
    }
    U total,number;need(bool(cin>>idx>>total>>token>>number)&&idx==0&&token=="retained"&&number==hits.size());
    map<X,vector<X>> classes;
    for(auto& y:ys){X c;for(int j=0;j<9;j++)c[j]=sig(y[j]);classes[c].push_back(y);}
    for(auto& el:classes){
        Solver s{};s.init(b,el.second.front());s.controls();
        int n=0;
        for(T key:hits){
            auto row=ls.get(key);
            if((n&(n-1))==0)verify(row,a,x);
            auto p=power(row,true);
            for(const auto& y:el.second){
                auto rhs=targets(y);
                FQ target{p.f|rhs.f,p.q|rhs.q};
                if(n<2){
                    U* z=s.stats;
                    U counts[]={z[0],z[1],z[2],z[3],z[4],z[5]};
                    s.solve(row,y,target,true);U cv=z[3],cy=z[4];
                    copy(counts,counts+6,z);
                    s.solve(row,y,target);
                    need(z[3]==cv&&z[4]==cy);
                }else s.solve(row,y,target);
            }
            n++;
        }
        cout<<"results "<<task<<" "<<s.m.n<<" "<<s.m.rank<<" "<<el.second.size()<<" "<<total<<" "<<number;
        for(U v:s.stats)cout<<" "<<v;
        cout<<endl;
    }
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    init();
    int i;
    while(cin>>i){
        auto tm=clock();
        A a,b;X x;int n;
        for(int& v:a)need(bool(cin>>v));
        for(int& v:x)need(bool(cin>>v));
        for(int& v:b)need(bool(cin>>v));
        need(bool(cin>>n)&&n>=1);
        vector<X> ys(n);
        for(auto& y:ys)for(int& v:y)need(bool(cin>>v));
        run(i,a,x,b,ys);
        cerr<<i<<" "<<(clock()-tm)/double(CLOCKS_PER_SEC)<<endl;
    }
    need(cin.eof());
    return 0;
}
