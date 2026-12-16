// Independent sign check. Input per line: test index, graph, prescribed
// block index, a 111-letter word in ordinary order, and nine signed sums.
// The only correlation primitive counts equal bits after a cyclic shift.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using Row=bitset<333>;
using Set=bitset<81>;
using Vec=vector<int>;
using Mat=vector<Vec>;
using Triple=array<int,3>;
using Nine=array<int,9>;
using Out=array<int,6>;
static int mod(int v){return (v%3+3)%3;}
static void check(bool a){if(!a){cerr<<"cyclic sign audit failed\n";exit(2);}}
static U card(int n){U t=1;while(n-->0)t*=3;return t;}
static Vec digits(U n,int length){
    Vec v(length);
    for(int& s:v){s=n%3;n/=3;}check(n==0);
    return v;
}
static int ac(const Row& r,int k){
    return 333-2*int((r^((r<<k)|(r>>(333-k)))).count());
}
static Nine nine(const Row& b){
    Nine s{};
    for(int i=0;i<333;i++)s[i%9]+=b.test(i)?1:-1;
    return s;
}
static int index0,g,section,unit,N;
static Nine Y;
static Row fixedrow;
static vector<array<Row,3>> pieces;
static vector<array<Nine,3>> contributions;
static Vec block,other;
static int base[6][3];
static void prepare(const string& w){
    unit=10+111*g;
    check(w.size()==111&&0<=g&&g<3&&0<=section&&section<3&&(!g||section==0));
    fixedrow.reset();pieces.clear();contributions.clear();block.clear();other.clear();
    N=0;
    bool anchored=!g;
    // Descending order chooses a different representative on the moving blocks.
    bool used[111]{};
    for(int i=110;i>=0;i--)if(!used[i]){
        int z=2*(w[i]-'0')-3;
        check(abs(z)==1||abs(z)==3);
        if(abs(z)==3){
            used[i]=true;
            for(int k=0;k<3;k++)fixedrow[i+111*k]=z>0;
            continue;
        }
        if(!(i%37)){
            used[i]=true;
            int sum=0;
            for(int k=0;k<3;k++){
                int a=i+111*k;
                int s=(Y[a%9]+42)%6==1?1:-1;
                sum+=s;fixedrow[a]=s>0;
            }
            check(sum==z);
            continue;
        }
        array<Row,3> p{};
        array<Nine,3> u{};
        for(int b=0;b<3;b++){
            int a=i+111*b;
            for(int j=0;j<3;j++){
                check(w[a%111]==w[i]);used[a%111]=true;
                for(int r=0;r<3;r++){
                    int h=(a+111*r)%333,v=r?z:-z;
                    p[b][h]=v>0;
                    u[b][h%9]+=v;
                }
                a=a*unit%333;
            }
            check(a==i+111*b);
        }
        if(i%3&&!anchored){fixedrow|=p[0];anchored=true;continue;}
        pieces.push_back(p);contributions.push_back(u);
        (i%3==section?block:other).push_back(N++);
    }
    check(anchored);
    // d=2^j and the opposite column lag. The first representative
    // uses the r=3 lift, the other two use r=1.
    for(int j=0,k=1;j<6;j++,k=k*2%37){
        for(int i=0;i<333;i++){
            if(i%9==3&&i%37==k)base[j][0]=i;
            if(i%9==1&&i%37==k)base[j][1]=i;
            if(i%9==1&&i%37==37-k)base[j][2]=i;
        }
        for(int a:base[j])check(a!=0);
    }
}
static Row row(const Vec& x){
    Row r=fixedrow;
    for(int i=0;i<N;i++)r|=pieces[i][x[i]];
    return r;
}
static Vec linear(const Vec& x){
    Row r=row(x);Vec v;
    for(auto& b:base){
        int t=b[0];
        v.push_back(mod(ac(r,t)-ac(r,t*73%333)));
        auto q=[&](int j){int s=b[j];return ac(r,(s+111)%333)-ac(r,s);};
        v.push_back(mod(q(1)-q(2)));
    }
    return v;
}
static Mat A;
static Vec piv,freevars;
static int rank0;
static void reduce(){
    Vec x(N);
    Vec c=linear(x);
    A.assign(12,Vec(N+1));
    for(int i=0;i<12;i++)A[i][N]=mod(-c[i]);
    for(int j=0;j<N;j++){
        x[j]=1;auto t=linear(x);x[j]=0;
        for(int i=0;i<12;i++)A[i][j]=mod(t[i]-c[i]);
    }
    rank0=0;piv.clear();freevars.clear();
    for(int j:other){
        int i=rank0;
        while(i<12&&!A[i][j])i++;
        if(i==12){freevars.push_back(j);continue;}
        swap(A[i],A[rank0]);piv.push_back(j);
        int k=A[rank0][j];
        for(int& a:A[rank0])a=mod(a*k);
        for(i=0;i<12;i++)if(i!=rank0){
            int v=A[i][j];
            for(int b=0;b<=N;b++)A[i][b]=mod(A[i][b]-v*A[rank0][b]);
        }
        rank0++;
    }
}
static int dim,pre,suffix;
static Vec expand(const Vec& t){
    Vec x(N);
    for(int i=0;i<dim;i++)x[freevars[i]]=t[i];
    for(int j=0;j<int(block.size());j++)x[block[j]]=t[dim+j];
    for(int j=0;j<rank0;j++){
        int a=A[j][N];
        for(int k=0;k<N;k++)a-=A[j][k]*x[k];
        x[piv[j]]=mod(a);
    }
    return x;
}
static bool consistent(const Vec& t){
    for(int i=rank0;i<12;i++){
        int a=A[i][N];
        for(int j=0;j<int(block.size());j++)a-=A[i][block[j]]*t[j];
        if(a%3)return false;
    }
    return true;
}
// Interpolate all coefficients using the integer correlations of actual signs.
static Out evaluate(const Vec& x){
    Row r=row(expand(x));
    Out o;
    for(int i=0;i<6;i++)o[i]=mod(ac(r,base[i][1])-ac(r,base[i][2]));
    return o;
}
struct Poly{
    int c=0,a[36]{},b[36][36]{};
    int local(const Vec& w,int offset)const{
       int s=0;
       for(int i=0;i<int(w.size());i++){
          int z=a[i+offset];
          for(int j=0;j<=i;j++)z+=b[i+offset][j+offset]*w[j];
          s+=w[i]*z;
       }
       return s%3;
    }
};
static array<Poly,6> q;
static void interpolate(){
    int n=dim+int(block.size());Vec t(n);
    auto zero=evaluate(t);vector<Out> basis(n);
    for(int k=0;k<6;k++)q[k].c=zero[k];
    for(int i=0;i<n;i++){
       t[i]=1;basis[i]=evaluate(t);t[i]=2;auto z=evaluate(t);t[i]=0;
       for(int k=0;k<6;k++){
          q[k].a[i]=mod(z[k]-basis[i][k]);
          q[k].b[i][i]=mod(basis[i][k]-zero[k]-q[k].a[i]);
       }
       for(int j=0;j<i;j++){
          t[i]=t[j]=1;auto w=evaluate(t);t[i]=t[j]=0;
          for(int k=0;k<6;k++)
             q[k].b[i][j]=q[k].b[j][i]=mod(w[k]-basis[i][k]-basis[j][k]+zero[k]);
       }
    }
}
static U blocks,ok,screen,marginal,partial,full;
static void verify(const Vec& t){
    ++screen;
    Row r=row(expand(t));
    if(!g&&nine(r)!=Y)return;
    ++marginal;
    for(auto& h:base){
        int i=h[0];
        if(ac(r,i)!=ac(r,73*i%333))return;
    }
    ++partial;
    check(nine(r)==Y);
    for(int j=0;j<333;j++)check(r[j]==r[j*unit%333]);
    for(int i=0;i<333;i++)if(ac(r,i)!=ac(r,73*i%333))return;
    ++full;
}
struct Prefix{Vec x;int con[6];int cross[6][4];};
static vector<Prefix> prefix;
static Mat tail;
static Set hit[6][243];
static void tables(){
    prefix.clear();tail.clear();
    for(int i=0;i<6;i++)for(auto& e:hit[i])e.reset();
    for(U j=0;j<card(suffix);j++)tail.push_back(digits(j,suffix));
    for(int i=0;i<6;i++)for(size_t b=0;b<tail.size();b++){
        int h=q[i].local(tail[b],pre);
        for(size_t j=0;j<tail.size();j++){
            int c=h;
            for(int k=0;k<suffix;k++)c+=tail[b][k]*tail[j][k];
            hit[i][3*j+mod(-c)].set(b);
        }
    }
    check(pre<=13);
    for(U j=0;j<card(pre);j++){
        Prefix u{};u.x=digits(j,pre);
        for(int i=0;i<6;i++){
            u.con[i]=q[i].local(u.x,0);
            for(int k=0;k<suffix;k++){
                int v=0;
                for(int l=0;l<pre;l++)v+=u.x[l]*q[i].b[pre+k][l];
                u.cross[i][k]=v%3;
            }
        }
        prefix.push_back(u);
    }
}
static void slice(const Vec& w){
    ++blocks;
    if(!consistent(w))return;
    ++ok;
    int con[6],l[6][36];
    for(int i=0;i<6;i++){
        con[i]=q[i].c+q[i].local(w,dim);
        for(int j=0;j<dim;j++){
            int z=0;
            for(int k=0;k<int(w.size());k++)z+=q[i].b[dim+k][j]*w[k];
            l[i][j]=z%3;
        }
    }
    for(const auto& u:prefix){
        Set possible;
        possible.set();
        for(int i=0;i<6;i++){
            int c=con[i]+u.con[i];
            for(int j=0;j<pre;j++)c+=l[i][j]*u.x[j];
            int a=0;
            for(int k=suffix-1;k>=0;k--)
                a=a*3+(l[i][pre+k]+u.cross[i][k])%3;
            possible&=hit[i][3*a+c%3];
            if(possible.none())break;
        }
        if(possible.any())for(size_t b=0;b<tail.size();b++)if(possible.test(b)){
            auto t=u.x;
            t.insert(t.end(),tail[b].begin(),tail[b].end());
            t.insert(t.end(),w.begin(),w.end());
            verify(t);
        }
    }
}
// Join partial three-class sums of the two halves of the selected block.
static void run(){
    dim=int(freevars.size());suffix=min(dim,4);pre=dim-suffix;
    interpolate();tables();
    blocks=ok=screen=marginal=partial=full=0;
    int n=int(block.size()),half=n/2;
    auto sums=[](int start,const Vec& p){
        Triple w{};
        for(int j=0;j<int(p.size());j++){
            auto& v=contributions[block[start+j]][p[j]];
            for(int k=0;k<3;k++)w[k]+=v[section+3*k];
        }
        return w;
    };
    map<Triple,Mat> list;
    for(U i=0;i<card(half);i++){
        auto a=digits(i,half);list[sums(0,a)].push_back(a);
    }
    auto center=nine(fixedrow);
    for(U i=0;i<card(n-half);i++){
        auto b=digits(i,n-half);auto p=sums(half,b);
        for(int k=0;k<3;k++){
           // Each unassigned orbit contributed three provisional minus
           // signs per entry to nine(fixedrow) on this ordinary block.
           p[k]=Y[section+3*k]-center[section+3*k]-3*n-p[k];
        }
        auto found=list.find(p);
        if(found!=list.end())for(auto a:found->second){
            a.insert(a.end(),b.begin(),b.end());slice(a);
        }
    }
    cout<<"tested "<<index0<<" "<<g<<" "<<section<<" "<<N<<" "<<rank0<<" "<<dim<<" "
        <<blocks<<" "<<ok<<" "<<ok*card(dim)<<" "<<screen<<" "<<marginal<<" "<<partial<<" "<<full<<endl;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    string w;
    while(cin>>index0>>g>>section>>w){
        for(int& y:Y)check(bool(cin>>y));
        prepare(w);reduce();run();
    }
}
