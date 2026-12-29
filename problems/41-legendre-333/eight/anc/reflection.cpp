// Test reflection modulo three on all length-111 lifts of the fourteen margins.
// Work with X=(A-B)/2, Y=(A+B)/2. The order of the two original
// sign words has no effect on the reflection test.
#include <array>
#include <vector>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <set>
#include <algorithm>
#include <ctime>
#include <iostream>
using namespace std;
using R=array<int,37>;
using T=array<int,3>;
using W=array<R,3>;
using I=int64_t;
using U=uint64_t;
int mod(int a){return (a%3+3)%3;}
int dot(const R&v,const R&w){int z=0;for(int j=0;j<37;j++)z+=v[j]*w[j];return z;}
R add(R v,const R&w,int a=1){for(int j=0;j<37;j++)v[j]+=a*w[j];return v;}
R co(const R&m,int d,int sig){
    R v{};
    for(int j=0;j<37;j++)v[j]=m[(j+d)%37]+sig*m[(j+37-d)%37];
    return v;
}
int ac(const R&v,int d){
    int z=0;for(int j=0;j<37;j++)z+=v[j]*v[(j+d)%37];
    return z;
}
R ones(){R x;x.fill(1);return x;}
int sum(const R&v){return dot(v,ones());}
struct Span{
    bool good=true;
    int n=0;
    array<unsigned char,75> row[74]{};
    bool has[74]{};
    // A pivot list, not a row space of augmented vectors. Clear earlier
    // nonzero coordinates as we go. Index 74 carries the right side.
    void push(const R& p,const R& q,int b){
        array<unsigned char,75> v{};
        for(int i=0;i<37;i++){
            v[i]=mod(p[i]);v[37+i]=mod(q[i]);
        }
        v[74]=mod(b);
        for(int j=0;j<74;j++)if(v[j]){
            if(!has[j]){
                if(v[j]==2)for(int k=j;k<=74;k++)if(v[k])v[k]=3-v[k];
                row[j]=v;has[j]=true;++n;return;
            }
            int a=3-v[j];
            for(int k=j;k<=74;k++)v[k]=(v[k]+a*row[j][k])%3;
        }
        if(v[74])good=false;
    }
    R solve()const{
        assert(n==37&&good);
        R z{};
        for(int j=36;j>=0;j--){
            assert(has[j]);
            int u=row[j][74];
            for(int k=j+1;k<37;k++)u-=row[j][k]*z[k];
            z[j]=mod(u);
        }
        return z;
    }
};
struct Totals{
    I shapes=0,rows=0,no_v=0,miss=0,assign=0,weight=0,exact=0,found=0;
    void report(int cls,int mode)const{
        cout<<"case "<<cls<<" "<<mode<<" "<<shapes<<" "<<rows<<" "<<no_v<<" "<<miss
            <<" "<<assign<<" "<<weight<<" "<<exact<<" "<<found<<endl;
    }
};
// A vector over F_3 is encoded by its two disjoint nonzero supports.
struct Bits{
    U lo=0,hi=0;
    int digit(int p)const{return ((lo>>p)&1)+2*((hi>>p)&1);}
    void put(int p,int a){
        if(a==1)lo|=U(1)<<p;
        if(a==2)hi|=U(1)<<p;
    }
    Bits operator+(Bits other)const{
        U a=lo,b=hi,c=other.lo,d=other.hi;
        U e=~(a|b),f=~(c|d);
        return {(a&f)|(c&e)|(b&d),(b&f)|(d&e)|(a&c)};
    }
};
struct Partial{Bits b;int energy;};
struct Card{
    int a;
    vector<T> cols;
    int energy()const{
        auto [x,y,z]=cols.front();return x*x+y*y+z*z;
    }
};
int dot3(T a){return a[0]*a[0]+a[1]*a[1]+a[2]*a[2];}

struct Decoder{
    W X,Y{};
    T sums{};
    int need=0;
    Totals*record;
    vector<Card> alphabet[37];
    const Card* lookup[37][3]{};
    int branch[37],count=0;
    const Card* selected[37]{};
    void validate(){
        record->exact++;
        for(int d=0;d<37;d++)for(int h=0;h<3;h++){
            int s=0;
            for(int t=0;t<3;t++){
                int i=(t+h)%3;
                for(int k=0;k<37;k++){
                    int l=(k+d)%37;
                    s+=X[t][k]*X[i][l]+Y[t][k]*Y[i][l];
                }
            }
            if(s!=(334*(d==0&&h==0)-3))return;
        }
        record->found++;
        cout<<"candidate";
        for(auto& a:{X,Y})for(auto& r:a)for(int v:r)cout<<" "<<v;
        cout<<endl;
    }
    void lift(int i,int a,int b){
        if(i==count){if(!a&&!b)validate();return;}
        if(abs(a)>3*(count-i)||abs(b)>3*(count-i))return;
        int j=branch[i];
        for(auto q:selected[j]->cols){
            for(int k=0;k<3;k++)Y[k][j]=q[k];
            lift(i+1,a-q[0],b-q[1]);
        }
    }
    void decode(Bits word,const int*place){
        record->weight++;
        int a=sums[0],b=sums[1],e=0;
        count=0;
        for(int j=0;j<37;j++){
            const Card*p=lookup[j][word.digit(place[j])];assert(p);
            selected[j]=p;e+=p->energy();
            if(p->cols.size()>1){branch[count++]=j;continue;}
            T q=p->cols[0];
            a-=q[0];b-=q[1];
            for(int k=0;k<3;k++)Y[k][j]=q[k];
        }
        assert(e==need);
        lift(0,a,b);
    }
    void enumerate(const Span& s){
        assert(s.good&&s.n==19);
        int order[37],place[37]{},piv[19]{},free[18]{};
        for(int i=0;i<37;i++)order[i]=i;
        sort(order,order+37,[&](int i,int j){return make_pair(alphabet[i].size(),i)<make_pair(alphabet[j].size(),j);});
        vector<array<unsigned char,75>> rows;
        for(int i=0;i<37;i++)if(s.has[i])rows.push_back(s.row[i]);
        int rank=0,r=0;
        for(int k=36;k>=0;k--){
            int n=order[k],p=rank;
            while(p<s.n&&!rows[p][n])p++;
            if(p==s.n){
                assert(r<18);place[n]=19+r;free[r++]=n;
                continue;
            }
            swap(rows[p],rows[rank]);
            auto& t=rows[rank];
            if(t[n]==2)for(auto &c:t)if(c)c=3-c;
            for(int i=0;i<s.n;i++)if(i!=rank&&rows[i][n]){
                int q=3-rows[i][n];
                for(int l=0;l<=74;l++)rows[i][l]=(rows[i][l]+q*t[l])%3;
            }
            place[n]=rank;piv[rank++]=n;
        }
        assert(rank==19&&r==18);
        for(int j=0;j<37;j++)for(auto&t:alphabet[j]){
            for(auto q:t.cols)assert(dot3(q)==t.energy());
            assert(!lookup[j][t.a]);lookup[j][t.a]=&t;
        }
        Bits constant;
        U forbid=0,cost[3]{};
        int base=0;
        // One of bits k, k+19 or k+38 represents the pivot at index k.
        for(int k=0;k<19;k++){
            auto& row=rows[k];
            for(int l=0;l<19;l++)assert(row[piv[l]]==(l==k));
            constant.put(k,row[74]);
            int j=piv[k];
            int emin=27;
            for(auto& c:alphabet[j])emin=min(emin,c.energy());
            base+=emin;
            for(int t=0;t<3;t++){
                U bit=U(1)<<(k+19*t);
                auto p=lookup[j][t];
                if(!p){forbid|=bit;continue;}
                int val=p->energy()-emin;
                assert(val%4==0&&val>=0&&val<32);
                for(int b=0;b<3;b++)if((val/4>>b)&1)cost[b]|=bit;
            }
        }
        vector<Partial> table[2]={{{constant,base}},{{{},0}}};
        for(int k=0;k<18;k++){
            int j=free[k];
            auto& side=table[table[1].size()<table[0].size()];
            vector<Partial> next;
            next.reserve(side.size()*alphabet[j].size());
            for(const auto& c:alphabet[j]){
                Bits v;
                v.put(place[j],c.a);
                for(int i=0;i<19;i++)v.put(i,mod(-c.a*rows[i][j]));
                for(auto& x:side)next.push_back({x.b+v,x.energy+c.energy()});
            }
            side.swap(next);
        }
        constexpr U mask=(U(1)<<19)-1;
        record->assign+=(I)table[0].size()*table[1].size();
        for(auto& x:table[0])for(auto& y:table[1]){
            Bits w=x.b+y.b;
            U tag=(mask&~(w.lo|w.hi))|((mask&w.lo)<<19)|((mask&w.hi)<<38);
            if(tag&forbid)continue;
            int e=x.energy+y.energy+4*__builtin_popcountll(tag&cost[0])
                +8*__builtin_popcountll(tag&cost[1])+16*__builtin_popcountll(tag&cost[2]);
            if(e==need)decode(w,place);
        }
    }
};
struct Instance{
    R M,N; // margins of Y and X
    W X;
    Totals r;
    void test(T st,const R&v,const R&V){
        ++r.rows;
        Decoder D{};
        D.X=X;D.sums=st;D.record=&r;
        D.need=331;for(auto&z:X)D.need-=dot(z,z);
        for(int j=0;j<37;j++){
            for(int a=-3;a<=3;a++)for(int b=-3;b<=3;b++){
                int c=M[j]-a-b;
                if(abs(c)>3||mod(b-c)!=v[j])continue;
                T q={a,b,c};bool ok=true;
                for(int i=0;i<3;i++){
                    int x=abs(X[i][j]),y=abs(q[i]);
                    if(x+y>3||!((x+y)&1))ok=false;
                }
                if(!ok)continue;
                int x=mod(a);
                auto&L=D.alphabet[j];
                auto it=find_if(L.begin(),L.end(),[x](const Card&z){return z.a==x;});
                if(it==L.end())L.push_back({x,{q}});
                else it->cols.push_back(q);
            }
            if(D.alphabet[j].empty()){++r.no_v;return;}
        }
        Span s{};
        for(int d=0;d<=18;d++){
            R p=co(M,d,1),q=co(N,d,1);
            s.push(p,R{},2*ac(M,d)+2*ac(N,d)-dot(X[0],q)+ac(v,d)+ac(V,d));
        }
        s.push(ones(),R{},st[0]);
        assert(s.n==19);
        if(!s.good){++r.miss;return;}
        D.enumerate(s);
    }
    void process(){
        T ut={sum(X[0]),sum(X[1]),sum(X[2])};
        int n=223-dot3(ut);
        R V=add(X[1],X[2],-1);
        bool got=false;
        for(int a=-15;a<=15;++a)for(int b=-15;b<=15;b++){
            T st={a,b,1-a-b};
            if(dot3(st)!=n)continue;
            bool ok=true;for(int i=0;i<3;i++)if(!((st[i]+ut[i])&1))ok=false;
            if(!ok)continue;
            got=true;
            Span first{};
            for(int e:{1,-1}){
                R g=add(M,N,e);
                for(int d=1;d<=18;d++){
                    R p=co(g,d,-1);
                    first.push(p,R{},-e*dot(V,p));
                }
            }
            first.push(ones(),R{},st[1]-st[2]);
            auto v=first.solve();
            test(st,v,V);
        }
        if(got)++r.shapes;
    }
    void run(int label,const array<int,8>&p){
        N.fill(0);
        for(int i=0;i<8;i++)N[p[i]]+=(i<4?1:-1);
        int tot=0;
        for(int i:N)tot+=abs(i);
        assert(tot==8&&sum(M)==1);
        for(int d=0;d<37;d++)assert(ac(M,d)+ac(N,d)==334*(d==0)-9);
        set<W> all;
        for(int a=0;a<6561;a++){
            X=W{};
            for(int i=0,k=a;i<8;i++,k/=3)X[k%3][p[i]]+=i<4?1:-1;
            sort(X.begin(),X.end());
            if(all.insert(X).second)process();
        }
        r.report(label,1);
    }
};
int main(){
    int label;
    while(cin>>label){
        Instance q{};array<int,8> p;
        for(int&v:p)cin>>v;
        for(int&v:q.M)cin>>v;
        assert(cin);q.run(label,p);
        cerr<<label<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
}
