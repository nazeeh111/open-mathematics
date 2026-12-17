// Check a projected word fixed by reflection in the first factor.
// Probe one column at a time. Work throughout with C_B(0,d).
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using W=array<int,37>;
using Key=array<int,12>;
using Count=uint64_t;
static void require(bool ok){if(!ok){cerr<<"crossing test failed\n";exit(1);}}
static int mod(int x){return (x%3+3)%3;}
static int normlag(int x){
    int j=x%37;
    return j>18?37-j:j;
}
struct Column{int p,q;};
struct Trial{
    int id,h,n=0,m=0;
    Column letter[37][2]{};
    array<int,37> freepos{};
    int testlag[12]{};
    Key effect[37]{};
    Count visits[5]{};
    W y{};
    int row(Count a,int d)const{
        int s=0;
        for(int j=0;j<37;j++){
            int k=(j+d)%37;
            auto u=letter[j][(a>>j)&1],v=letter[k][(a>>k)&1];
            s+=u.p*v.p+2*u.q*v.q;
        }
        return s;
    }
    Key sample(Count a)const{
        Key u{};
        for(int i=0;i<m;i++){
            int d=testlag[i];
            int s=row(a,d)-row(a,h*d);
            u[i]=mod(s);
        }
        return u;
    }
    void setup(){
        // Choose upper D first and permute the coordinates.
        for(int k=0;k<37;k++){
            int j=13*k%37,t=0;
            for(int q=-3;q<=3;q+=2){
                int p=y[j]-2*q;
                if(abs(p)<=3){require(t<2);letter[j][t++]={p,q};}
            }
            require(t);
            if(t==2)freepos[n++]=j;
        }
        for(int d=18;d>0;d--){
            int k=normlag(d*h),top=d;
            while(k!=d){top=max(top,k);k=normlag(k*h);}
            if(top!=d){require(m<12);testlag[m++]=d;}
            int corr=0;
            for(int j=0;j<37;j++)corr+=y[j]*(y[(j+d)%37]-y[(j+d*h)%37]);
            require(corr==0);
        }
        require(m==(h==10?12:9));
        Key base=sample(0);
        for(int j=0;j<n;j++){
            auto single=sample(Count(1)<<freepos[j]);
            for(int i=0;i<m;i++)effect[j][i]=mod(single[i]-base[i]);
        }
    }
    void leaf(Count a){
        visits[0]++;
        W d{};
        for(int j=0;j<37;j++){
            auto u=letter[j][(a>>j)&1];
            d[j]=(u.p-u.q)/2;
        }
        int s=accumulate(d.begin(),d.end(),0);
        if(s!=2&&s!=-4&&s!=8&&s!=-10)return;
        visits[1]++;
        if(inner_product(d.begin(),d.end(),d.begin(),0)>167)return;
        visits[2]++;
        for(int j=1;j<=18;j++)if(row(a,j)!=row(a,h*j))return;
        bool constant=true;
        for(int j=1;j<37;j++)constant&=d[j]==d[h*j%37];
        visits[constant?3:4]++;
    }
    struct Entry{Count bits;int next;};
    vector<Entry> table;
    vector<int> head;
    void part(int from,int to,int dir,Key s){
        Count a=0;
        for(int i=0;i<(1<<(to-from));i++){
            if(i){
                int j=from+__builtin_ctz(unsigned(i));
                Count mask=Count(1)<<freepos[j];a^=mask;
                int sign=(a&mask)?dir:-dir;
                for(int l=0;l<m;l++)s[l]+=sign*effect[j][l];
            }
            int idx=0;
            for(int l=0;l<m;l++)idx=3*idx+mod(s[l]);
            if(dir>0){
                table.push_back({a,head[idx]});head[idx]=int(table.size())-1;
            }else for(int p=head[idx];p>=0;p=table[p].next)leaf(a|table[p].bits);
        }
    }
    void run(){
        setup();
        head.assign(531441,-1);
        table.reserve(1<<(n/2));
        part(0,n/2,1,sample(0));part(n/2,n,-1,Key{});
        cout<<"check "<<id<<" "<<h<<" "<<n;
        for(auto a:visits)cout<<" "<<a;
        cout<<endl;
    }
};
int main(){
    int id,h;
    while(cin>>id>>h){
        Trial t;t.id=id;t.h=h;
        for(auto& v:t.y)require(bool(cin>>v));
        t.run();
    }
    require(cin.eof());
}
