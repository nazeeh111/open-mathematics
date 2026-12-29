// Independent construction by binary histories on the nine rows.
// No enumeration of permutations advancing a sign column.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <string>
using namespace std;
using L=array<int,9>; // masks, one per column in time order
using T=array<int,3>;
using I=int64_t;
using Spec=array<T,108>;
int cosine[333],triples[3][37];
set<L> target;
struct Tile{L row{},code{};Spec f{};};
vector<Tile> stay[5],turn[5],chosen[5];
int col(int k){return k==0?0:1<<(k-1);}
int bit(int x,int i){return (x>>i)&1;}
int scale(int x){return 2*x-1;}
bool valid(int m,int j){
    for(int r=0;r<3;r++){
        int s=0;
        for(int i=r;i<9;i+=3)s+=scale(bit(m,i));
        if(s!=triples[r][j])return false;
    }
    return true;
}
int rotate9(int m,int n){return ((m>>n)|(m<<(9-n)))&511;}
Tile tile(int k,const L&z){
    Tile t{};t.code=z;
    for(int i=0;i<333;i++){
        int h=0,j=col(k);
        for(;h<9&&j!=i%37;h++)j=j*16%37;
        if(h==9)continue;
        int r=i%9,q=bit(z[h],r);
        t.row[r]+=scale(q);
        if(q==0)continue;
        int l=0;
        for(int d=332;d>=167;--d)if(d%3&&d%37){
            for(int u=0;u<3;u++)t.f[l][u]+=2*cosine[(d*i+111*u)%333];
            l++;
        }
        assert(l==108);
    }
    return t;
}
void small(int k){
    vector<int> words[3];
    for(int h=0,j=col(k);h<3;h++,j=j*16%37)
        for(int q=0;q<512;q++)if(valid(q,j))words[h].push_back(q);
    if(!k){
        for(int m:words[0])if(!bit(m,0)&&!bit(m,1))stay[0].push_back(tile(0,L{m}));
        return;
    }
    for(int a:words[0])for(int b:words[1])for(int c:words[2]){
        int count[8]{};
        for(int i=0;i<9;i++)count[bit(a,i)+2*bit(b,i)+4*bit(c,i)]++;
        if(count[1]!=count[2]||count[2]!=count[4]||count[3]!=count[5]||count[5]!=count[6])continue;
        stay[k].push_back(tile(k,L{a,b,c,a,b,c,a,b,c}));
    }
}
void large(int k){
    set<L> unique;
    // Use the history of row zero. The two other members of the same
    // residue class modulo three are shifts by three and six in some order.
    int j=col(k),sum=triples[0][j]+triples[1][j]+triples[2][j];
    for(int m=0;m<512;m++){
        if(m==rotate9(m,3)||2*__builtin_popcount(unsigned(m))-9!=sum)continue;
        for(int t:{1,2})for(int a:{3,6}){
            T s={t,t+3,t+6};
            do{
                T r={3-t,6-t,9-t};
                do{
                    L phase{0,s[0],r[0],a,s[1],r[1],9-a,s[2],r[2]};
                    L z{};
                    int h=0,y=j;
                    for(;h<9;h++,y=y*16%37){
                        for(int l=0;l<9;l++)z[h]+=bit(m,(h+phase[l])%9)<<l;
                        if(!valid(z[h],y))break;
                    }
                    if(h<9)continue;
                    assert(unique.insert(z).second);
                    Tile d=tile(k,z);
                    for(int u:d.row)assert(u==sum);
                    turn[k].push_back(d);
                    if(m<rotate9(m,3)&&m<rotate9(m,6))chosen[k].push_back(d);
                }while(next_permutation(r.begin(),r.end()));
            }while(next_permutation(s.begin(),s.end()));
        }
    }
}
void init(){
    int scale;cin>>scale;assert(scale==25846028);
    for(int& c:cosine)cin>>c;
    string s;cin>>s;assert(s.size()==111);
    for(int i=0;i<111;i++)triples[i%3][i%37]=2*(s[i]-'0')-3;
    L x;
    while(cin>>x[0]){
        for(int i=1;i<9;i++)cin>>x[i];
        assert(cin&&target.insert(x).second);
    }
    assert(target.size()==907);
    for(int j=0;j<=4;j++){
        small(j);if(j)large(j);
        assert(3*chosen[j].size()==turn[j].size());
        cerr<<"part "<<j<<" "<<stay[j].size()<<" "<<turn[j].size()<<" "<<chosen[j].size()<<endl;
    }
    assert(stay[0].size()==3&&stay[1].size()==81&&stay[2].size()==81);
    assert(turn[1].empty()&&turn[2].empty());
    assert(stay[3].size()==2511&&turn[3].size()==1944);
    assert(stay[4].size()==2025&&turn[4].size()==3888);
}
Spec sum(Spec z,const Tile& b){
    for(int i=0;i<108;i++)for(int j=0;j<3;j++)z[i][j]+=b.f[i][j];
    return z;
}
L merge(L p,const L& q){for(int i=0;i<9;i++)p[i]+=q[i];return p;}
struct Row{
    vector<const Tile*>left;
    const vector<Tile>*right;
    I tests=0,good=0;
    void go(int k,int id,const Spec& middle){
        tests+=left.size()*right->size();
        for(auto ptr:left){
            Spec s=sum(middle,*ptr);
            for(auto& z:*right){
                int h=0;
                while(h<108){
                    I a=s[h][0]+z.f[h][0],b=s[h][1]+z.f[h][1],c=s[h][2]+z.f[h][2];
                    if(2*(a*a+b*b+c*c)>3LL*25846500*25846500)break;
                    h++;
                }
                if(h==108){
                    ++good;
                    cout<<"hit "<<k<<" "<<id<<" "<<(k==1?4:3);
                    for(int v:ptr->code)cout<<" "<<v;
                    for(int v:z.code)cout<<" "<<v;
                    cout<<endl;
                }
            }
        }
    }
};
int main(int argc,char**argv){
    assert(argc==3);
    int lo=atoi(argv[1]),hi=atoi(argv[2]);
    assert(0<=lo&&lo<hi&&hi<=19683);
    init();
    map<L,vector<int>> cells;
    for(int i=hi-1;i>=lo;--i){
        auto a=stay[0][i%3].row;
        auto b=merge(stay[2][i/3%81].row,stay[1][i/243].row);
        cells[merge(a,b)].push_back(i);
    }
    array<I,6> summary{};
    for(auto& e:cells){
        Row test[3];
        test[0].right=&chosen[4];
        test[1].right=&chosen[3];
        test[2].right=&chosen[4];
        for(int j=0;j<3;j++){
            auto& q=test[j];
            auto& pool=j==0?stay[3]:j==1?stay[4]:turn[3];
            auto wanted=merge(e.first,q.right->front().row);
            for(auto& x:pool)if(target.count(merge(wanted,x.row)))q.left.push_back(&x);
        }
        for(int i:e.second){
            auto s=sum(sum(stay[0][i%3].f,stay[2][i/3%81]),stay[1][i/243]);
            for(int j=0;j<3;j++)test[j].go(j,i,s);
        }
        for(int j=0;j<3;j++){
            summary[2*j]+=test[j].tests;
            summary[2*j+1]+=test[j].good;
        }
    }
    cout<<"range "<<lo<<" "<<hi;
    for(auto v:summary)cout<<" "<<v;
    cout<<endl;cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
