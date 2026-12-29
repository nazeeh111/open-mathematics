// A column on each of four cosets is advanced by its own permutation.
// Enumerate actual permutations, retaining distinct column orbits.
// In the first moving coset orient the exceptional sign of the first
// triple of the first column at depth 0. The second word is unrestricted.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using W=array<int,9>;
using I=int64_t;
int cs[333],A[111],freq[108];
struct F{int x,y;};
using Sum=array<F,108>;
struct Part{W x{},mask{};Sum data{};};
vector<Part> fixedparts[5],moving[5],oriented[5];
set<W> allowed;
int column(int r,int j){return A[(37*r+75*j)%111];}
int sign(int m,int r){return (m>>r&1)?1:-1;}
int letter(int m,int t){return sign(m,t)+sign(m,t+3)+sign(m,t+6);}
int j0(int k){return k?1<<(k-1):0;}
Part make(int k,const W& c){
    Part p{};p.mask=c;
    int j=j0(k);
    for(int h=0;h<(k?9:1);++h,j=j*16%37){
        for(int r=0;r<9;r++){
            int s=sign(c[h],r);
            p.x[r]+=s;
            int g=37*r+297*j;
            for(int l=0;l<108;l++){
                int v=g*freq[l]%333;
                p.data[l].x+=cs[v]*s;
                p.data[l].y+=cs[(v+111)%333]*s;
            }
        }
    }
    return p;
}
void generate(int k){
    bool ok[9][512]{};
    vector<int> init;
    for(int h=0,j=j0(k);h<(k?9:1);h++,j=j*16%37)for(int m=0;m<512;m++){
        bool good=true;
        for(int t=0;t<3;t++)if(letter(m,t)!=column(t,j))good=false;
        if(!good)continue;
        if(!k&&(m&3))continue;
        ok[h][m]=true;if(!h)init.push_back(m);
    }
    if(!k){
        for(int a:init)fixedparts[0].push_back(make(0,W{a}));
        return;
    }
    W f={0,1,2,3,4,5,6,7,8};
    set<W> forms;
    do{
        // The input mask of h+1 is the image of the mask of h.
        // Simultaneously move a single bit from i to f[i].
        int tab[3][8]{};
        for(int i=0;i<9;i++)for(int b=0;b<8;b++)if(b>>(i%3)&1)
            tab[i/3][b]|=1<<f[i];
        for(int m:init){
            W q{};q[0]=m;
            int a=m,h=1;
            for(;h<=9;h++){
                a=tab[0][a&7]|tab[1][a>>3&7]|tab[2][a>>6];
                if(h==9||!ok[h][a])break;
                q[h]=a;
            }
            if(h==9&&a==m)forms.insert(q);
        }
    }while(next_permutation(f.begin(),f.end()));
    for(auto& q:forms){
        Part p=make(k,q);
        if(q[0]==q[3])fixedparts[k].push_back(p);
        else{
            assert(k>=3);
            int count=0;
            for(int h:{0,3,6})count+=sign(q[h],0)!=column(0,j0(k));
            assert(count==1);
            assert(all_of(p.x.begin(),p.x.end(),[k](int x){return x==2*k-5;}));
            moving[k].push_back(p);
            if(sign(q[0],0)!=column(0,j0(k)))oriented[k].push_back(p);
        }
    }
}
void init(){
    int cut;cin>>cut;assert(cut==25846028);
    for(int& i:cs)cin>>i;
    string s;cin>>s;assert(s.size()==111);
    for(int i=0;i<111;i++)A[i]=2*(s[i]-'0')-3;
    W v;
    while(cin>>v[0]){
        for(int j=1;j<9;j++)cin>>v[j];
        assert(cin);allowed.insert(v);
    }
    int j=0;for(int d=1;d<=166;d++)if(d%3&&d%37)freq[j++]=d;
    assert(j==108);
    for(int k=0;k<=4;k++){
        generate(k);
        cerr<<"part "<<k<<" "<<fixedparts[k].size()<<" "<<moving[k].size()<<" "<<oriented[k].size()<<endl;
    }
    assert(allowed.size()==907&&fixedparts[0].size()==3&&fixedparts[1].size()==81&&fixedparts[2].size()==81);
    assert(fixedparts[3].size()==2511&&moving[3].size()==1944&&fixedparts[4].size()==2025&&moving[4].size()==3888);
}
W operator+(W a,const W& b){for(int i=0;i<9;i++)a[i]+=b[i];return a;}
Sum operator+(Sum a,const Sum& b){for(int i=0;i<108;i++){a[i].x+=b[i].x;a[i].y+=b[i].y;}return a;}
struct Hits{
    I seen=0,kept=0;
    void test(int mode,int cell,const Sum& base,const Part& add,int k,const vector<Part>& pool){
        seen+=pool.size();Sum s=base+add.data;
        for(auto&last:pool){
            int f=0;
            for(;f<108;++f){
                I x=s[f].x+last.data[f].x,y=s[f].y+last.data[f].y;
                if(4*(x*x+x*y+y*y)>3LL*25846400*25846400)break;
            }
            if(f==108){
                ++kept;
                cout<<"hit "<<mode<<" "<<cell<<" "<<k;
                for(int v:add.mask)cout<<" "<<v;
                for(int v:last.mask)cout<<" "<<v;
                cout<<endl;
            }
        }
    }
};
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    assert(argc==3);int lo=atoi(argv[1]),hi=atoi(argv[2]);
    init();
    W v3=moving[3][0].x,v4=moving[4][0].x;
    // Cache legal completions by the nine partial row sums.
    struct Group{vector<int> i3,i4;bool both;};
    vector<W> keys;vector<Group> candidates;
    Hits counts[3];int cell=0;
    for(auto&u:fixedparts[1])for(auto&v:fixedparts[2])for(auto&w:fixedparts[0]){
        int id=cell++;if(id<lo||id>=hi)continue;
        auto x=u.x+v.x+w.x;
        int k=int(find(keys.begin(),keys.end(),x)-keys.begin());
        if(k==int(keys.size())){
            Group g;
            for(int j=0;j<int(fixedparts[3].size());j++)if(allowed.count(x+fixedparts[3][j].x+v4))g.i3.push_back(j);
            for(int j=0;j<int(fixedparts[4].size());j++)if(allowed.count(x+v3+fixedparts[4][j].x))g.i4.push_back(j);
            g.both=allowed.count(x+v3+v4);
            keys.push_back(x);candidates.push_back(g);
        }
        Sum base=u.data+v.data+w.data;
        auto& g=candidates[k];
        for(int j:g.i3)counts[0].test(0,id,base,fixedparts[3][j],3,oriented[4]);
        for(int j:g.i4)counts[1].test(1,id,base,fixedparts[4][j],4,oriented[3]);
        if(g.both)for(auto& z:oriented[3])counts[2].test(2,id,base,z,3,moving[4]);
    }
    assert(lo>=0&&lo<hi&&hi<=cell&&cell==19683);
    cout<<"range "<<lo<<" "<<hi;
    for(auto v:counts)cout<<" "<<v.seen<<" "<<v.kept;
    cout<<endl;cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
