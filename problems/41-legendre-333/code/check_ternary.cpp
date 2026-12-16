// Second enumeration of h and the ternary linear constraints.
// Form equations row by row directly from the 37-coordinate, pack
// each equation into two bitplanes, and pivot from the opposite end.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <unordered_map>
#include <vector>
#include <numeric>
using namespace std;
using U=uint64_t;
using I=unsigned;
using II=int64_t;
static void check(bool b){if(!b){cerr<<"failed check\n";exit(2);}}
static int mod(int n){return (n%3+3)%3;}
static U neg(U v){return v>>32|v<<32;}
static U add(U v,U w){
    U inverse=neg(v)&neg(w);
    return inverse|(v&~(w|neg(w)))|(w&~(v|neg(v)));
}
static U one(int i,int t){return t?U(1)<<(i+(t==1?0:32)):0;}
static inline int dot(U v,U w){
    return (36+int(__builtin_popcountll(v&w))-int(__builtin_popcountll(v&neg(w))))%3;
}
static inline int at(U v,int i){return int(v>>i&1)+2*int(v>>(32+i)&1);}
static int three[19];
static inline int encode(U v){
    int z=0;
    while(v){int k=__builtin_ctzll(v);z+=(1+(k>=32))*three[k%32];v&=v-1;}
    return z;
}
struct Space {
    U equations[19]{};
    int rank=0;
    void impose(U v){
        while(v){
            int i=31-__builtin_clz(I(v|v>>32));
            if(!equations[i]){
                equations[i]=v>>i&1?v:neg(v);++rank;
                return;
            }
            v=add(v,(v>>i&1)?neg(equations[i]):equations[i]);
        }
    }
    int basis(int n,U* b)const{
        // The high coordinates not among the n requested coordinates
        // were the first candidates for pivots.
        int dim=0;
        for(int i=0;i<n;i++)if(!equations[i]){
            U v=U(1)<<i;
            for(int j=i+1;j<n;j++)if(equations[j])
                v|=one(j,dot(neg(equations[j]),v));
            b[dim++]=v;
        }
        return dim;
    }
};
static int power[36],cls[37];
static constexpr int digits[9][3]={{0,0,0},{0,1,-1},{0,-1,1},{1,0,-1},{1,-1,0},
                                    {-1,0,1},{-1,1,0},{1,1,1},{-1,-1,-1}};
using Packed=array<II,19>;
static Packed ac[12][9],sym[12][9];
static U decoded[65536],rowS[12][9][19];
static U unpack(II t){
    const U v=t+0x666666666666ULL;
    return decoded[v&65535]|(decoded[(v>>16)&65535]<<4)|(decoded[(v>>32)&65535]<<8);
}
static void init(){
    three[0]=1;
    for(int i=1;i<=18;i++)three[i]=three[i-1]*3;
    cls[0]=12;
    for(int i=0,j=1;i<36;i++,j=2*j%37)power[i]=j,cls[j]=i%12;
    for(int i=0;i<65536;i++)
        for(int j=0;j<4;j++)decoded[i]|=one(j,((i>>(4*j))&15)%3);
    auto unit=[](int x){return x?(II(1)<<(4*cls[x])):II(0);};
    for(int i=0;i<12;i++)for(int q=1;q<9;q++)for(int d=0;d<=18;d++){
        for(int k=0;k<3;k++){
            int a=power[i+12*k];
            int t=digits[q][k];
            ac[i][q][d]+=t*(unit((a+37-d)%37)-unit((a+d)%37));
            sym[i][q][d]+=t*(unit((a+37-d)%37)+unit((a+d)%37));
        }
        rowS[i][q][d]=unpack(sym[i][q][d]);
    }
}
using Records=unordered_map<U,vector<int>>;
static Records residues,changes;
static void load(Records& d,const char* file){
    ifstream in(file);
    check(bool(in));
    U tag;int n;
    while(in>>tag>>n){
        check(n>0&&d.find(tag)==d.end());
        vector<int> a(n);
        for(auto& v:a)check(bool(in>>v));
        sort(a.begin(),a.end());
        check(adjacent_find(a.begin(),a.end())==a.end());
        d.emplace(tag,std::move(a));
    }
    check(in.eof());
}
static void compare(Records& d,U id,vector<int>& x){
    auto it=d.find(id);
    if(x.empty()){check(it==d.end());return;}
    check(it!=d.end());sort(x.begin(),x.end());
    if(it->second!=x){
        cerr<<"mismatch "<<id<<" "<<it->second.size()<<" "<<x.size()<<"\n";exit(3);
    }
    d.erase(it);
}
static U counts[14];
static int active[7],nd[12],K,sup,allthree;
static int marker[531441],tag0;
static U km[13],kv[19],col[19][14],comb[19];
static vector<int> matches,selected;
static void collect(int d,U v,int index){
    if(d){
        collect(d-1,v,index);collect(d-1,add(v,kv[d-1]),index);collect(d-1,add(v,neg(kv[d-1])),index);
    }else{
        if(!v||int(I(v|v>>32)>>(K-1))!=index)return;
        int a=encode(v);
        if(marker[a]!=tag0){marker[a]=tag0;selected.push_back(a);}
    }
}
static int nu;
static void orientations(U m){
    Space s;
    for(int d=0;d<19;d++){
        U t=comb[d];
        int a=K-1;
        for(int j=0;j<K;j++){
            int i=active[j];
            if(j){
                int b=dot(m,rowS[i][nd[i]][d])-(1+at(m,i))*int(col[d][i]);
                t|=one(j-1,mod(b));
            }
            if(nd[i]>=7)t|=one(a++,dot(m,rowS[i][1][d]));
        }
        s.impose(t);
    }
    int r=s.basis(nu,kv);
    if(r)collect(r,0,(1<<(nu-K+1))-1);
}
static void testm(int a,U m){
    if(a>0){
        testm(a-1,m);testm(a-1,add(m,km[a-1]));testm(a-1,add(m,neg(km[a-1])));
        return;
    }
    int zeros=int(m>>32);
    if((zeros&allthree)!=allthree)return;
    int v=37-3*__builtin_popcount(unsigned(zeros))+18*K+9*__builtin_popcount(unsigned(zeros&sup));
    if(v>=167)return;
    matches.push_back(encode(m));
    orientations(m);
}
static void process(U code,const Packed& w){
    ++counts[0];Space rows;
    for(int d=1;d<=18;d++)rows.impose(unpack(w[d]));
    counts[12-rows.rank+1]++;
    if(rows.rank==12)return;
    ++tag0;matches.clear();selected.clear();
    nu=K-1+__builtin_popcount(unsigned(allthree));
    for(int d=0;d<19;d++){
        II z=0;int ctr=0;
        for(int j=0;j<K;j++){
            int i=active[j];
            z+=sym[i][nd[i]][d];
            for(int k=0;k<3;k++){
                int h=power[i+12*k];
                if(h==d||h+d==37)ctr+=digits[nd[i]][k];
            }
        }
        U v=unpack(z);
        int r=nu;comb[d]=0;
        for(int i=0;i<12;i++){
            col[d][i]=at(v,i);
            if(!nd[i])comb[d]|=one(r++,int(col[d][i]));
        }
        comb[d]|=one(r,mod(ctr));
    }
    int nullity=rows.basis(12,km);check(nullity+rows.rank==12);
    testm(nullity,0);
    compare(residues,code,matches);compare(changes,code,selected);
}

static void dfs(int j,U code,int price,const Packed& row,int phases){
    if(price+21*(K-j)>167)return;
    if(j==K){process(code,row);return;}
    int i=active[j];
    for(int b=1;b<9;b++){
        // Test minimality under all rotations and sign changes that
        // fixed the earlier moving triples, retaining their stabilizer.
        int next=0;bool ok=true;
        for(int m=0;m<6;m++)if(phases&(1<<m)){
            bool tie=true;
            for(int t=0;t<3;t++){
                int v=mod(digits[b][(t+m%3)%3]*(m<3?1:-1));
                int x=mod(digits[b][t]);
                if(x!=v){tie=false;if(v<x)ok=false;break;}
            }
            if(!ok)break;
            if(tie)next|=1<<m;
        }
        if(!ok)continue;
        Packed u;
        for(int d=1;d<=18;d++)u[d]=row[d]+ac[i][b][d];
        nd[i]=b;
        if(b>=7)allthree+=1<<i;
        dfs(j+1,code+(U(b)<<(4*i)),price+(b>=7?27:21),u,next);
        if(b>=7)allthree-=1<<i;
        nd[i]=0;
    }
}
int main(int argc,char**argv){
    check(argc==4);
    init();
    K=atoi(argv[1]);check(K>=1&&K<=7);
    load(residues,argv[2]);load(changes,argv[3]);
    vector<int> flags(12);
    fill(flags.end()-K,flags.end(),1);
    do{
        int m=0;
        for(int i=0;i<12;i++)m|=(flags[i]<<i);
        int smallest=m;
        for(int i=0;i<12;i++){m=(m/2)+(m%2)*2048;smallest=min(smallest,m);}
        if(smallest!=m)continue;
        sup=m;
        int q=0;
        for(int i=0;i<12;i++)if(flags[i])active[q++]=i;
        dfs(0,0,0,Packed{},63);
    }while(next_permutation(flags.begin(),flags.end()));
    check(residues.empty()&&changes.empty());
    cout<<"verified";for(auto u:counts)cout<<" "<<u;cout<<endl;
}
