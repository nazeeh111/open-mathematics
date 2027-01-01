// Independent check at 111 using first differences rather than median representatives.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using T=array<int,3>;
using Block=array<T,3>;
using Layout=array<Block,12>;
using U=uint64_t;
static void need(bool b){if(!b){cerr<<"bad row computation\n";exit(2);}}
static int size1(T x){return max({abs(x[0]),abs(x[1]),abs(x[2])});}
static T diff(T x){return {x[0]-x[1],x[1]-x[2],x[2]-x[0]};}
static int count(Block x){return size1(x[0])+size1(x[1])+size1(x[2]);}
static vector<T> options;
static vector<int> totals;
static vector<Block> sets[12][10];
static Layout layout;
static int root[36];
static int id,cap,minrem[13],key[12],price[12];
static U raw[9],used[9],hits[9],singular[9];
template<int P> struct Field{
    int r[37],w[3],inv[P];
    int forward[3][36][36],reverse[3][36][36];
    int find(int order){
        for(int j=2;j<P;j++){
            int s=1;for(int l=0;l<order;l++)s=s*j%P;
            if(s==1)return j;
        }
        need(false);return 0;
    }
    static int red(int x){int a=x%P;return a<0?a+P:a;}
    void init(){
        int a=find(37),b=find(3);
        r[0]=w[0]=1;
        for(int j=1;j<37;j++)r[j]=r[j-1]*a%P;
        for(int j=1;j<3;j++)w[j]=w[j-1]*b%P;
        inv[1]=1;
        for(int j=2;j<P;j++)inv[j]=P-(P/j)*inv[P%j]%P;
        for(int j=1;j<P;j++)need(inv[j]*j%P==1);
        for(int t=0;t<3;t++)for(int j=0;j<36;j++)for(int f=0;f<36;f++){
            int k=root[(j+f)%36];
            forward[t][j][f]=w[t]*r[k]%P;
            reverse[t][j][f]=w[(3-t)%3]*r[37-k]%P;
        }
    }
    int evaluate()const{
        // e_i and f_i are the transforms at (1,2^i) and its negative
        // of the change under the generator 10.
        int e[36]{},f[36]{},a[36],b[36];
        for(int j=0;j<36;j++)for(int t=0;t<3;t++){
            int m=layout[j%12][t][j/12];
            if(!m)continue;
            for(int k=0;k<36;k++){
                e[k]+=m*forward[t][j][k];f[k]+=m*reverse[t][j][k];
            }
        }
        for(int i=0;i<12;i++){
            // First and second steps of the triangle. The moving
            // point after one step has coordinates (x-e, y-f).
            int j=i+24,k=i+12;
            int s=red(e[i]),t=red(f[i]),u=red(e[j]),v=red(f[j]);
            int p=s*t%P,q=red(u*v+s*v+t*u);
            int d=red(t*u-s*v);
            int h=red(p*u-s*q),l=red(t*q-p*v);
            if(!d)return (h||l)?0:-1;
            a[i]=inv[d]*h%P;b[i]=inv[d]*l%P;
            a[j]=red(a[i]-s);b[j]=red(b[i]-t);
            a[k]=red(a[j]-u);b[k]=red(b[j]-v);
        }
        int total[3];
        for(int j=0;j<37;j++){
            int x=0,y=0;
            for(int k=0;k<36;k++){
                x=(x+a[k]*r[(37-j*root[k]%37)%37])%P;
                y=(y+b[k]*r[j*root[k]%37])%P;
            }
            int num[3],sum=0;
            for(int t=0;t<3;t++){
                // Recover 111 B(t,j) - 37 M(j) - 3 S(t) + 1, in [-864,864].
                int v=2*((w[(3-t)%3]*x+w[t]*y)%P)%P;
                if(v>P/2)v-=P;
                if(abs(v)>864)return 0;
                if(!j){
                    total[t]=99;
                    for(int s=-19;s<=19;s+=2)if((v+3*s-1)%37==0)total[t]=s;
                    if(total[t]==99)return 0;
                }
                if((v+3*total[t]-1)%37)return 0;
                num[t]=(v+3*total[t]-1)/37;
                sum+=total[t];
            }
            if(sum!=1)return 0;
            if(!j){
                int e=0;for(int u:total)e+=u*u;
                if(find_if(totals.begin(),totals.end(),[e](int v){return v+e==446;})==totals.end())return 0;
            }
            // There must exist an odd column total m and three
            // entries b of magnitude 1 or 3 with 3b-m=num[t].
            bool good=false;
            for(int m=-9;m<=9;m+=2){
                bool here=true;
                for(int u:num)if(abs(m+u)!=3&&abs(m+u)!=9)here=false;
                good|=here;
            }
            if(!good)return 0;
        }
        return 1;
    }
};
static Field<1999> first;
static Field<3331> second;
static Field<4663> third;
static Field<7993> fourth;
static Field<10657> fifth;
static bool leader(){
    // Minimize the block weights under a rotation and a common
    // permutation of rows, with no rotation for a fixed nonzero margin.
    for(int j=0;j<12;j++){
        const auto& v=layout[j];
        key[j]=count(v);
        price[j]=size1(v[0])+10*size1(v[1])+100*size1(v[2]);
    }
    if(!id)for(int i=1;i<12;i++){
        for(int j=0;j<12;j++){
            if(key[(i+j)%12]>key[j])return false;
            if(key[(i+j)%12]!=key[j])break;
        }
    }
    T a{0,1,2};
    do{
        for(int j=0;j<12;j++){
            const auto& v=layout[j];
            int z=size1(v[a[0]])+10*size1(v[a[1]])+100*size1(v[a[2]]);
            if(z<price[j])return false;
            if(z>price[j])break;
        }
    }while(next_permutation(a.begin(),a.end()));
    return true;
}
static void visit(int c){
    raw[c]++;
    if(!c||!leader())return;
    used[c]++;
    int q=first.evaluate();
    if(q<0)q=second.evaluate();
    if(q<0)q=third.evaluate();
    if(q<0)q=fourth.evaluate();
    if(q<0)q=fifth.evaluate();
    if(q){
        if(q<0)singular[c]++;else hits[c]++;
        cout<<"candidate "<<id<<" "<<c<<" "<<q;
        for(auto b:layout)for(auto v:b)for(int s:v)cout<<" "<<s;
        cout<<"\n";
    }
}
static void walk(int i,int c){
    if(i==12){visit(c);return;}
    for(int w=minrem[i]-minrem[i+1];w+c+minrem[i+1]<=cap;w++)for(const auto& b:sets[i][w]){
        layout[i]=b;
        walk(i+1,c+w);
    }
}
int main(int argc,char**argv){
    need(argc==2);cap=atoi(argv[1]);need(0<cap&&cap<=8);
    for(int i=-3;i<=3;i++)for(int j=-3;j<=3;j++)if(abs(i+j)<=3)options.push_back({i,j,-i-j});
    for(int a=-19;a<=19;a+=2)for(int b=-19;b<=19;b+=2){
        int c=1-a-b;totals.push_back(a*a+b*b+c*c);
    }
    for(int i=0,j=1;i<36;i++,j=j*2%37)root[i]=j;
    need(root[24]==10&&options.size()==37);
    first.init();second.init();third.init();fourth.init();fifth.init();
    string name;
    while(cin>>name){
        int expected=0;need(name=="case");need(bool(cin>>id>>expected));
        array<int,36> z;
        for(int& v:z)need(bool(cin>>v));
        for(int i=11;i>=0;i--){
            auto d=diff({z[i],z[12+i],z[24+i]});
            minrem[i]=minrem[i+1]+size1(d);
            for(auto& u:sets[i])u.clear();
            for(auto a:options)for(auto b:options){
                T c;
                for(int k=0;k<3;k++)c[k]=d[k]-a[k]-b[k];
                if(size1(c)>3)continue;
                Block m{a,b,c};
                sets[i][count(m)].push_back(m);
            }
        }
        need(minrem[0]==expected);
        if(expected<=cap)walk(0,0);
    }
    need(cin.eof());
    for(int i=0;i<=cap;i++)cout<<"row "<<i<<" "<<raw[i]<<" "<<used[i]<<" "<<hits[i]<<" "<<singular[i]<<endl;
}
