// Construct projective characters using multiplication in F_1997[sqrt(2)].
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
using namespace std;
using Count=long long;
using Key=array<int,3>;
constexpr int N=333,Q=1997,L=Q+1;
void ensure(bool cond){if(!cond){cerr<<"bad subgroup input\n";exit(2);}}
int power(int x,int k){
    int v=1;
    for(;k;k/=2,x=x*x%Q)if(k%2)v=v*x%Q;
    return v;
}
using W=array<int,N>;
W table[L],coset[167][3];
bool viable[447];
int order[166];

void prepare(){
    for(int x=2;x*x<=Q;x++)ensure(Q%x!=0);
    ensure(power(2,998)==1996);
    int h;W a;ensure(bool(cin>>h)&&h==25846028);
    for(int &i:a)ensure(bool(cin>>i)&&abs(i)<=1000000);
    for(int k=1;k<=166;k++){
        order[k-1]=k==1?1:168-k;
        for(int i=0;i<3;i++)for(int j=0;j<N;j++)coset[k][i][j]=a[(k*j+i*111)%N];
    }
    using E=array<int,2>;
    auto mul=[](E x,E y)->E{return {(x[0]*y[0]+2*x[1]*y[1])%Q,(x[0]*y[1]+x[1]*y[0])%Q};};
    auto exp=[&](E x,int k){
        E y{1,0};
        for(;k;k/=2,x=mul(x,x))if(k%2)y=mul(y,x);
        return y;
    };
    E g{2,1},w=exp(g,1996*996),one{1,0};
    ensure(exp(w,N)==one&&exp(w,111)!=one&&exp(w,9)!=one);
    ensure(exp(g,L)==E{2,0});
    E c=one;
    for(int i=0;i<L;i++,c=mul(c,g)){
        ensure((c[1]==0)==(i==0));
        E v=c;
        for(int j=0;j<N;++j,v=mul(v,w)){
            int y=power(v[1],998);
            ensure(y==0||y==1||y==Q-1);
            table[i][j]=y==0?2:int(y==1);
        }
        ensure(v==c);
    }
    for(int a=-21;a<=21;a+=2)for(int b=a;b<=21;b+=2){
        int c=1-a-b,e=a*a+b*b+c*c;
        if(c>=b&&e<=446)viable[446-e]=true;
    }
}
// A sign pattern is represented by a list of equal-value groups.
W pos[11];
int amount[11],signed_rows[11][3];
int smallweights[11];
Count groups[4],multiplicity[4],tries,balanced,projected,finals,hist[167];
int compare(const Key& x){
    int same=0;
    for(int j=0;j<3;j++)for(int a:{1,-1}){
        int t=(a*x[j]+L)%6;
        if(t>x[0])continue;
        int shift=t-a*x[j]+L;
        Key y{};
        for(int k=0;k<3;k++)y[k]=(a*x[k]+shift+L)%L;
        sort(y.begin(),y.end());
        if(y<x)return 0;
        if(y==x&&t==x[0])++same;
    }
    ensure(same>0&&666%same==0);
    return 666/same;
}
int fulltest(const W& row){
    for(int k:order){
        Count s=0;
        for(auto& col:coset[k]){
            int u=0;
            for(int j=0;j<N;j++)u+=row[j]*col[j];
            s+=Count(u)*u;
        }
        if(2*s>3*25847000LL*25847000)return k;
    }
    return 0;
}
void fill(int t,int m,int a,int b,int c){
    if(t<0){
        tries++;
        int s=a+b+c;
        if(abs(s)!=1)return;
        balanced++;
        int e=a*a+b*b+c*c;
        if(e>446||!viable[e])return;
        projected++;
        W row;
        for(int q=0;q<m;q++){
            int d=s*smallweights[q];
            for(int j=0;j<amount[q];j++)row[pos[q][j]]=d;
        }
        int bad=fulltest(row);
        if(bad){hist[bad]++;return;}
        finals++;
        cout<<"word ";
        for(int i:row)cout<<(i<0?'-':'+');
        cout<<endl;
        return;
    }
    for(int v:{1,-1}){
        smallweights[t]=v;
        fill(t-1,m,a+v*signed_rows[t][0],b+v*signed_rows[t][1],c+v*signed_rows[t][2]);
    }
}
void run(Key key,int number){
    for(int i=0;i<11;i++){
        amount[i]=0;
        for(int &x:signed_rows[i])x=0;
    }
    int m=8;
    for(int j=0;j<N;j++){
        int a=table[key[0]][j],b=table[key[1]][j],c=table[key[2]][j];
        int d=a==2||b==2||c==2?m++:4*a+2*b+c;
        ensure(d>=0&&d<=10);
        pos[d][amount[d]++]=j;
        signed_rows[d][j%3]++;
    }
    groups[m-8]++;multiplicity[m-8]+=number;
    // Global sign fixes the last class. The first search fixes class 0.
    int k=m-1;smallweights[k]=1;
    fill(k-1,m,signed_rows[k][0],signed_rows[k][1],signed_rows[k][2]);
}
int main(int argc,char**argv){
    ios::sync_with_stdio(false);
    prepare();
    if(argc==2&&string(argv[1])=="control"){
        string text;
        while(cin>>text){
            W y;
            ensure(text.size()==N);
            for(int j=0;j<N;j++)y[j]=text[j]=='+'?1:-1;
            cout<<fulltest(y)<<endl;
        }
        return 0;
    }
    ensure(argc==4);
    int i=atoi(argv[1]),start=atoi(argv[2]),stop=atoi(argv[3]);
    for(int t=L-1;t>i;t--)for(int j=max(start,i+1);j<min(t,stop);j++){
        Key k{i,j,t};
        int num=compare(k);
        if(num)run(k,num);
    }
    cout<<"range "<<i<<" "<<start<<" "<<stop;
    for(auto n:groups)cout<<" "<<n;
    for(auto n:multiplicity)cout<<" "<<n;
    cout<<" "<<tries<<" "<<balanced<<" "<<projected<<" "<<finals<<endl;
    for(int h=1;h<=166;h++)cout<<hist[h]<<(h==166?'\n':' ');
}
