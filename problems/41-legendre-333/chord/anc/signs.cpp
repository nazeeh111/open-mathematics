// Full sign changes which cancel on projection to length 111.
#include "circle.hpp"
struct Term{int i,s;};
struct Choice{int n=0;Term a[3]{};};
static constexpr int B=39;
static int g,budget;
static array<int,B> pattern;
static int blocks[6],m;
static vector<Choice> choices[B][4][3];
static U raw[10],shapes[10],test[10],votes[10],may[10],sing[10];
static Word<333> errorWord;
static Screen<333> sieve[4];
static int crt(int r,int j){return (37*r+297*j)%333;}
static int row(int i){return i<36?i%3:i-36;}
static void tables(){
    for(int q=0,j=1;q<12;q++,j=j*2%37)for(int t=0;t<3;t++){
        int block=3*q+t;
        int pos[3][3];
        for(int d=0;d<3;d++)for(int v=0,x=j;v<3;v++,x=x*10%37){
            pos[d][v]=crt(t+3*(d+v*(g==3?1:g*t)),x);
            need(pos[d][v]==(v==0?crt(t+3*d,j):(g==3?(10*pos[d][v-1]+111)%333:pos[d][v-1]*(10+111*g)%333)));
        }
        for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b)for(int v=0;v<3;v++){
            Choice x{2,{{pos[a][v],1},{pos[b][v],-1}}};
            choices[block][2][0].push_back(x);
            if(!a)choices[block][2][1].push_back(x);
            if(!a&&!v)choices[block][2][2].push_back(x);
        }
        array<int,3> p{0,1,2};
        do{
            for(int s:{1,-1}){
                Choice x{3,{{pos[0][p[0]],s},{pos[1][p[1]],s},{pos[2][p[2]],s}}};
                choices[block][3][0].push_back(x);
                if(!p[0])choices[block][3][1].push_back(x);
                if(!p[0]&&s==1)choices[block][3][2].push_back(x);
            }
        }while(next_permutation(p.begin(),p.end()));
        for(int n:{2,3})for(int r=0;r<3;r++)
            need(int(choices[block][n][r].size())==(r==2?2:(n==2?18:12)/(1+2*r)));
    }
    if(g)for(int i=(g==3?36:37);i<39;i++)for(int l=0;l<3;l++)for(int s:{1,-1}){
        Choice x{1,{{crt(row(i)+3*l,0),s}}};
        choices[i][1][0].push_back(x);
        if(!l)choices[i][1][1].push_back(x);
    }
    if(g==3)sieve[g].init(10,111);else sieve[g].init(10+111*g);
}
static void point(){
    test[budget]++;
    Word<333> q{};
    int result=sieve[g].test(errorWord,q);
    if(!result)return;
    if(result<0)sing[budget]++;
    else votes[budget]++;
    int64_t weight=0;
    for(int x:q)weight+=x*x;
    if(result>0&&4*weight<333*333*133)return;
    may[budget]++;
    cout<<"keep "<<g<<" "<<budget<<" "<<result<<" "<<weight;
    for(int i=0;i<333;i++)if(errorWord[i])cout<<" "<<i<<" "<<errorWord[i];
    cout<<"\n";
}
static void fillWords(int r,int ref,bool fixed){
    if(r==m){point();return;}
    int j=blocks[r],t=row(j);
    int kind=(!r&&j<36)?2:(ref>=0&&t!=ref&&!fixed);
    for(const auto& u:choices[j][pattern[j]][kind]){
        for(int i=0;i<u.n;i++){
            need(errorWord[u.a[i].i]==0);
            errorWord[u.a[i].i]=u.a[i].s;
        }
        fillWords(r+1,ref,fixed||kind==1);
        for(int i=0;i<u.n;i++)errorWord[u.a[i].i]=0;
    }
}
static bool canonical(){
    // C12 on column orbits and S3, C2 or C3 on rows modulo three.
    // For g=3 the row action adds three. Retain translations of rows.
    for(int u=1;u<=(g==3?1:2);u++)for(int a=0;a<((g==1||g==2)?1:3);a++)for(int v=0;v<12;v++){
        for(int i=0;i<B;i++){
            int j=i<36?3*((i/3+v)%12)+(u*(i%3)+a)%3:36+(u*(i-36)+a)%3;
            if(pattern[i]<pattern[j])return false;
            if(pattern[i]!=pattern[j])break;
        }
    }
    return true;
}
static void visit(){
    U n=1;
    for(int i=0;i<m;i++)n*=pattern[blocks[i]]==1?6:pattern[blocks[i]]==2?18:12;
    raw[budget]+=n;
    if(!canonical())return;
    shapes[budget]++;
    fillWords(0,blocks[0]<36?row(blocks[0]):-1,false);
}
static void select(int left,int j){
    if(!left){visit();return;}
    for(int i=j;i<(g?39:36);i++)if(i!=36||g==3)for(int k=(i<36?2:1);k<=left&&k<=(i<36?3:1);k++){
        need(m<6);
        pattern[i]=k;blocks[m++]=i;
        select(left-k,i+1);
        m--;pattern[i]=0;
    }
}
int main(int argc,char**argv){
    need(argc==4);g=atoi(argv[1]);int low=atoi(argv[2]),high=atoi(argv[3]);
    need(0<=g&&g<=3&&1<=low&&low<=high&&high<=8);
    tables();
    for(budget=low;budget<=high;budget++){
        select(budget,0);
        cout<<"full "<<g<<" "<<budget;
        for(auto& cnt:{raw,shapes,test,votes,may,sing})cout<<" "<<cnt[budget];
        cout<<endl;
    }
}
