// Three quadratic characters on projective lines over the field of 1997 elements.
// Generate the second coefficient of (2+sqrt(2))^k by its recurrence.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
using namespace std;
constexpr int n=333,p=1997,m=p+1;
using I=int64_t;
using K=array<int,3>;
int8_t signum[m][n];
int co[167][333],si[167][333],freq[166];
bool admissible[112][112][112];
I classes[4],weight[4],masks,balanced,allowed,finals,reject[167];

void check(bool ok){if(!ok){cerr<<"invalid nonsplit character test\n";exit(3);}}
void init(){
    int head,cosine[n];check(bool(cin>>head)&&head==25846028);
    for(int &x:cosine)check(bool(cin>>x)&&abs(x)<=1000000);
    int j=0;
    for(int w=0;w<2;w++)for(int k=1;k<=166;k++)if((gcd(k,n)!=1)==w)freq[j++]=k;
    check(j==166);
    for(int k=1;k<=166;k++)for(int i=0;i<n;i++){
        co[k][i]=cosine[k*i%n];si[k][i]=cosine[(k*i+111)%n];
    }
    for(int t=2;t*t<=p;++t)check(p%t);
    bool sq[p]{};
    for(int t=1;t<p;++t)sq[t*t%p]=true;
    check(!sq[2]&&sq[p-1]);
    int u[2*m+1]{};
    u[1]=1;
    for(int t=2;t<=2*m;t++)u[t]=(4*u[t-1]+2*(p-u[t-2]))%p;
    for(int t=0;t<=2*m;t++)check((u[t]==0)==(t%m==0));
    check(u[m+1]==2);
    for(int t=0;t<m;++t)check(u[t+m]==2*u[t]%p);
    for(int t=0;t<m;++t)for(int j=0;j<n;++j){
        int v=u[t+6*j];
        signum[t][j]=!v?2:(!sq[v])^(j&1);
    }
    bool possible[447]{};
    for(int a=-21;a<=21;a+=2)for(int b=-21;b<=21;b+=2){
        int c=1-a-b,l=a*a+b*b+c*c;
        if(l<447)possible[l]=true;
    }
    for(int a=-21;a<=21;a+=2)for(int b=-21;b<=21;b+=2){
        int c=1-a-b,l=a*a+b*b+c*c;
        if(l<447&&possible[446-l])for(int f:{-1,1})
            admissible[(111-f*a)/2][(111-f*b)/2][(111-f*c)/2]=true;
    }
}
int orbit(K x){
    int stabilizer=0;
    for(int a:x)for(int s:{1,-1}){
        int r=(s*a+m)%6,b=m,c=0;
        for(int h:x)if(h!=a){
            int z=r+(s*(h-a)+m)%m;
            b=min(z,b);c=max(z,c);
        }
        if(c>=m)continue;
        K y{r,b,c};
        if(y<x)return 0;
        if(x==y)++stabilizer;
    }
    check(stabilizer&&666%stabilizer==0);
    return 666/stabilizer;
}
int spectrum(int *idx){
    for(int h:freq){
        int u=0,v=0;
        const int *a=co[h],*b=si[h];
        for(int j=0;j<166;j++){u+=a[idx[j]];v+=b[idx[j]];}
        if(4*(I(u)*u+I(u)*v+I(v)*v)>3*12924000LL*12924000)return h;
    }
    return 0;
}
void inspect(K key,int size){
    int count[11][3]{},places[11][333],qty[11]{};
    int z=0;
    for(int j=0;j<n;j++){
        int a=signum[key[0]][j],b=signum[key[1]][j],c=signum[key[2]][j];
        int digit=(a|b|c)>1?8+z++:a+2*b+4*c;
        check(digit<11);
        ++count[digit][j%3];
        places[digit][qty[digit]++]=j;
    }
    check(z==int(key[0]%6==0)+int(key[1]%6==0)+int(key[2]%6==0));
    ++classes[z];weight[z]+=size;
    masks+=1<<(7+z);
    // The first ordinary pattern is positive. Global complementation
    // restores the other choice. Extra positions are separate variables.
    int a=0,b=0,c=0,f=0;
    for(int k=1;k<(1<<(7+z));k++){
        int t=1+__builtin_ctz(unsigned(k));
        f^=1<<t;
        int s=(f>>t&1)?1:-1;
        a+=s*count[t][0];b+=s*count[t][1];c+=s*count[t][2];
        if(a+b+c<166||a+b+c>167)continue;
        ++balanced;
        if(!admissible[a][b][c])continue;
        ++allowed;
        int mask=(a+b+c==166)?f:(f^((1<<(8+z))-1));
        int idx[333],j=0;
        for(int g=mask;g;g&=g-1){
            int r=__builtin_ctz(unsigned(g));
            copy_n(places[r],qty[r],idx+j);j+=qty[r];
        }
        check(j==166);
        int bad=spectrum(idx);
        if(bad){++reject[bad];continue;}
        ++finals;
        string row(n,'+');
        for(int j=0;j<166;j++)row[idx[j]]='-';
        cout<<"candidate "<<key[0]<<" "<<key[1]<<" "<<key[2]<<" "<<mask<<" "<<row<<endl;
    }
}
int main(int argc,char**argv){
    ios::sync_with_stdio(false);
    init();
    if(argc==2&&string(argv[1])=="control"){
        string row;
        while(cin>>row){
            int idx[n],q=0;
            check(row.size()==n);
            for(int j=0;j<n;j++)if(row[j]=='-')idx[q++]=j;
            check(q==166);
            cout<<spectrum(idx)<<endl;
        }
        return 0;
    }
    check(argc==4);
    int a=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]);
    check(0<=a&&a<6&&0<=lo&&lo<hi&&hi<=m);
    for(int b=max(a+1,lo);b<hi;b++)for(int c=b+1;c<m;c++){
        K x{a,b,c};
        int w=orbit(x);
        if(w)inspect(x,w);
    }
    cout<<"range "<<a<<" "<<lo<<" "<<hi;
    for(I t:classes)cout<<" "<<t;
    for(I t:weight)cout<<" "<<t;
    cout<<" "<<masks<<" "<<balanced<<" "<<allowed<<" "<<finals<<"\n";
    for(int h=1;h<=166;h++)cout<<reject[h]<<(h==166?'\n':' ');
}
