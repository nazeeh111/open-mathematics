// Independent enumeration of symmetric harmonic columns. Use the other
// degree-nine factor at 3, enumerate x-necklaces and recover y by linear
// inversion. Test the first two integer lags by joining adjacent blocks.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using W=array<unsigned char,19>;
constexpr int m=19683;
#define check(t) do{if(!(t)){cerr<<"failure "<<__LINE__<<endl;exit(2);}}while(false)
static int rem3(int t){return (t%3+3)%3;}
static int r37(int d){d=(37+d%37)%37;return min(d,37-d);}
struct Ring {
    int p[10]{},e[19]{},loc[19]{},h[19][19]{},a[19][19]{},root[m][2]{},num[m]{};
    W images[2][m];
    static int times(int x,int y){
        int c[17]{};
        for(int j=0,u=x;j<9;j++,u/=3)for(int k=0,v=y;k<9;k++,v/=3)c[j+k]+=(u%3)*(v%3);
        for(int j=16;j>=9;j--){
            int t=c[j]%3;int f=15773;
            for(int l=0;l<9;l++,f/=3)c[j-9+l]+=t*(f%3);
        }
        int z=0;for(int j=8;j>=0;j--)z=z*3+c[j]%3;
        return z;
    }
    static int sub(int x,int y){
        int t=0;
        for(int i=1;i<m;i*=3,x/=3,y/=3)t+=i*rem3(x%3-y%3);
        return t;
    }
    void init(){
        p[0]=1;
        for(int i=1;i<=9;i++)p[i]=p[i-1]*3;
        e[0]=2;e[1]=3;
        for(int i=2;i<=18;i++)e[i]=sub(times(3,e[i-1]),e[i-2]);
        check(sub(times(3,e[18]),e[17])==e[18]&&e[9]==15773);
        for(int i=0;i<m;i++){
            int v=sub(2,times(i,i));
            check(num[v]<2);root[v][num[v]++]=i;
        }
        for(int i=0;i<=18;i++){
            loc[i]=i?r37(1<<(i-1)):0;
            int k=loc[i];
            h[0][k]=k?2:1;
            for(int j=0;j<2;j++){
                int v=k?e[r37(k*(j+1))]:1;
                for(int b=0;b<9;b++,v/=3)h[1+9*j+b][k]=v%3;
            }
        }
        // Invert the complete 19 by 19 evaluation matrix.
        int z[19][38]{};
        for(int i=0;i<=18;i++)for(int j=0;j<19;j++){
            z[i][j]=h[i][j];z[i][19+j]=int(i==j);
        }
        for(int i=0;i<19;i++){
            int k=i;while(k<19&&!z[k][i])k++;check(k<19);
            for(int j=0;j<38;j++)swap(z[k][j],z[i][j]);
            if(z[i][i]==2)for(int& t:z[i])t=(2*t)%3;
            for(int k1=0;k1<19;k1++)if(k1!=i){
                int c=z[k1][i];
                for(int j=0;j<38;j++)z[k1][j]=rem3(z[k1][j]-c*z[i][j]);
            }
        }
        for(int i=0;i<19;i++)for(int j=0;j<19;j++)a[i][j]=z[i][19+j];
        for(int i=0;i<19;i++)for(int j=0;j<19;j++){
            int s=0;for(int k=0;k<19;k++)s+=a[i][k]*h[k][j];
            check(s%3==int(i==j));
        }
        for(int d=0;d<2;d++)for(int i=0;i<m;i++)for(int j=0;j<19;j++){
            int s=0;
            for(int k=0,u=i;k<9;k++,u/=3)s+=a[j][1+9*d+k]*(u%3);
            images[d][i][j]=s%3;
        }
    }
    int eval(const W& x,int d)const{
        int w=0;
        for(int t=0;t<9;t++){
            int s=0;
            for(int j=0;j<19;j++)s+=x[j]*h[1+t+9*d][j];
            w+=p[t]*(s%3);
        }
        return w;
    }
}ring;
struct Half {int next,q; W label;};
struct Case{
    int id,n,cell[14][14]{},letter[3][3][3]{},num[3][3]{},w[14]{};
    U feasible=0,lifts=0,lag1=0,lag2=0,solutions=0;
    int position[19][3],size[19],cut;
    int stamp=0,seen[14][401]{},head[14][401]{},used=0;
    vector<Half> store;
    W labels{};
    void setup(){
        cin>>id>>n;check(n>=4&&n<=6);
        for(int i=1;i<=n;i++){
            string z;cin>>z;check(z.size()==6);
            int s[2]{};
            for(int h=0;h<6;h++)if(z[h]!='0'){
                w[i]++;s[h/3]+=z[h]<'4'?1:-1;
            }
            for(int c:{1,-1}){
                int a=rem3(c*s[0]),b=rem3(c*s[1]);
                check((a||b)&&num[a][b]<3);
                letter[a][b][num[a][b]++]=c==1?i:i+n;
            }
            w[i+n]=w[i];
        }
        for(int i=1;i<=n;i++)for(int j=1;j<=n;j++){
            int v;cin>>v;
            cell[i][j]=cell[i+n][j+n]=v;
            cell[i+n][j]=cell[i][j+n]=-v;
        }
        num[0][0]=1;
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=1;k<num[i][j];k++)
            check(w[letter[i][j][0]]==w[letter[i][j][k]]);
        store.resize(1000);
    }
    void direct(){
        for(int d=3;d<=18;d++){
            int s=0;
            for(int i=0;i<37;i++)s+=cell[labels[r37(i)]][labels[r37(i+d)]];
            if(s)return;
        }
        solutions++;
        cout<<"solution "<<id;
        for(int v:labels)cout<<" "<<(v>n?n-v:v);
        cout<<endl;
    }
    void left(int k,int x,int y){
        if(k==cut){
            int v=labels[k-1];
            check(x>=-200&&x<=200);
            int h=x+200;
            if(seen[v][h]!=stamp){seen[v][h]=stamp;head[v][h]=-1;}
            if(used==int(store.size()))store.resize(2*store.size());
            store[used]={head[v][h],y,labels};head[v][h]=used++;
            return;
        }
        for(int t=0;t<size[k];t++){
            int v=labels[k]=position[k][t];
            left(k+1,x+(k?cell[v][labels[k-1]]:0),y+(k>=2?cell[v][labels[k-2]]:k==1?w[v]:0));
        }
    }
    void join(int x,int y){
        x+=w[labels[18]];y+=cell[labels[17]][labels[18]];
        for(int t=0;t<size[cut-1];t++){
            int v=position[cut-1][t];
            int h=200-x-cell[v][labels[cut]];
            check(0<=h&&h<=400);
            if(seen[v][h]!=stamp)continue;
            int g=y+cell[v][labels[cut+1]];
            for(int k=head[v][h];k>=0;k=store[k].next){
                auto& l=store[k];lag1++;
                if(g+l.q+cell[l.label[cut-2]][labels[cut]])continue;
                lag2++;
                copy_n(l.label.begin(),cut,labels.begin());
                direct();
            }
        }
    }
    void right(int k,int x,int y){
        if(k==19){join(x,y);return;}
        for(int t=0;t<size[k];t++){
            int v=labels[k]=position[k][t];
            right(k+1,x+(k>cut?cell[v][labels[k-1]]:0),y+(k>=cut+2?cell[v][labels[k-2]]:0));
        }
    }
    void test(const W& x,const W& y,int s,bool flip){
        int mass=0;
        U count=1;
        for(int j=0;j<19;j++){
            int a=(flip?y:x)[j],b=((flip?x:y)[j]*s)%3;
            int l=size[j]=num[a][b];
            if(!l)return;
            for(int i=0;i<l;i++)position[j][i]=letter[a][b][i];
            count*=l;mass+=(j?2:1)*w[position[j][0]];
        }
        if(mass!=167)return;
        feasible++;lifts+=count;
        stamp++;
        U ways=1;
        cut=0;
        while(cut<17&&(cut<2||ways*ways<count))ways*=size[cut++];
        used=0;
        left(0,0,0);
        right(cut,0,0);
        check(used==int(ways));
    }
};
static Case sets[7];
static W word{};
static int low,high;
static U reps=0,labels=0,paired=0,weighted=0,survive=0;
// Verify the cyclic equations modulo 3 on each pair, even the pairs
// later removed by the energy bound.
static void witness(const W& x,const W& y){
    int v[2]{};
    for(int j=0;j<19;j++){v[0]+=x[j]*(1+(j!=0));v[1]+=y[j]*(1+(j!=0));}
    check(v[0]%3==1&&v[1]%3==1);
    for(int d=1;d<=18;d++){
        int s=0;
        for(int j=0;j<37;j++){
            int a=r37(j),b=r37(j+d);
            s+=x[a]*x[b]+y[a]*y[b];
        }
        check(s%3==0);
    }
    int q=0;
    for(int j=0;j<19;j++)q+=(x[j]*x[j]+y[j]*y[j])*(j?2:1);
    check(q%3==2);
}
static void process(int period){
    reps++;labels+=period;
    W x{},y{};
    int total=1;
    for(int k=1;k<=18;k++){x[ring.loc[k]]=word[k];total+=word[k];}
    x[0]=total%3;
    int u=ring.eval(x,0),t=ring.eval(x,1);
    int v=ring.times(u,u),w=ring.times(t,t);
    for(int i=0;i<ring.num[v];i++)for(int l=0;l<ring.num[w];l++){
        paired++;weighted+=period;
        auto& a=ring.images[0][ring.root[v][i]];
        auto& b=ring.images[1][ring.root[w][l]];
        int cost=0;
        for(int j=0;j<19;j++){
            y[j]=(a[j]+b[j]+ring.a[j][0])%3;
            int n=int(x[j]!=0)+int(y[j]!=0);
            cost+=(n==0?5:n==1?1:0)*(j?2:1);
        }
        witness(x,y);
        if(cost>18||(!x[0]&&!y[0]))continue;
        survive++;
        for(auto& g:sets)for(int s:{1,2})for(bool flip:{false,true})g.test(x,y,s,flip);
    }
}
static void rec(int t,int period,int prefix){
    if(t==5&&(prefix<low||prefix>=high))return;
    if(t==19){if(18%period==0)process(period);return;}
    int first=word[t-period];
    for(int i=first;i<3;i++){
        word[t]=i;
        rec(t+1,i==first?period:t,t<5?3*prefix+i:prefix);
    }
}
int main(int argc,char**argv){
    check(argc==3);
    low=atoi(argv[1]);high=atoi(argv[2]);check(0<=low&&low<high&&high<=81);
    int n;cin>>n;check(n==7);
    for(auto& c:sets)c.setup();
    ring.init();
    rec(1,1,0);
    for(auto& g:sets)cout<<"set "<<g.id<<" "<<g.feasible<<" "<<g.lifts<<" "<<g.lag1<<" "<<g.lag2<<" "<<g.solutions<<endl;
    cout<<"done "<<low<<" "<<high<<" "<<reps<<" "<<labels<<" "<<paired<<" "<<weighted<<" "<<survive<<endl;
    cerr<<double(clock())/CLOCKS_PER_SEC<<endl;
}
