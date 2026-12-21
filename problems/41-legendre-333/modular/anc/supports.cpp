// An independent sign-error enumeration. Fix the support as a set in F_37*
// before assigning any coefficients. Frequencies are ordinary cyclic indices.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
#include <ctime>
using namespace std;
using U=uint64_t;
using D=array<int,3>;
using Ids=array<uint8_t,10>;
static void require(bool b){if(!b){cerr<<"residual verification failed\n";exit(2);}}
static int cs[333],indexof[9][37];
static int energy(D t){return (t[0]*t[0]+t[1]*t[1]+t[2]*t[2])/2;}
struct Term{
    D a;
    int e;
};
struct Assignment{
    Ids list;
    int w;
};
struct Check{
    int v,h,H,act,low,two,maxwt,small;
    vector<int> reps;
    vector<Term> digits;
    using F=array<int,108>;
    map<int,int> where;
    vector<F> cost[37];
    U hits[10]{},also[10]{},sets[10]{},raw[10]{};
    void setup(int b,int c,int s){
        v=b;low=c;two=s;
        h=v==1?1:v==73?2:3;
        H=h==1?1:h==2?36:10;
        act=v==121?1:v==211?2:0;
        maxwt=(27889/(3*low*low)-1)/h;
        small=(27889/(9*two*two)-1)/h;
        // If the slack for the cyclic correlations is below sqrt(2)
        // and w*slack < 36, the last weight is impossible.
        int m=3*low*low,w=h*maxwt,a=27889-m*w;
        if(a*a<2*m*m&&w*a<36*m)--maxwt;
        require(0<small&&small<=maxwt&&maxwt<=9);
        for(int j=1;j<37;j++){
            int r=j;
            for(int i=1,k=j;i<h;i++){k=k*H%37;r=min(r,k);}
            if(r==j)reps.push_back(j);
            where[j]=r;
        }
        for(int A=-5;A<=5;A++)for(int B=-5;B<=5;B++){
            D q={A,B,-A-B};
            int w=energy(q);
            if(w&&w<=maxwt)digits.push_back({q,w});
        }
        sort(digits.begin(),digits.end(),[](Term a,Term b){return a.e<b.e;});
        require(digits.size()<256);
        for(int j:reps)for(auto t:digits){
            F u{};int b=0;
            for(int f=1;f<=166;f++)if(f%3&&f%37){
                for(int i=0,k=j;i<h;i++,k=k*H%37)for(int l=0;l<3;l++){
                    int r=1+3*((l+i*act)%3);
                    u[b]+=2*t.a[l]*cs[f*indexof[r][k]%333];
                }
                b++;
            }
            require(b==108);cost[j].push_back(u);
        }
    }
    vector<Assignment> good;
    Ids p{};
    void labels(int at,int d,int sum,int a,int b){
        if(at==d){
            if(!act&&(a||b))return;
            good.push_back({p,sum});return;
        }
        int rest=d-1-at;
        for(int k=0;k<int(digits.size());k++){
            auto [t,w]=digits[k];
            if(w+sum+rest>maxwt)break;
            // A common decimation on the order-nine axis rotates all triples.
            if(at==0&&(t>D{t[1],t[2],t[0]}||t>D{t[2],t[0],t[1]}))continue;
            int x=a+t[0],y=b+t[1];
            if(!act&&energy({x,y,-x-y})>rest*(maxwt-w-sum))continue;
            p[at]=k;labels(at+1,d,sum+w,x,y);
        }
    }
    vector<int> support;
    template<int d>void covers(){
        // Fix a least support under multiplication. Compute its full orbit size.
        int stab=0;
        for(int j=1;j<37;j++){
            array<int,d> q;
            for(int i=0;i<d;i++)q[i]=where[support[i]*j%37];
            sort(q.begin(),q.end());
            bool same=true;
            for(int i=0;i<d;i++)if(q[i]!=support[i]){
                if(q[i]<support[i])return;
                same=false;break;
            }
            stab+=same;
        }
        require(stab&&36%stab==0);
        sets[d]++;
        for(auto& a:good){
            int w=a.w;
            int lhs=167000000/low+4*h*w,rhs=167000000/two+4*h*w;
            hits[w]++;raw[w]+=3*(36/stab);
            bool p=true,q=w<=small;
            also[w]+=q;
            for(int j=0;j<108&&(p||q);j++){
                int y=0;
                for(int i=0;i<d;i++)y+=cost[support[i]][a.list[i]][j];
                if(y < -lhs)p=false;
                if(abs(y)>rhs)q=false;
            }
            require(!p&&!q);
        }
    }
    template<int d>void next(int i){
        if(support.size()==d){covers<d>();return;}
        int n=reps.size();
        int last=n-d+int(support.size());
        for(int j=i;j<=last;j++){
            support.push_back(reps[j]);next<d>(j+1);support.pop_back();
            if(!i)break;
        }
    }
    template<int d>void go(){
        if(d>maxwt)return;
        good.clear();labels(0,d,0,0,0);
        if(good.size())next<d>(0);
        if constexpr(d<9)go<d+1>();
    }
    void run(){
        go<1>();
        for(int k=1;k<=maxwt;k++)cout<<"audit "<<v<<" "<<k<<" "<<sets[k]<<" "<<hits[k]<<" "<<also[k]<<" "<<raw[k]<<"\n";
        cout.flush();
    }
};
int main(){
    int x,y,z;
    require(bool(cin>>x)&&x==25846028);
    for(auto& a:cs)require(bool(cin>>a)&&abs(a)<=1000000);
    for(int k=0;k<333;k++)indexof[k%9][k%37]=k;
    while(cin>>x>>y>>z){
        auto t=clock();
        Check c{};c.setup(x,y,z);c.run();
        cerr<<"cpu "<<x<<" "<<double(clock()-t)/CLOCKS_PER_SEC<<endl;
    }
    require(cin.eof());
}
