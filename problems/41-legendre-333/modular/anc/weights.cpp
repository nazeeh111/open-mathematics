// Integer residual arrays passing the necessary Fourier lower bounds.
// Work directly with columns indexed by the cosets of the specified group.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <cstdlib>
#include <functional>
#include <map>
#include <ctime>
#include <vector>
using namespace std;
using I=int64_t;
using U=uint64_t;
using Col=array<int,3>;
using Key=array<int,2>;
using Order=vector<int>;
struct Table{int p[108];};
static void need(bool yes){if(!yes){cerr<<"error lattice check failed\n";exit(2);}}
constexpr int J=1000000;
static int cs[333];
static int norm(int x,int y){return x*x+x*y+y*y;}
static bool first(Col v){
    auto u=v;
    for(int i=0;i<2;i++){rotate(u.begin(),u.begin()+1,u.end());if(u>v)return false;}
    return true;
}
using Group=map<Key,vector<Order>>;
struct Split{Group a,b;};
struct Run{
    int unit,action,h,R,m,B,count;
    bool both;
    U shapes=0,pairs=0,passes=0;
    U levels[16]{},survive[16]{},dots[16]{};
    vector<Col> vals;
    vector<vector<Table>> z;
    map<int,Order> wt;
    map<Order,Split> memo;
    void setup(int v,int limit){
        unit=v;m=abs(limit);both=limit<0;
        action=v==121?1:v==211?2:0;
        h=v==1?1:v==73?2:3;
        R=36/h;count=3*R;
        B=(167*167/((both?9:3)*m*m)-1)/h;
        need(B<=10&&B>0);
        for(int a=-4;a<=4;a++)for(int b=-4;b<=4;b++){
            int q=norm(a,b);
            if(!q||q>B)continue;
            wt[q].push_back(int(vals.size()));
            vals.push_back({a,b,-a-b});
        }
        z.resize(R,vector<Table>(vals.size()));
        int slope=h==3?10:36;
        for(int i=0,j=1;i<R;i++,j=j*2%37){
            for(int k=0;k<int(vals.size());k++){
                int p=0;
                for(int l=0,f=1;l<R;l++,f=f*2%37)for(int q:{1,4,7}){
                    int s=0;
                    for(int u=0,x=j;u<h;u++,x=x*slope%37)for(int b=0;b<3;b++){
                        int r=1+3*((b+action*u)%3);
                        s-=2*vals[k][b]*cs[(37*r*q+9*f*x)%333];
                    }
                    z[i][k].p[p++]=s;
                }
                need(p==count);
            }
        }
    }
    void classes(const Order& power,Group& dst,bool initial){
        Order digits;
        function<void(int,int,int)> list=[&](int k,int a,int b){
            if(k==int(power.size())){
                dst[action?Key{}:Key{a,b}].push_back(digits);return;
            }
            for(int v:wt[power[k]]){
                if(!k&&initial&&!first(vals[v]))continue;
                digits.push_back(v);
                int t=initial?1:-1;
                list(k+1,a+vals[v][0]*t,b+vals[v][1]*t);
                digits.pop_back();
            }
        };
        list(0,0,0);
    }
    void sum(const Order& w,const Order& pos,int left,Table& r)const{
        fill(r.p,r.p+count,0);
        for(int k=0;k<int(w.size());k++){
            auto& t=z[pos[left+k]][w[k]];
            for(int j=0;j<count;j++)r.p[j]+=t.p[j];
        }
    }
    void inspect(const Order& labels,int energy){
        for(int i=1;i<R;i++)if(labels[i]==labels[0]){
            for(int k=1;k<R;k++){
                int q=labels[(i+k)%R];
                if(q>labels[k])return;
                if(q<labels[k])break;
            }
        }
        shapes++;
        Order pos,power;
        for(int k=0;k<R;k++)if(labels[k]){pos.push_back(k);power.push_back(labels[k]);}
        int left=(int(power.size())+1)/2;
        auto [it,fresh]=memo.try_emplace(power);
        if(fresh){
            classes(Order(power.begin(),power.begin()+left),it->second.a,true);
            classes(Order(power.begin()+left,power.end()),it->second.b,false);
        }
        // Each column of norm q contributes at most 2q to its l1 norm.
        int lim=167*J/m+4*h*energy;
        for(auto& [key,x]:it->second.a){
            auto b=it->second.b.find(key);if(b==it->second.b.end())continue;
            auto& y=b->second;
            U mass=U(x.size())*y.size();
            levels[energy]+=mass;pairs+=mass;
            vector<Table> Y(y.size());
            for(int j=0;j<int(y.size());j++)sum(y[j],pos,left,Y[j]);
            for(auto& a:x){
                Table X;sum(a,pos,0,X);
                for(int i=0;i<int(y.size());i++){
                    auto& T=Y[i];int k=0;
                    for(;k<count;k++){
                        int a=X.p[k]+T.p[k];
                        if(a>lim||(both&&a < -lim))break;
                    }
                    dots[energy]+=k;
                    if(k==count){
                        passes++;survive[energy]++;
                        if(passes<=100){
                            cout<<"candidate "<<unit<<" "<<m<<" "<<energy;
                            for(int s=0;s<int(pos.size());s++){
                                auto v=vals[s<left?a[s]:y[i][s-left]];
                                cout<<" "<<pos[s]<<" "<<v[0]<<" "<<v[1];
                            }
                            cout<<"\n";
                        }
                    }
                }
            }
        }
    }
    void run(){
        Order w(R);
        function<void(int,int)> gen=[&](int idx,int value){
            if(idx==R){inspect(w,value);return;}
            if(idx){w[idx]=0;gen(idx+1,value);}
            for(auto& q:wt){
                if(value+q.first>B||(idx&&q.first>w[0]))break;
                w[idx]=q.first;gen(idx+1,value+q.first);
            }
        };
        gen(0,0);
        cout<<"limits "<<unit<<" "<<m<<" "<<B<<" "<<shapes<<" "<<pairs<<" "<<passes<<"\n";
        for(int i=1;i<=B;i++)cout<<"weight "<<i<<" "<<levels[i]<<" "<<dots[i]<<" "<<survive[i]<<"\n";
        cout.flush();
    }
};
int main(){
    int x,m;need(bool(cin>>x)&&x==25846028);
    for(int& y:cs)need(bool(cin>>y)&&abs(y)<=J);
    while(cin>>x>>m){
        auto start=clock();Run q{};q.setup(x,m);q.run();
        cerr<<"cpu "<<x<<" "<<m<<" "<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
    }
    need(cin.eof());
}
