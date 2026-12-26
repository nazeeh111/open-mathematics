// Enumerate primitive ninth-root totals in signed, shifted coordinates.
// family=0 enumerates T=1 (mod 3) for both words, family=1 the rest.
// Since the two energies sum to 167, each matched pair lies in one family.
#include <algorithm>
#include <array>
#include <cstdint>
#include <utility>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <vector>
using namespace std;
struct E {
    int x=0,y=0;
    bool operator<(E b)const{return x==b.x?y<b.y:x<b.x;}
    bool operator==(E b)const{return x==b.x&&y==b.y;}
    E operator+(E b)const{return {x+b.x,y+b.y};}
    E operator-(E b)const{return {x-b.x,y-b.y};}
    E operator*(E b)const{return {x*b.x-y*b.y,y*b.x+(x-y)*b.y};}
    E bar()const{return {x-y,-y};}
    int n()const{return x*x-x*y+y*y;}
    E rotate()const{return {-y,x-y};}
};
static void ok(bool b){if(!b)abort();}
using V=array<E,3>;
static int norm(V v){return v[0].n()+v[1].n()+v[2].n();}
static E mixed(V v){
    return v[1]*v[0].bar()+v[2]*v[1].bar()+(v[0]*v[2].bar()).rotate().rotate();
}
static V canon(V v){
    V ans=v;
    for(int i=0;i<9;i++){
        if(v<ans)ans=v;
        V w{};for(int t=0;t<3;t++)w[t]=E{}-v[t];
        if(w<ans)ans=w;
        v={v[2].rotate(),v[0],v[1]};
    }
    return ans;
}
static V aut(V v,int u){
    V w{};
    for(int t=0;t<3;t++){
        E a=u%3==1?v[t]:v[t].bar();
        for(int k=0;k<t*u/3;k++)a=a.rotate();
        w[t*u%3]=a;
    }
    return canon(w);
}
struct Plan{
    int key;
    V v;
    bool operator<(const Plan& s)const{return key==s.key?v<s.v:key<s.key;}
};
static int tag(int t,E h){
    ok(abs(h.x)<224&&abs(h.y)<224);
    return t*512*512+(224+h.x)*512+224+h.y;
}
static bool left(V v){
    for(int j:{2,4,5,7,8})if(aut(v,j)<v)return false;
    return true;
}
static long enumerate(int family){

    vector<E> a;
    for(int i=-16;i<=16;i++)for(int j=-16;j<=16;j++)
        if(E{i,j}.n()<=167)a.push_back({i,j});
    sort(a.begin(),a.end(),[](E u,E v){return u.n()<v.n();});
    vector<Plan> low;long high=0,pairs=0;
    for(int pass=0;pass<2;pass++){
        for(E x:a)if(x.x>0&&x.y>=0&&x.y<x.x){
            int m=x.n();
            for(E y:a){
                int k=m+y.n();
                if(y.n()>m||k>(pass?167:83))break;
                for(E z:a){
                    int t=k+z.n();
                    if(z.n()>m||t>(pass?167:83))break;
                    if(t<(pass?84:1)||(int(t%3!=1)!=family))continue;
                    V v={x,y,z};
                    // If the maximum is tied, take just one canonical representative.
                    if(y.n()==m||z.n()==m){
                        bool good=true;
                        V w=v;
                        for(int r=1;r<9;r++){
                            w={w[2].rotate(),w[0],w[1]};
                            for(int s:{1,-1}){
                                V h=w;
                                if(s<0)for(auto& p:h)p=E{}-p;
                                E b=h[0];
                                if(b.n()==m&&b.x>0&&b.y>=0&&b.y<b.x&&h<v)good=false;
                            }
                        }
                        if(!good)continue;
                    }
                    E h=mixed(v);
                    if(!pass){
                        V b=canon(v);
                        if(left(b))low.push_back({tag(t,h),b});
                    }else{
                        high++;
                        int key=tag(167-t,E{}-h);
                        auto it=lower_bound(low.begin(),low.end(),key,[](const Plan& p,int j){return p.key<j;});
                        if(it==low.end()||it->key!=key)continue;
                        V b=canon(v);
                        for(;it!=low.end()&&it->key==key;it++){
                            V r=it->v;
                            bool good=true;
                            for(int j:{2,4,5,7,8})if(aut(r,j)==r&&aut(b,j)<b)good=false;
                            if(!good)continue;
                            ok(norm(b)+norm(r)==167);
                            pairs++;
                            for(auto u:{r,b})for(E p:u)cout<<p.x<<' '<<p.y<<' ';
                            cout<<'\n';
                        }
                    }
                }
            }
        }
        if(!pass){
            sort(low.begin(),low.end());
            for(size_t i=1;i<low.size();i++)ok(low[i-1]<low[i]);
            cerr<<"low "<<low.size()<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
        }
    }
    cerr<<"high "<<high<<" pairs "<<pairs<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
    return pairs;
}
int main(){
    ios::sync_with_stdio(false);
    ok(enumerate(0)==14347);
    ok(enumerate(1)==28787);
}
