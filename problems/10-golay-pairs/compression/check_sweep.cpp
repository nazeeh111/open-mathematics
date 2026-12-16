// Independent run-profile search. Expand by adding a pair of reflected end
// runs. Maintain the label increment of every actual positive distance.
// Check partitions by polynomial inversion, with no incidence elimination.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>

namespace {
using Word=std::uint64_t;
constexpr int MAX=125;
struct Polynomial {
    Word a[4]{};
    void toggle(int i){a[i/64]^=Word(1)<<(i%64);}
    bool at(int i)const{return a[i/64]>>(i%64)&1;}
    int degree()const{
        for(int i=3;i>=0;i--)if(a[i])return 64*i+63-__builtin_clzll(a[i]);
        return -1;
    }
    void addMultiple(const Polynomial &y,int shift){
        assert(shift>=0);
        int p=shift/64,b=shift%64;
        for(int j=3;j>=p;j--){
            a[j]^=y.a[j-p]<<b;
            if(b&&j>p)a[j]^=y.a[j-p-1]>>(64-b);
        }
    }
    void twice(){
        for(int j=3;j>=1;--j)a[j]=(a[j]<<1)|(a[j-1]>>63);
        a[0]<<=1;
    }
};
bool parity(const Polynomial &s){
    int l=s.degree();
    assert(l>0&&l<2*MAX&&s.at(0));
    Polynomial a,b=s,u,v;
    for(int i=0;i<=l;i++)if(s.at(i))a.toggle(l-i);
    u.toggle(0);
    // a = u s* and b = v s* (mod s). Both degree sums
    // deg(a)+deg(v), deg(b)+deg(u) are at most l when defined.
    while(true){
        int i=a.degree(),j=b.degree();
        if(i<0)return false;
        if(i==0)break;
        if(i<j){std::swap(a,b);std::swap(i,j);std::swap(u,v);}
        assert(v.degree()<0||v.degree()+i-j<=l);
        a.addMultiple(b,i-j);
        u.addMultiple(v,i-j);
    }
    if(u.at(l))u.addMultiple(s,0);
    for(int j=0;j<l;j++){
        u.twice();
        if(u.at(l))u.addMultiple(s,0);
    }
    for(int i=0;i<4;i++)if(u.a[i]&~s.a[i])return false;
    // Only a successful test needs the full ordinary-lag check.
    for(int d=1;d<=l;d++){
        int e=0;
        for(int j=0;j+d<=l;j++)if(s.at(j)&&s.at(j+d)&&u.at(j)==u.at(j+d))e++;
        assert(!(e%2));
    }
    return true;
}
struct State {
    int j=0,n=0;
    std::array<unsigned char,2*MAX> distances{};  // value = run difference + 1
    unsigned char start[MAX],finish[MAX]; // inclusive
    bool add(int width,const State &old){
        j=old.j+1;n=old.n+2*width;
        assert(n<=2*MAX);
        distances=old.distances;
        start[0]=0;
        finish[0]=width-1;
        for(int h=0;h<j;h++){
            if(h){
                // The old support is now reversed and translated.
                start[h]=width+old.n-1-old.finish[j-1-h];
                finish[h]=width+old.n-1-old.start[j-1-h];
            }
            int low=h?start[h]-width+1:1;
            for(int d=low;d<=finish[h];d++){
                if(distances[d]!=0&&distances[d]!=h+1)return false;
                distances[d]=h+1;
            }
        }
        return true;
    }
};
struct Check {
    int m;
    bool skip;
    Word count=0,cuts=0,ok=0;
    State state[MAX+1];
    int letters[MAX+1];
    Check(int length,bool flag):m(length),skip(flag){}
    bool mixed(int j){
        if(j%2)return false;
        bool first=false,second=false;
        for(int i=1;i<j;i+=2){
            if(letters[i]+letters[i+1]!=3)return false;
            (letters[i]==1?first:second)=true;
        }
        return first&&second;
    }
    void terminal(const State &s){
        Polynomial p;
        for(int j=0;j<s.j;j++)for(int t=s.start[j];t<=s.finish[j];t++)p.toggle(t);
        if(s.j==1||s.j==m)return;
        count++;
        if(parity(p)){
            ok++;
            std::cout<<"hit "<<m<<" ";
            for(int i=0;i<m;i++)std::cout<<p.at(i);
            std::cout<<'\n';
        }
    }
    void descend(int j,int smallest,int largest){
        int rem=m-state[j].n/2;
        if(state[j+1].add(rem,state[j]))terminal(state[j+1]);
        int begin=std::max(1,largest-1);
        int end=std::min(rem-1,smallest+1);
        for(int v=begin;v<=end;v++){
            if(!state[j+1].add(v,state[j]))continue;
            letters[j+1]=v;
            if(skip&&mixed(j+1)){cuts++;continue;}
            descend(j+1,std::min(v,smallest),std::max(v,largest));
        }
    }
    void run(){
        descend(0,m,0);
        std::cout<<"checked "<<m<<' '<<skip<<' '<<cuts<<' '<<count<<' '<<ok<<'\n'<<std::flush;
    }
};
}
int main(int argc,char **argv){
    assert(argc>=3);
    bool skip=std::stoi(argv[1]);
    for(int i=2;i<argc;i++){
        int m=std::stoi(argv[i]);
        assert(1<m&&m<=MAX&&m%2==1&&(!skip||m>5));
        Check(m,skip).run();
    }
}
