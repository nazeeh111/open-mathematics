// A second calculation with three disjoint supports. No polynomial inversion.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <algorithm>
using namespace std;
using Mask=uint64_t;
using Counts=std::array<signed char,18>;
constexpr unsigned lim=1<<18,all=lim-1;
static Mask support[lim];
static unsigned test[lim],points[lim];
struct Row {Counts c{};Mask plus=0;};
static inline int pairs(Mask X,Mask Y,unsigned d){
    return __builtin_popcountll(X&((Y>>d)|(Y<<(37-d))));
}
static vector<Row> build(unsigned s,bool even){
    vector<Row> out;
    for(unsigned m=s;;m=(m-1)&s){
        if(!even||__builtin_popcount(m)*2==__builtin_popcount(s)){
            Mask x=even?support[m]:((support[m]&((1ULL<<19)-1))|(support[s^m]&~((1ULL<<19)-1)));
            Mask y=support[s]^x;
            Row r;r.plus=x;
            for(unsigned d=1;d<=18;d++){
                r.c[d-1]=pairs(x,x,d)+pairs(y,y,d)-pairs(x,y,d)-pairs(y,x,d);
            }
            out.push_back(r);
        }
        if(!m)break;
    }
    return out;
}
static int sols=0;
static long long tested=0;
static void assign(unsigned x,unsigned y,unsigned z){
    auto a=build(x,false),b=build(y,false),c=build(z,true);
    tested+=a.size()*b.size()*c.size();
    for(auto& i:a)for(auto& j:b)for(auto& k:c){
        int l=0;
        while(l<18&&i.c[l]+j.c[l]+k.c[l]==-1)l++;
        if(l!=18)continue;
        Mask r=i.plus|j.plus|k.plus,s=r^(support[y]|support[z]);
        string u,v;
        for(int t=1;t<37;t++){
            u+=((r>>t)&1)?'+':'-';
            v+=((s>>t)&1)?'+':'-';
        }
        cout<<u<<" "<<v<<"\n";
        sols++;
    }
}
int main(){
    for(unsigned x=0;x<lim;x++){
        for(int j=1;j<=18;j++)if(x&(1<<(j-1)))support[x]|=(1ULL<<j)|(1ULL<<(37-j));
        for(int d=1;d<=18;d++){
            test[x]|=((pairs(support[x],support[x],d)/2)&1)<<(d-1);
            points[x]|=((support[x]>>((19*d)%37))&1)<<(d-1);
        }
    }
    long long n=0,m=0,p=0;
    for(unsigned z=0;z<lim;z++){
        unsigned v=test[z]^points[z];
        for(unsigned y=all^z;;y=(y-1)&(all^z)){
            unsigned x=all^z^y;
            n++;
            if((test[x]^test[y])==v){
                m++;
                if(__builtin_popcount(z)%2==0){
                    p++;
                    assign(x,y,z);
                }
            }
            if(!y)break;
        }
    }
    cerr<<"total "<<n<<" "<<m<<" "<<p<<" "<<tested<<" "<<sols<<"\n";
}
