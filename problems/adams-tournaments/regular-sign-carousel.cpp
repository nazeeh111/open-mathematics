// Count paths with fixed ends in the switching of a transitive tournament.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
using namespace std;
struct Count{
    array<uint64_t,4> limb{};
    void add(const Count& other,int ways=1){
        __uint128_t carry=0;
        for(int j=0;j<4;++j){
            carry+=(__uint128_t)other.limb[j]*ways+limb[j];
            limb[j]=(uint64_t)carry;carry>>=64;
        }
        if(carry)throw overflow_error("count");
    }
    bool operator<(const Count& b)const{
        for(int j=3;j>=0;--j)if(limb[j]!=b.limb[j])return limb[j]<b.limb[j];
        return false;
    }
    string decimal()const{
        auto a=limb;string out;
        do{
            __uint128_t r=0;
            for(int j=3;j>=0;--j){r=(r<<64)+a[j];a[j]=r/10;r%=10;}
            out.push_back('0'+(int)r);
        }while(a!=array<uint64_t,4>{});
        reverse(out.begin(),out.end());return out;
    }
};
// Type 3*first + last. An endpoint label of 2 marks the prescribed endpoint.
uint64_t unit(int t){return uint64_t(1)<<(6*t);}
Count paths(int n,int source,int target){
    unordered_map<uint64_t,Count> states,next;states[0].limb[0]=1;
    Count complete;
    for(int v=0;v<n;++v){
        int p=v%2;next.clear();
        for(auto& entry:states){
            auto key=entry.first;
            array<int,9> cnt{};int parts=0;
            for(int t=0;t<9;++t){cnt[t]=(key>>(6*t))&63;parts+=cnt[t];}
            if(v!=source && v!=target && parts<=n-v)next[key].add(entry.second);
            for(int left=-1;left<8;++left){
                if(left>=0 && (v==source || left%3!=p || !cnt[left]))continue;
                for(int right=-1;right<8;++right){
                    if(right>=0 && (v==target || right/3!=1-p || cnt[right]<1+(right==left)))continue;
                    int f=left>=0?left/3:(v==source?2:p);
                    int l=right>=0?right%3:(v==target?2:p);
                    int type=3*f+l, pieces=parts+1-(left>=0)-(right>=0);
                    int ways=(left<0?1:cnt[left])*(right<0?1:cnt[right]-(left==right));
                    if(type==8){
                        if(pieces==1)complete.add(entry.second,ways);
                    } else if(pieces<=n-v){
                        uint64_t after=key+unit(type);
                        if(left>=0)after-=unit(left);
                        if(right>=0)after-=unit(right);
                        next[after].add(entry.second,ways);
                    }
                }
            }
        }
        states.swap(next);
    }
    return complete;
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    int n=stoi(argv[1]);if(n<3||n>47||!(n%2))return 2;
    for(int j=2;j<n;j+=2){
        auto forward=paths(n,0,j),back=paths(n,j,0);
        // Compare after removing the direct forward arc, preserving exact integers.
        Count lostPlusOne=back,one;one.limb[0]=1;lostPlusOne.add(one);
        string sign=forward<lostPlusOne?"negative":lostPlusOne<forward?"positive":"tie";
        cout<<n<<" "<<j/2<<" "<<forward.decimal()<<" "<<back.decimal()<<" "<<sign<<endl;
    }
}
