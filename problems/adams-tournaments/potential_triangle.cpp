// All C3-invariant tournaments on 3, 6, 9 or 12 vertices with free action.
#include <algorithm>
#include <array>
#include <iostream>
#include <limits>
using Graph=std::array<unsigned,12>;
using Model=std::array<std::array<int,4>,4>;

int rotate(int mask,int k) {
    k=(k+3)%3;
    return ((mask<<k)|(mask>>(3-k)))&7;
}
int opposite(int mask) {
    // Reverse the orientation and negate the offset.
    return 7^( (mask&1) | ((mask&2)<<1) | ((mask&4)>>1) );
}
int crossing(const Model& m,int i,int j) { return i<j ? m[i][j] : opposite(m[j][i]); }

int packed(const Model& m, int t) {
    int value=0;
    for(int i=1;i<t;++i) for(int j=i+1;j<t;++j) value=value*8+m[i][j];
    return value;
}
bool canonical(const Model& m,int t,const std::array<int,4>& type) {
    int code=packed(m,t);
    std::array<int,4> perm{0,1,2,3};
    do {
        bool compatible=true;
        for(int i=1;i<t;++i) compatible &= type[i]==type[perm[i]];
        if(!compatible) continue;
        for(int shiftCode=0;shiftCode<(t==4?27:t==3?9:t==2?3:1);++shiftCode) {
            std::array<int,4> shift{};
            int k=shiftCode;bool valid=true;
            for(int i=1;i<t;++i) {
                shift[i]=k%3;k/=3;
                valid &= rotate(m[0][i],shift[i])==m[0][i];
            }
            if(!valid) continue;
            int word=0;
            for(int i=1;i<t;++i) for(int j=i+1;j<t;++j)
                word=8*word+rotate(crossing(m,perm[i],perm[j]),shift[i]-shift[j]);
            if(word<code)return false;
        }
    } while(std::next_permutation(perm.begin()+1,perm.begin()+t));
    return true;
}
int reversal(const Model& m,int t) {
    Graph out{};
    int n=3*t;
    for(int i=0;i<t;++i) for(int h=0;h<3;++h) {
        out[3*i+h]|=1u<<(3*i+(h+m[i][i])%3);
        for(int j=i+1;j<t;++j) for(int d=0;d<3;++d) {
            int x=3*i+h,y=3*j+(h+d)%3;
            if((m[i][j]>>d)&1) out[x]|=1u<<y; else out[y]|=1u<<x;
        }
    }
    // Grow paths from vertex 0, keyed by non-root interior and last vertex.
    // Vertices 1,2 are interchangeable with {0,1} under translation.
    static std::array<std::array<int,11>,2048> dp;
    int limit=1<<(n-1);
    int total[2]={0,0};
    std::array<unsigned,11> in{};
    for(int j=0;j<n-1;++j) for(int u=1;u<n;++u)
        if(out[u]&(1u<<(j+1)))in[j]|=1u<<(u-1);
    for(int S=1;S<limit;++S) for(unsigned ends=S;ends;ends&=ends-1) {
        int j=__builtin_ctz(ends),prev=S^(1<<j);
        int value=!prev && (out[0]&(1u<<(j+1)));
        for(unsigned opts=prev&in[j];opts;opts&=opts-1) value+=dp[prev][__builtin_ctz(opts)];
        dp[S][j]=value;
        if(j<2) total[j]+=value;
    }
    return total[0]-1-total[1];
}
int main() {
    std::cout<<"order models max_delta nondecreasing\n";
    for(int t=1;t<=4;++t) {
        Model m{};m[0][0]=1;
        std::array<int,4> type{};
        int count=0,weak=0,best=std::numeric_limits<int>::min();
        auto generate=[&](auto&& self,int i,int lower)->void {
            if(i<t) {
                const int sorted[4]={0,1,3,7};
                for(int k=lower;k<8;++k) {
                    type[i]=k;m[0][i]=sorted[k%4];m[i][i]=1+k/4;
                    self(self,i+1,k);
                }
                return;
            }
            int pairs=(t-1)*(t-2)/2;
            for(int code=0;code<(1<<(3*pairs));++code) {
                int v=code;
                for(int a=1;a<t;++a) for(int b=a+1;b<t;++b) {m[a][b]=v&7;v>>=3;}
                if(!canonical(m,t,type))continue;
                ++count;
                int delta=reversal(m,t);
                best=std::max(best,delta);
                if(delta>=0){++weak;std::cout<<"witness "<<t<<' '<<code<<" types";
                    for(int z=1;z<t;++z)std::cout<<' '<<type[z];std::cout<<" delta "<<delta<<std::endl;}
            }
        };
        generate(generate,1,0);
        std::cout<<3*t<<' '<<count<<' '<<best<<' '<<weak<<std::endl;
    }
}
