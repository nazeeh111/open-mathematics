// Build the retained side by placing the exceptional sign in each triple.
#pragma once
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using Bits=bitset<333>;
using X=array<int,9>;
using P=array<int,111>;
using I=array<int,3>;
static void need(bool yes){if(!yes){cerr<<"phase check failed\n";exit(2);}}
[[maybe_unused]] static int mod(int z){return (z%3+3)%3;}
[[maybe_unused]] static int ipow(int h){int n=1;while(h--)n*=3;return n;}
static int centre(int y){int r=y%6;if(r<0)r+=6;need(r==1||r==5);return r==1?1:-1;}
[[maybe_unused]] static int sum(const Bits& a,int s){
    return 333-2*int((a^((a>>s)|(a<<(333-s)))).count());
}
static X short_word(const Bits& a){
    X x{};
    for(int i=0;i<333;i++)x[i%9]+=a[i]?-1:1;
    return x;
}
static void check(const Bits& bits,const P& p,const X& x){
    need(short_word(bits)==x);
    for(int i=0;i<333;i++)need(bits[i]==bits[10*i%333]);
    for(int i=0;i<111;i++)
        need(p[i]==3-2*(int(bits[i])+int(bits[i+111])+int(bits[i+222])));
}
static int lag[18],orb[37];
static void prepare(){
    int k=0;
    for(int s=1;s<111;s++)if(s%37){
        int a=s;
        for(int d:{1,10,100}){
            int z=s*d%111;
            a=min({a,z,111-z});
        }
        if(a==s){need(k<18);lag[k++]=a;}
    }
    need(k==18);
    orb[0]=12;
    for(int i=0,j=1;i<36;i++,j=j*2%37)orb[j]=i%12;
}
struct Initial {
    vector<Bits> group[3];
    struct Node{
        int coeff;array<Bits,3> mask;
    };
    vector<Node> mixed;
    int t;
    void visit(int i,I goal,Bits word){
        if(i==int(mixed.size())){
            if(goal==I{})group[t].push_back(word);
            return;
        }
        auto& v=mixed[i];
        for(int h=0;h<3;h++){
            int k=v.coeff>0?h:2-h;
            auto x=goal;
            x[k]-=v.coeff;
            visit(i+1,x,word|v.mask[k]);
        }
    }
    void init(const P& v,const X& x){
        for(t=0;t<3;t++){
            I goal{};
            Bits start;
            int baseline=0;
            for(int i=t;i<333;i+=3){
                if(i%37==0){start[i]=centre(x[i%9])<0;continue;}
                if(abs(v[i%111])==3)start[i]=v[i%111]<0;
            }
            mixed.clear();
            for(int h=0;h<12;h++){
                Node u{};
                for(int i=t;i<333;i+=3)if(orb[i%37]==h){
                    u.coeff=v[i%111];
                    if(abs(u.coeff)==1)for(int z=0;z<3;z++)
                        u.mask[z][i]=((i%9)/3==z)==(u.coeff>0);
                }
                baseline+=u.coeff<0;
                if(abs(u.coeff)==1)mixed.push_back(u);
            }
            for(int h=0;h<3;h++){
                int y=x[t+3*h];
                int z=37-y-2*(centre(y)<0);
                need(z%6==0);goal[h]=z/6-baseline;
            }
            visit(0,goal,start);
        }
    }
    Bits get(const I& v)const{
        Bits b;
        for(int j=0;j<3;j++){
            need(v[j]>=0&&v[j]<int(group[j].size()));
            b|=group[j][v[j]];
        }
        return b;
    }
};
