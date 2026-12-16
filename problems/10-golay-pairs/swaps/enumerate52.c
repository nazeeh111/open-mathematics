/* Independent control on the exceptional mask. Direct binary rows.
   A set bit is a negative sign. A valid coloring is determined by the
   signs c of X on disagreement sites when every agreement site is +.
   Flipping any reflected pair preserves all lag sums modulo eight:
   its internal opposite-membership edge contributes zero. For each
   other reflected pair, the two surviving same-membership edges occur
   together at one lag and their total changes by 0 or +/-8.
   No sign equations, polynomial identities or table offsets are used. */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long bits;
#define B(i) (1ULL<<(i))
#define J(i) (B(i)-1)
static const bits S=(J(26)^B(19))|B(32);
static const bits D=J(52)^((J(26)^B(19))|B(32));
static int lag(bits x,bits y,int s){
    int k=52-s;
    int dist=__builtin_popcountll((x^(x>>s))&J(k))+
             __builtin_popcountll((y^(y>>s))&J(k));
    return 2*(k-dist);
}
static int valid(bits x,int modulus){
    bits y=x^D;
    for (int s=1;s<52;++s) if(lag(x,y,s)%modulus) return 0;
    return 1;
}
static bits left[8192],right[8192];
int main(void){
    int colors=0,n16=0,n32=0;
    bits tested=0,signs=0;
    if (__builtin_popcountll(S)!=26 || (S&D) || (S|D)!=J(52)) abort();
    for (int i=0;i<26;++i)
        if (!!(S&B(i))==!!(S&B(51-i))) abort();
    for(int subset=0;subset<8192;++subset){
        for(int i=0;i<13;++i) if(subset&(1<<i)){
            left[subset] |= B(i)|B(51-i);
            right[subset] |= B(i+13)|B(38-i);
        }
    }
    bits c=D;
    for(;;){
        ++tested;
        if(valid(c,8)){
            printf("representative %013llx\n",c);
            ++colors;
            for(int i=0;i<8192;++i) for(int j=0;j<8192;++j){
                bits x=c^left[i]^right[j],y=x^D;
                ++signs;
                if(valid(x,16)){
                    printf("pair %013llx %013llx lag8 %d lag12 %d\n",
                           x,y,lag(x,y,8),lag(x,y,12));
                    if (lag(x,y,8)!=-16 || lag(x,y,12)!=16) abort();
                    ++n16;
                    n32+=valid(x,32);
                }
            }
        }
        if(c==0) break;
        c=(c-1)&D;
    }
    printf("tested %llu representatives, accepted %d, tested %llu signings, mod16 %d, mod32 %d\n",tested,colors,signs,n16,n32);
    return tested!=B(26) || signs!=B(27) || colors!=2 || n16!=32 || n32!=0;
}
