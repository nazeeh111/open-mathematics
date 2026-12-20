// Iterate over link sizes and their intersections for a selected chain.
// All loops are inclusive. There are no external data or solver calls.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdint>

namespace {
using namespace std;
constexpr int cap(int s){return s*(s-1)/2;}
constexpr int general[]={0,28,44,68,86,108,128,149,170,191};
constexpr int swaps[]  ={0,28,44,66,86,107,128,148,170,190};

struct Search {
    int n;
    bool pure;
    const int* ceiling;
    int x[10]{}, y[10]{}, z[10][10]{}, total[10]{};
    unsigned long long hits[11]{};

    // The central segment occupies positions a through b+6. Start with
    // t actual lines on each side in the link and insert empty stages
    // for the difference between the allowed and actual support.
    int required(int a,int b,int t,int length,bool right) const {
        int pad=8+a-b-t;
        int q=z[a][b], weighted=0, sum=0;
        for(int r=1;r<=pad+length;r++){
            int j=max(0,r-pad);
            int w=right?z[a+j][b]:z[a][b-j];
            if(r==1)q=max(q,w-1);
            else{
                // Add the denominator minus one before division. If
                // the numerator is negative, zero already dominates it.
                q=max(q,(2*w+weighted-3*r*(r-1))/(2*r+1));
                if(pure)q=max(q,(2*w+sum-r*(r*r+2*r-2))/(r+1));
            }
            weighted+=(r==1?3:2)*q;
            sum+=q;
        }
        return q;
    }

    bool possible(int i) {
        z[i][i]=x[i];
        for(int j=i-1;j>=0;--j){
            z[i][j]=z[i-1][j]+x[i]-y[i-1];
            z[j][i]=(j==i-1?y[j]:max(0,z[j][i-1]-x[i-1]+y[i-1]));
        }
        // A subset of the tests suffices. Here 0 <= s <= 10 and the
        // right extension stops at i, which is at most b+6.
        for(int b=i;b>=max(0,i-6);--b)for(int a=min(b+2,i);a>=0;--a){
            int k=z[a][b],s=8+a-b;
            if(s<=1){if(k)return false; continue;}
            if(k>cap(s))return false;
            if(a&&b&&k+z[a-1][b-1]>2*cap(s-1)+2)return false;
            bool allowed=false;
            for(int t=s;t>=0&&cap(t)>=k;--t){
                int left=required(a,b,t,min(b,14-s),false);
                int right=required(a,b,t,i-a,true);
                if(left+right<=2*cap(t)){allowed=true;break;}
            }
            if(!allowed)return false;
        }
        return true;
    }

    bool room(int i,int v) const {
        if(v+ceiling[n-i-1]<=ceiling[n])return false;
        for(int j=0;j<=i;j++){
            // Only use the values for strictly shorter segments.
            if(j&&total[j]+ceiling[n-j]<=ceiling[n])return false;
            if(i+1-j<n&&v-total[j]>ceiling[i+1-j])return false;
        }
        return true;
    }

    void visit(int i){
        ++hits[i];
        // Getting here with n entries would violate the claimed bound.
        assert(i<n);
        for(int a=0;a<=28;a++){
            if(i&&x[i-1]+a>44)continue;
            int v=total[i]+max(16,a);
            if(!room(i,v))continue;
            x[i]=a;
            total[i+1]=v;
            if(!i){
                if(possible(i))visit(i+1);
                continue;
            }
            int old=x[i-1];
            int lo=max(0,old+a-36),hi=min({old,a,21,43-old,43-a});
            for(int c=lo;c<=hi;++c){
                if(i>1&&y[i-2]+c>32)continue;
                y[i-1]=c;
                if(possible(i))visit(i+1);
            }
        }
    }
    void run(){
        visit(0);
        printf("%s %d bound %d prefixes",pure?"swaps":"general",n,ceiling[n]);
        for(int j=0;j<=n;j++)printf(" %llu",hits[j]);
        puts("");fflush(stdout);
    }
};
}
int main(){
    for(int n=3;n<=9;n++)Search{n,false,general}.run();
    for(int n=3;n<=9;n++)Search{n,true,swaps}.run();
}
