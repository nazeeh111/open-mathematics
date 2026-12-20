// A second enumeration for windows of length seven at order sixteen.
// Choose all seven-window sizes before their adjacent intersections.
// The lower table is recovered as cumulative starts minus cumulative ends.
#ifdef NDEBUG
#error This calculation needs assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>
using namespace std;

namespace {
int C(int i){return i*(i-1)/2;}
using List=array<int,10>;
struct Replay{
    List H;
    bool swapOnly;
    int n;
    List sizes{}, starts{}, ends{};
    unsigned long long rows=0, trials=0;

    // Use X events in the central link plus all later core pairs,
    // finding each next lower bound directly by its inequalities.
    int price(int anchor,int support,int capacity,int len,int first,int second,int dir) const {
        int p=anchor, initial=0, partial=0;
        const int gap=capacity-support;
        for(int h=1;h<=gap+len;h++){
            int delta=max(h-gap,0);
            int a=first+(dir==1?delta:0);
            int b=second-(dir==0?delta:0);
            int m=max(0,starts[a]-ends[b]);
            if(h==1){
                p=max(p,m-1);
                initial=p;
            }else{
                int demand=2*m+2*partial+initial;
                int demand2=2*m+partial;
                while((2*h+1)*p+h*(3*h-1)<demand ||
                      (swapOnly && (h+1)*p+h*(h*h+2*h-1)<demand2))++p;
            }
            partial+=p;
        }
        return p;
    }

    bool acceptable(int i) const {
        // Test the entire triangle, including larger links omitted
        // from the first enumeration. Lengths outside 1..15 are skipped.
        for(int length=15;length>=1;--length){
            int s=15-length;
            int prev=-1;
            for(int a=0;a<=i;a++){
                int b=length+a-7;
                if(b<0||b>i)continue;
                int k=max(0,starts[a]-ends[b]);
                if(k>C(s))return false;
                if(length>1&&s>=2&&prev>=0&&prev+k>2*C(s-1)+2)return false;
                prev=k;
                int gain=min(b,length-1),loss=min(i-a,length-1);
                bool fits=false;
                for(int t=0;t<=s;t++)if(k<=C(t)){
                    int u=price(k,t,s,gain,a,b,0);
                    if(u>C(t)*2)continue;
                    int v=price(k,t,s,loss,a,b,1);
                    if(u+v<=C(t)*2){fits=true;break;}
                }
                if(!fits)return false;
            }
        }
        return true;
    }

    void intersect(int j){
        ++trials;
        assert(j<n);
        int a=sizes[j-1],b=sizes[j];
        // The link of two adjacent windows is their intersection.
        for(int common=min({21,a,b});common>=0;--common){
            if(a+b-common>36||max(a,b)+common>43)continue;
            starts[j]=starts[j-1]+b-common;
            ends[j]=starts[j]-b;
            if(acceptable(j))intersect(j+1);
        }
    }

    void words(int i,int score){
        if(i==n){
            assert(score>H[n]);
            ++rows;
            starts[0]=sizes[0];
            ends[0]=0;
            intersect(1);
            return;
        }
        for(int z=28;z>=0;--z){
            int v=score+max(16,z);
            if(v+H[n-1-i]<=H[n])break;
            sizes[i]=z;
            bool good=true;
            int total=0;
            for(int j=i;j>=0;--j){
                total+=max(16,sizes[j]);
                if(i-j+1<n&&total>H[i-j+1]){good=false;break;}
            }
            if(good)words(i+1,v);
        }
    }
    void verify(){
        words(0,0);
        printf("%s %d cap %d rows %llu trials %llu\n",
               swapOnly?"swaps":"general",n,H[n],rows,trials);
        fflush(stdout);
    }
};
}

int main(int argc,char**argv){
    assert(argc==2);
    ifstream input(argv[1]);
    string line;
    for(int swaps=0;swaps<=1;swaps++){
        List caps{0,28,44};
        for(int n=3;n<=9;n++){
            assert(getline(input,line));
            istringstream row(line);
            int k;
            string tag,word;
            assert(row>>tag>>k>>word>>caps[n]);
            assert(tag==(swaps?"swaps":"general")&&k==n&&word=="bound");
            assert(0<=caps[n]&&caps[n]<=n*28);
            Replay{caps,swaps!=0,n}.verify();
        }
    }
    assert(!getline(input,line));
}
