// Search mirror masks with a non-affine integer labeling preserving differences.
// Consecutive runs have palindromic lengths. Enumerate from the center outwards.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>

namespace {
using U=std::uint64_t;
using W=__uint128_t;
constexpr int limit=125;
W bit(int i){return W(1)<<i;}
U reverse(U x) {
#if defined(__clang__)
    return __builtin_bitreverse64(x);
#else
    U r=0;for(int i=0;i<64;i++){r=(r<<1)|(x&1);x>>=1;}return r;
#endif
}
W reversed(W x,int m){return ((W(reverse(U(x)))<<64)|reverse(U(x>>64)))>>(128-m);}
std::string hex(W x){
    std::string str;
    do{str.push_back("0123456789abcdef"[x%16]);x>>=4;}while(x);
    return {str.rbegin(),str.rend()};
}
int high(W x){return (x>>64)?127-__builtin_clzll(U(x>>64)):63-__builtin_clzll(U(x));}
int odd(W x){return __builtin_parityll(U(x)^U(x>>64));}

// Each mirror pair has exactly one selected site. Both halves are represented
// in mirror-pair coordinates. Incidences are computed separately within the
// halves and between them, at each ORIGINAL positive lag.
bool admissible(W a,int m){
    W b=(bit(m)-1)^a;
    W ra=reversed(a,m),rb=reversed(b,m);
    W piv[limit+1]={};
    piv[1]=2;
    for(int d=2*m-1;d>=1;--d){
        W c,dbl,row;
        if(d>=m){
            c=a&(rb>>(d-m));
            row=c^(b&(ra>>(d-m)));
            dbl=0;
        }else{
            c=a&(rb<<(m-d));
            dbl=(a&(a>>d))|(b&(b>>d));
            row=c^(b&(ra<<(m-d)))^dbl^(dbl<<d);
        }
        row=(row<<1)|odd(c^dbl);
        while(row>1){
            int j=high(row);
            if(!piv[j]){piv[j]=row;break;}
            row^=piv[j];
        }
        if(row==1)return false;
    }
    return true;
}

struct Bounds {
    std::array<int,limit+1> lo,hi;
};
struct Test{
    int m;
    bool prune;
    int r;
    U leaves=0,hits=0,cuts=0,internal=0;
    int sum[limit+1]={}; // from the center
    Bounds spans[limit+1];
    Test(int m1,bool omit):m(m1),prune(omit){}
    int walk(int index) const{
        return index>=0?sum[index]:-sum[-index];
    }
    void leaf(int j,int u){
        // First half of the run list is (u, length[j], ..., length[1]).
        W a=bit(u)-1;
        int place=u;
        for(int i=j;i>0;i--){
            int length=sum[i]-sum[i-1];
            if(((j-i)&1)!=0)a|=(bit(length)-1)<<place;
            place+=length;
        }
        assert(place==m);
        leaves++;
        if(admissible(a,m)){
            hits++;
            std::cout<<"hit "<<m<<' '<<r<<' '<<j<<' '<<hex(a)<<'\n';
        }
    }
    void visit(int j,bool seenMin,int mode){
        internal++;
        const int left=m-sum[j];
        const auto &s=spans[j];
        if(j && seenMin && left>=1 && left<=r+1 && std::max(left,s.hi[0])>=2){
            bool valid=true;
            for(int l=0;l<j;l++){
                int v=m-walk(j-2*l);
                if(v>s.lo[l]+1){valid=false;break;}
            }
            if(valid)leaf(j,left);
        }
        for(int t=r;t<=r+1&&t<left;t++){
            int k=j+1;
            auto &b=spans[k];
            sum[k]=sum[j]+t;
            bool ok=true;
            // New odd windows abut one end. Their reflections have the
            // same size; all old windows are still present.
            for(int l=0;l<j;l++){
                int v=sum[k]-walk(k-2*l-1);
                int a=std::min(s.lo[l],v),d=std::max(s.hi[l],v);
                if(d-a>1){ok=false;break;}
                b.lo[l]=a;b.hi[l]=d;
            }
            if(!ok)continue;
            b.lo[j]=b.hi[j]=sum[k]+sum[k-1];
            // mode is the set of first letters of complete complementary
            // pairs read outwards. 4 means the first equal pair was found.
            int next=mode;
            if(prune && r==1 && !(k%2) && mode!=4){
                int first=sum[j]-sum[j-1];
                if(first==t)next=4;
                else next=mode|first;
                if(next==3){cuts++;continue;}
            }
            visit(k,seenMin||t==r,next);
        }
    }
    void run(){
        for(r=1;r<m;r++)visit(0,false,0);
        std::cout<<"summary "<<m<<' '<<prune<<' '<<internal<<' '
                 <<cuts<<' '<<leaves<<' '<<hits<<'\n'<<std::flush;
    }
};
}
int main(int argc,char**argv){
    if(argc<3){std::cerr<<"usage: sweep omit_mixed_pairs m ...\n";return 1;}
    bool omit=std::stoi(argv[1]);
    for(int j=2;j<argc;j++){
        int m=std::stoi(argv[j]);
        assert(m>1&&m<=limit&&m%2==1&&(!omit||m>5));
        Test(m,omit).run();
    }
}
