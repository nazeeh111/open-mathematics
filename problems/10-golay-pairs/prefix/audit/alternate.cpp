// Independent checker for binary reciprocal-filter searches, C++17.
// No project headers, source code or precomputed search results required.
//
// c++ -std=c++17 -O3 alternate.cpp -o alternate
// ./alternate direct 30 2 8 5
// ./alternate pade 30 2 10 5 13 17 29 37
//
// Arguments are algorithm, CPU seconds (0 for unlimited), degree interval,
// and one or more primes. The direct mode enumerates all coefficients at
// both leading signs. The other mode enumerates normalized sign prefixes
// via a rational interpolation problem in x=z/(1+z^2). Only a completed
// group is printed. A CPU timeout stops with nonzero exit status.
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Coeff = std::array<int,17>;
using History = std::array<uint8_t,16>; // newest coefficient of A/W first
using Count = uint64_t;
using Length = uint64_t; // up to 4^16 distinct full histories
using Short = std::array<int,9>;

static double elapsed() {return double(std::clock())/CLOCKS_PER_SEC;}
static double limit;
static void check_clock(){
    if(limit>0 && elapsed()>limit)throw std::runtime_error("CPU budget exceeded");
}
static int choose(int n,int r){
    int x=1;
    for(int i=1;i<=r;++i) x=x*(n+1-i)/i;
    return x;
}

struct Recurrence {
    Short den{1}, last{1};
    int order=0, previous=0, age=1, scale=1;
};

template<int p> struct Checker {
    int d,k,odd,step,root,inv[p]{};
    Count prefixes=0, extensions=0, visits=0;
    std::map<Coeff,Length> results;
    // a+root*b, partial sums of a-root*b spaced by step, coefficients
    // of the ratio in z, and coefficients of that same ratio in x.
    Coeff plus{}, sums{}, ratio{}, moment{}, a{}, b{}, direct{};
    int convert[17][17]{};
    int lift[9][17]{};
    std::vector<std::pair<History,Length>> todo;
    std::set<History> distinct;
    static int mod(int v) {int r=v%p;return r<0?r+p:r;}
    explicit Checker(int degree): d(degree),k(d/2),odd(d%2),step(2-odd) {
        if(d<2 || d>16) throw std::runtime_error("unsupported degree");
        for(int i=1;i<p;++i)
            for(int j=1;j<p;++j)if((i*j)%p==1)inv[i]=j;
        root=1;
        while(root<p && mod(root*root+1))++root;
        if(root==p)throw std::runtime_error("no square root of -1");
        // Coefficients [z^j] x^i, where x=z/(1+z^2).
        for(int j=1;j<=d;++j) for(int s=0;j-2*s>0;++s)
            convert[j][j-2*s]=(s%2?-1:1)*choose(j-s-1,s);
        // Coefficients of z^i (1+z^2)^(k-i).
        for(int i=0;i<=k;++i)for(int s=0;s<=k-i;++s)
            lift[i][i+2*s]=choose(k-i,s);
        a[0]=b[0]=direct[0]=1;
        plus[0]=1+root;
        sums[0]=mod(1-root);
        ratio[0]=moment[0]=p-root;
        todo.reserve(128);
    }
    bool coprime(const Coeff &w){
        // Polynomial Euclid by repeated leading-term subtraction.
        Coeff x=w, y{};
        std::reverse_copy(x.begin(),x.begin()+d+1,y.begin());
        int i=d,j=d;
        while(i>=0 && j>0){
            if(i<j){x.swap(y);std::swap(i,j);}
            if(!j)break;
            int c=mod(x[i]*inv[y[j]]);
            for(int h=0;h<=j;++h)x[h+i-j]=mod(x[h+i-j]-c*y[h]);
            while(i>=0 && !x[i])--i;
        }
        return i==0||j==0;
    }

    // For a primitive W the word must be (W*C, W#*C/root).
    // Given the last d entries of C, the next letter of A forces the
    // next entry of C. Test B and stop exactly at the all-zero history.
    Length length(const Coeff &w, const History &initial,Length used) {
        int orient=w[d]==root?1:-1;
        Coeff delta{};
        for(int j=0;j<d;++j)delta[j]=mod(-root*w[d-1-j]-orient*w[j+1]);
        todo.clear();
        todo.emplace_back(initial,used);
        for(size_t i=0;i<todo.size();++i) {
            if((i&32767)==32767)check_clock();
            auto [h,n]=todo[i];
            int shift=0,offset=0;
            for(int j=0;j<d;++j) {
                shift+=h[j]*delta[j];
                offset+=h[j]*w[j+1];
            }
            // B_i = orient*A_i + shift.
            for(int value:{1,-1}){
                int y=mod(orient*value+shift);
                if(y!=1 && y!=p-1)continue;
                History next{};
                next[0]=mod(value-offset);
                for(int j=1;j<d;++j)next[j]=h[j-1];
                if(next==History{})return n+1;
                // A tree is enough for direct coefficients only if there
                // are no cycles. Keep exact state membership in both modes.
                if(todo.size()<48){
                    bool seen=false;
                    for(auto &item:todo)if(next==item.first){seen=true;break;}
                    if(seen)continue;
                }else{
                    if(todo.size()==48){
                        distinct.clear();
                        for(auto &item:todo)distinct.insert(item.first);
                    }
                    if(!distinct.insert(next).second)continue;
                }
                todo.emplace_back(next,n+1);
            }
        }
        return 0;
    }
    void brute(int j){
        if(j<d){
            for(int i=0;i<p;++i){direct[j]=i;brute(j+1);}
            return;
        }
        for(int top:{root,p-root}){
            if((++prefixes & 16383)==0)check_clock();
            direct[d]=top;
            if(!coprime(direct))continue;
            ++extensions;
            Length n=length(direct,History{},0);
            if(n)results[direct]=n;
        }
    }

    // Given an interpolation denominator P in x, recover Q, then W.
    // With h=floor(d/2) and s=d mod 2,
    //   U = (1+z)^s (1+z^2)^h P(x),
    //   V = (1-z^(2-s)) (1+z^2)^(h-1+s) Q(x).
    // U=(W+W#)/(1+root), V=(W-W#)/(1+root).
    void continuation(const Short &den) {
        Short num{};
        for(int j=0;j<k+odd;++j){
            int x=0;
            for(int i=0;i<=j;++i)x+=den[i]*moment[j-i];
            num[j]=mod(x);
        }
        // A common zero at +1 or -1 is disallowed.
        for(int sign:{1,-1}){
            const Short &coeff=(odd&&sign==-1)?num:den;
            int t=0;
            // Evaluate 2^k P(sign/2), or the analogous Q value.
            for(int i=0;i<=k;++i)t=mod(2*t+((sign<0&&i%2)?-1:1)*coeff[i]);
            if(!t)return;
        }
        Coeff w{};
        for(int i=0;i<=k;++i)for(int j=i;j<=2*k-i;j+=2) {
            int u=den[i]*lift[i][j];
            w[j]+=u;
            if(odd)w[j+1]+=u;
        }
        for(int i=0;i<k+odd;++i)for(int j=i;j<=2*(k-1+odd)-i;j+=2) {
            int v=num[i]*lift[i+1-odd][j+1-odd];
            w[j]+=v;
            w[j+step]-=v;
        }
        for(int i=0;i<=d;++i)w[i]=mod(w[i]*mod((1+root)*inv[2]));
        if(w[0]!=1 || w[d]!=root)throw std::runtime_error("normalization failure");
        History state{};
        for(int j=0;j<d;++j){
            int x=a[j];
            for(int i=1;i<=j;++i)x-=w[i]*state[d-1-j+i];
            state[d-1-j]=mod(x);
            if(d<=8){
                int y=0;
                for(int i=0;i<=j;++i)y+=w[d-i]*state[d-1-j+i];
                if(mod(y-root*b[j]))throw std::runtime_error("letter mismatch");
            }
        }
        Length n=length(w,state,d);
        if(!n||!coprime(w))return;
        auto &record=results[w];
        if(!record||n<record)record=n;
    }

    // R(x(z)) = (A-root*B)/(A+root*B) * (1+z^step)/(1-z^step).
    // Given earlier letters, the next coefficients in z and x each
    // equal a known offset plus A_j-B_j.
    std::pair<int,int> offsets(int j)const {
        int t=j>=step?2*sums[j-step]:0;
        for(int i=1;i<j;++i)t-=plus[i]*ratio[j-i];
        t=mod(mod(t)*inv[1+root]);
        int r=t;
        for(int i=j-2;i>=1;i-=2)r-=convert[j][i]*moment[i];
        return {t,mod(r)};
    }
    // One Berlekamp-Massey update on the moments starting at index odd.
    // The required recurrence has order exactly k after 2k samples.
    bool update(int j,Recurrence &fit)const {
        int discrepancy=moment[j];
        for(int i=1;i<=fit.order;++i)discrepancy+=fit.den[i]*moment[j-i];
        discrepancy=mod(discrepancy);
        if(discrepancy==0){++fit.age;return true;}
        int n=j-odd;
        bool grow=(2*fit.order<=n);
        if(grow && n+1-fit.order>k)return false;
        if(fit.age+fit.previous>k)throw std::runtime_error("recurrence overflow");
        Short before=fit.den;
        int c=mod(discrepancy*inv[fit.scale]);
        for(int i=0;i<=fit.previous;++i){
            int &v=fit.den[i+fit.age];
            v=mod(v-c*fit.last[i]);
        }
        if(grow){
            fit.last=before;
            fit.scale=discrepancy;
            fit.age=1;
            fit.previous=fit.order;
            fit.order=n+1-fit.order;
        }else ++fit.age;
        return true;
    }
    void visit(int j,const Recurrence &fit){
        if((++visits & 32767)==0) check_clock();
        if(j==d-1 && fit.order!=k)return;
        auto [tbase,rbase]=offsets(j);
        for(int x:{1,-1}){
            if(j==1&&!odd&&x<0)continue;
            for(int y:{1,-1}){
                a[j]=x;b[j]=y;
                plus[j]=x+root*y;
                sums[j]=mod(x-root*y+(j>=step?sums[j-step]:0));
                ratio[j]=mod(tbase+x-y);
                moment[j]=mod(rbase+x-y);
                Recurrence next=fit;
                if(!update(j,next))continue;
                if(j<d-1){visit(j+1,next);continue;}
                ++prefixes;
                int diff=offsets(d).second;
                for(int i=1;i<=k;++i)diff+=next.den[i]*moment[d-i];
                diff=mod(diff);
                if(diff==0||diff==2||diff==p-2){
                    ++extensions;
                    continuation(next.den);
                }
            }
        }
    }
    void run(bool exhaustive){
        double start=elapsed();
        if(exhaustive)brute(1);
        else{
            Recurrence fit;
            if(!odd && !update(0,fit))throw std::runtime_error("initial moment");
            visit(1,fit);
        }
        for(const auto &[w,n]:results){
            std::cout<<"filter "<<d<<' '<<p<<' '<<n;
            for(int i=0;i<=d;++i)std::cout<<' '<<w[i];
            std::cout<<'\n';
        }
        std::cout<<(exhaustive?"direct ":"pade ")<<d<<' '<<p<<' '
                 <<prefixes<<' '<<extensions<<' '<<results.size()<<std::endl;
        std::cerr<<"CPU "<<d<<' '<<p<<' '<<elapsed()-start<<" total "<<elapsed()<<std::endl;
    }
};

int main(int argc,char **argv){
    try{
        if(argc<6)throw std::runtime_error("usage: alternate direct|pade seconds lo hi primes...");
        std::string mode=argv[1];
        if(mode!="direct"&&mode!="pade")throw std::runtime_error("unknown algorithm");
        limit=std::stod(argv[2]);
        int low=std::stoi(argv[3]),high=std::stoi(argv[4]);
        if(low>high||low<2||high>16)throw std::runtime_error("invalid interval");
        for(int d=low;d<=high;++d)for(int i=5;i<argc;++i){
            int p=std::stoi(argv[i]);
            switch(p){
#define RUN(P) case P: Checker<P>(d).run(mode=="direct");break
                RUN(5);RUN(13);RUN(17);RUN(29);RUN(37);RUN(41);RUN(53);RUN(61);
#undef RUN
                default:throw std::runtime_error("unsupported prime");
            }
        }
    }catch(const std::exception &e){
        std::cerr<<e.what()<<" after "<<elapsed()<<" CPU seconds\n";
        return 1;
    }
}
