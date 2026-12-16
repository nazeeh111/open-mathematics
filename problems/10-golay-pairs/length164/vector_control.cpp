// Independent, slow binary row-equation solver for limited cross-checks.
// It uses neither the prefix kernel nor the vector span test.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
using Word=uint64_t;
using Poly=__uint128_t;
static std::string digits(Poly p) {
    std::string s;
    do {s.push_back("0123456789abcdef"[p&15]);p>>=4;}while(p);
    return std::string(s.rbegin(),s.rend());
}
static Poly times(Poly x,Poly y) {
    Poly r=0;
    while(y){
        if(y&1)r^=x;
        x<<=1;y>>=1;
    }
    return r;
}
static bool multiple(Poly h,Poly g) {
    for(int i=81;i>=20;i--) if((h>>i)&1)h^=g<<(i-20);
    return !h;
}
struct Elim {
    Word pivot[42]{};
    bool add(Word row){
        while(row>1){
            int b=63-__builtin_clzll(row);
            if(!pivot[b]){pivot[b]=row;return true;}
            row^=pivot[b];
        }
        return row==0;
    }
};
struct Control{
    Poly p,q,f,g;
    bool four;
    int top,signature;
    Word trow[82]={},krow[83]={};

    Word pass=0,eligible=0;
    Control(int sw,int a,int h,int sig):four(a==4),top(h),signature(sig){
        f=sw?0x1b4e5b:0x17ce7d;g=sw?0x17ce7d:0x1b4e5b;
        p=5;q=3;
        for(int i=0;i<4;i++){
            p=times(p,i<a?f:g);q=times(q,i<a?g:f);
        }
        assert((p>>82)==1&&(q>>81)==1);
        // Column zero is the affine constant. k(1)=1 is imposed separately.
        krow[0]=1;
        for(int i=1;i<=41;i++)krow[i]=Word(1)<<i;
        for(int i=42;i<=82;i++)krow[i]=krow[82-i]^Word((p>>i)&1);
        for(int i=0;i<82;i++)
            for(int j=0;j<=i;j++) if((q>>j)&1) trow[i]^=krow[i-j];
    }
    void one(Word ix){
        Poly h=1|(ix<<1);
        for(int i=0;i<=40;i++)if(((h^q)>>i)&1)h|=Poly(1)<<(81-i);
        Poly s=times(p,h);
        if(signature){
            // Reduction modulo (1+z)^7. The eight-bit fold is sufficient.
            auto fold=[](Poly z) {
                Word t=Word(z)^Word(z>>64);
                t^=t>>32;t^=t>>16;t^=t>>8;
                return unsigned(t&255);
            };
            unsigned b=fold(times(fold(p),fold(h)));
            if(b>=128)b^=255;
            if(b!=5&&b!=10)return;
        }
        // At i<=40 the coefficient rows for h*k are shifts of reversed h.
        // At larger i include the known reflected entries of k.
        Word parity=1;
        for(auto row:krow)parity^=row;
        Elim m;
        assert(m.add(parity));
        Word low=0;
        constexpr Word mask=(Word(1)<<42)-1;
        for(int i=0;i<82;i++){
            low=((low<<1)&mask)|Word((h>>i)&1);
            Word row=low;
            if(i>41){
                for(int j=42;j<=i;j++) if((h>>(i-j))&1) row^=krow[j];
            }
            if((s>>i)&1)row^=trow[i];
            if(!m.add(row))return;
            if(i==top+32){
                pass++;
                if(multiple(h,g)||(!four&&multiple(h,f)))return;
                eligible++;
            }
        }
        int dim=0;
        for(int j=1;j<=41;j++)if(!m.pivot[j])dim++;
        assert(dim<30);
        for(Word t=0;t<(Word(1)<<dim);t++){
            Word y=1,u=t;
            for(int j=1;j<=41;j++){
                Word c=m.pivot[j],v;
                if(c)v=__builtin_parityll(c&y);
                else {v=u&1;u>>=1;}
                y|=v<<j;
            }
            Poly k=0;
            for(int j=0;j<=82;j++)if(__builtin_parityll(krow[j]&y))k|=Poly(1)<<j;
            std::cout<<ix<<" "<<digits(h)<<" "<<digits(k)<<"\n";
        }
    }
};
int main(int argc,char**argv){
    if(argc!=7){std::cerr<<"swap a top start stop signature\n";return 1;}
    int sw=atoi(argv[1]),a=atoi(argv[2]),top=atoi(argv[3]),sig=atoi(argv[6]);
    Word lo=std::stoull(argv[4]),hi=std::stoull(argv[5]);
    assert(top>=24&&top<=38&&hi<=(Word(1)<<top)&&lo<hi);
    Control c(sw,a,top,sig);
    for(Word i=lo;i<hi;i++)
        for(Word j=0;j<(Word(1)<<(40-top));j++)c.one(i|(j<<top));
    std::cerr<<sw<<" "<<a<<" "<<top<<" "<<lo<<" "<<hi<<" "<<c.pass<<" "<<c.eligible<<"\n";
}
