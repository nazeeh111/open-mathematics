// Bounded packed GF(2) elimination with 8-column panel lookup tables.
#include <bit>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
using namespace std;
void xors(U* a,const U* b,size_t n){for(size_t i=0;i<n;i++)a[i]^=b[i];}
int main(int argc,char**argv) try {
    if(argc<3)throw runtime_error("usage: reduce seed.bin projection.bin [seconds]");
    if(std::endian::native!=std::endian::little)throw runtime_error("little endian required");
    ifstream input(argv[1],ios::binary);unsigned n,m;
    input.read((char*)&n,4);input.read((char*)&m,4);
    if(!input||n>22529||!n||m>50000)throw runtime_error("invalid dimensions");
    size_t stride=(n+63)/64;
    vector<U> mem(size_t(m)*stride);input.read((char*)mem.data(),mem.size()*8);
    if(!input)throw runtime_error("truncated matrix");
    vector<U*> rows(m);for(unsigned i=0;i<m;i++)rows[i]=&mem[size_t(i)*stride];
    vector<int> piv(n,-1);vector<U> table(256*stride);unsigned rank=0;
    const auto start=chrono::steady_clock::now();
    const double limit=argc>3?stod(argv[3]):180.;
    for(unsigned block=0;block<n;block+=8){
        unsigned wi=block/64,shift=block%64,k=0,lim=min(8u,n-block);
        array<int,8> which;which.fill(-1);
        array<unsigned,8> sig{};
        auto get=[&](U* r){return unsigned((r[wi]>>shift)&255);};
        // Keep actual selected rows. Remaining signatures in the panel
        // are represented by their pivot-bit pattern.
        for(unsigned j=rank;j<m && k<lim;j++){
            unsigned v=get(rows[j]),used=0;
            for(unsigned b=0;b<lim;b++)if((v>>b&1) && which[b]>=0){
                v^=sig[b];used|=1u<<which[b];
            }
            if(!v)continue;
            unsigned b=__builtin_ctz(v);
            swap(rows[j],rows[rank+k]);
            while(used){unsigned t=__builtin_ctz(used);used&=used-1;
                xors(rows[rank+k]+wi,rows[rank+t]+wi,stride-wi);}
            which[b]=k;sig[b]=v;piv[block+b]=rank+k;k++;
        }
        if(!k)continue;
        for(int b=int(lim)-1;b>=0;b--)if(which[b]>=0)
            for(int a=0;a<b;a++)if(which[a]>=0 && (get(rows[rank+which[a]])>>b&1))
                xors(rows[rank+which[a]]+wi,rows[rank+which[b]]+wi,stride-wi);
        array<unsigned,256> idx{};
        for(unsigned v=0;v<256;v++)for(unsigned b=0;b<lim;b++)
            if(which[b]>=0 && (v>>b&1))idx[v]|=1u<<which[b];
        for(unsigned mask=1;mask<(1u<<k);mask++){
            unsigned b=__builtin_ctz(mask),prev=mask&(mask-1);
            U* dst=table.data()+mask*stride;
            const U* src=table.data()+prev*stride;
            for(size_t c=wi;c<stride;c++)dst[c]=src[c]^rows[rank+b][c];
        }
        for(unsigned j=0;j<m;j++)if(j<rank||j>=rank+k){
            unsigned mask=idx[get(rows[j])];
            if(mask)xors(rows[j]+wi,table.data()+mask*stride+wi,stride-wi);
        }
        rank+=k;
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>limit){
            cerr<<"bounded stop after column "<<block+lim<<"\n";break;}
    }
    vector<unsigned> free;for(unsigned i=0;i<n;i++)if(piv[i]<0)free.push_back(i);
    unsigned d=free.size();size_t outstride=(d+63)/64;
    ofstream out(argv[2],ios::binary);out.write((char*)&n,4);out.write((char*)&d,4);
    for(unsigned i=0;i<n;i++){
        vector<U> v(outstride);
        for(unsigned j=0;j<d;j++){
            unsigned t=free[j];bool value=piv[i]<0?t==i:((rows[piv[i]][t/64]>>(t%64))&1);
            if(value)v[j/64]|=U(1)<<(j%64);
        }
        out.write((char*)v.data(),v.size()*8);
    }
    if(!out)throw runtime_error("projection write failed");
    cout<<"certified rank "<<rank<<", quotient dimension "<<d<<"\n";
    return 0;
} catch(const exception&exc){cerr<<exc.what()<<"\n";return 1;}
