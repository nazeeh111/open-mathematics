// Exact integer certificate for a rounded rank-five tensor.
#define FIVE_OPT_LIBRARY
#include "five_opt.cpp"
#include <limits>
#include <string>

using Wide=__uint128_t;
std::string wide_decimal(Wide value){
    if(!value) return "0";
    std::string digits;
    for(;value;value/=10) digits.push_back('0'+unsigned(value%10));
    std::reverse(digits.begin(),digits.end());
    return digits;
}
int root_index(Z phase_value){
    for(int j=0;j<4;++j) if(roots[j]==phase_value) return j;
    std::abort();
}
void check_basis(const Basis& states,const std::vector<Cut>& cuts){
    std::array<int,256> seen{};
    const std::array<Pauli,5> gens={generator(1,0,0),generator(2,0,0),
        generator(4,0,0),generator(0,1,0),generator(0,0,1)};
    for(int a=0;a<nl;++a) {
        int support=0;
        for(int j=0;j<256;++j){
            const Z entry=states[a][j];
            if(entry!=Z{}) {root_index(4.*entry);++seen[j];++support;}
            if(seen[j]>1) std::abort();
            for(auto p:gens) if(phase(p,j)*entry!=states[a][j^p.first]) std::abort();
        }
        if(support!=16) std::abort();
    }
    for(const auto& cut:cuts) for(const auto& L:cut.paulis) for(int a=0;a<nl;++a){
        root_index(L.coefficient[a]);
        for(int j=0;j<256;++j)
            if(phase(L.physical,j)*states[a][j]!=
                L.coefficient[a]*states[L.target[a]][j^L.physical.first]) std::abort();
    }
}
struct Gaussian { int r,i; };
Gaussian rotate(Gaussian z,int phase){
    switch(phase){
        case 0:return z;
        case 1:return {-z.i,z.r};
        case 2:return {-z.r,-z.i};
        default:return {z.i,-z.r};
    }
}
Wide square(int v){
    return Wide(int64_t(v)*int64_t(v));
}
Wide cut_energy(const Cut& cut,const std::vector<Gaussian>& Zint){
    std::vector<int> xr(ds*width),xi(ds*width),yr(ds*width),yi(ds*width);
    for(int r=0;r<ds;++r) for(int a=0;a<nl;++a) for(int c=0;c<ds;++c){
        const auto v=Zint[nl*cut.indices[r*ds+c]+a];
        xr[r*width+a*ds+c]=v.r;
        xi[r*width+a*ds+c]=v.i;
    }
    Wide result=0;
    for(const auto& L:cut.paulis){
        for(int a=0;a<nl;++a){
            const int b=L.target[a], p=root_index(std::conj(L.coefficient[a]));
            for(int r=0;r<ds;++r) for(int c=0;c<ds;++c){
                const int j=r*width+b*ds+c,k=r*width+a*ds+c;
                const auto v=rotate({xr[j],xi[j]},p);
                yr[k]=v.r;yi[k]=v.i;
            }
        }
        for(int r=0;r<ds;++r) for(int c=r;c<ds;++c){
            const int *a=yr.data()+r*width,*b=yi.data()+r*width;
            const int *e=xr.data()+c*width,*f=xi.data()+c*width;
            int real=0,imag=0;
            for(int j=0;j<width;++j){
                real+=a[j]*e[j]+b[j]*f[j];
                imag+=b[j]*e[j]-a[j]*f[j];
            }
            if(r==c && imag!=0) std::abort();
            result+=(r==c?1:2)*(square(real)+square(imag));
        }
    }
    return result;
}

int main(int argc,char** argv){
    if(argc!=2 && argc!=3) return 1;
    const auto required=argc==3?std::strtoull(argv[2],nullptr,10):832;
    if(!required) return 1;
    std::ifstream input(argv[1],std::ios::binary);
    char magic[8];
    if(!input.read(magic,8) || std::string(magic,8)!="FIVEZ1LE") return 2;
    std::vector<Gaussian> Zint(nt*nl);
    Matrix Znumeric(nt*nl);
    uint64_t norm2=0;
    int maximum=0;
    for(size_t i=0;i<Zint.size();++i){
        int values[2];
        for(int& x:values){
            const int lo=input.get(),hi=input.get();
            if(lo<0 || hi<0) return 2;
            x=lo+256*hi;
            if(x>=32768) x-=65536;
            norm2+=int64_t(x)*x;
            maximum=std::max(maximum,std::abs(x));
        }
        Zint[i]={values[0],values[1]};
        Znumeric[i]=Z(values[0],values[1]);
    }
    if(input.get()!=EOF || norm2==0 || int64_t(2)*width*maximum*maximum>std::numeric_limits<int>::max()) return 2;
    const Basis states=basis();
    const auto cuts=build(states);
    check_basis(states,cuts);
    const Wide denominator=16*Wide(norm2)*norm2;
    Wide worst=0;
    int worst_cut=0;
    std::printf("mask\tpurity_numerator\tpurity_denominator\n");
    for(const auto& cut:cuts){
        const Wide numerator=cut_energy(cut,Zint);
        if(numerator>worst){worst=numerator;worst_cut=cut.mask;}
        std::printf("%d\t%s\t%s\n",cut.mask,wide_decimal(numerator).c_str(),wide_decimal(denominator).c_str());
        if(cut.mask==cuts[0].mask){
            const double logical=1296*(double(numerator)/double(denominator))-1;
            const double dense=direct(cut,states,Znumeric,double(norm2));
            std::fprintf(stderr,"Cut %d rounded residual exact-derived %.14g dense %.14g\n",cut.mask,logical,dense);
            if(std::abs(logical-dense)>1e-9) return 3;
        }
    }
    std::fprintf(stderr,"N=%llu max|component|=%d worst cut=%d purity=%s/%s ~ %.14g bound 1/%s\n",
                 static_cast<unsigned long long>(norm2),maximum,worst_cut,wide_decimal(worst).c_str(),
                 wide_decimal(denominator).c_str(),double(worst)/double(denominator),
                 wide_decimal(denominator/worst).c_str());
    return Wide(required)>denominator/worst?4:0;
}
