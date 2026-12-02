// Independent verification using dense computational-basis flattenings.
#define ACCELERATE_NEW_LAPACK
#define BELL_OPT_LIBRARY
#include "bell_opt.cpp"
#include <Accelerate/Accelerate.h>
#include <complex>

using Complex=std::complex<double>;

int main(int argc,char** argv) {
    Vec angles=baseline();
    if(argc>1) {
        std::ifstream in(argv[1]);
        for(double& v:angles) if(!(in>>v)) return 2;
    }
    const double pi=std::acos(-1.0);
    const int precompute_count=6*n;
    std::vector<Complex> phase(precompute_count);
    for(int c=0;c<n;++c) for(int r=0;r<6;++r)
        phase[6*c+r]=std::polar(1./36,angles[c]+pi*r/3);
    std::vector<Complex> tensor(n*n);
    for(int c=0;c<n;++c) {
        const auto b=code(digits(c/81,2),2),t=code(digits(c%81,3),3);
        for(int y=0;y<n;++y) {
            auto u=digits(y/81,2),v=digits(y%81,3);
            int exponent=0,index=0;
            for(int i=0;i<4;++i) {
                const int right=3*u[i]+v[i];
                const int left=3*((u[i]+b[i][0])%2)+(v[i]+t[i][0])%3;
                index=index*36+left*6+right;
                exponent+=3*u[i]*b[i][1]+2*v[i]*t[i][1];
            }
            tensor[index]+=phase[6*c+exponent%6];
        }
    }
    std::vector<Complex> matrix(n*n), gram(n*n);
    double total=0,worst=0;
    int perfect=0;
    for(int mask=1;mask<256;mask+=2) {
        if(__builtin_popcount(unsigned(mask))!=4) continue;
        for(int k=0;k<n*n;++k) {
            int row=0,col=0,base_row=1,base_col=1,value=k;
            for(int i=7;i>=0;--i) {
                const int digit=value%6;
                value/=6;
                if((mask>>i)&1) {row+=base_row*digit;base_row*=6;}
                else {col+=base_col*digit;base_col*=6;}
            }
            matrix[row*n+col]=tensor[k];
        }
        cblas_zherk(CblasRowMajor,CblasUpper,CblasNoTrans,n,n,1,matrix.data(),n,0,gram.data(),n);
        double residual=0;
        for(int i=0;i<n;++i) {
            residual+=std::norm(gram[i*n+i]-1.);
            for(int j=i+1;j<n;++j) residual+=2*std::norm(gram[i*n+j]);
        }
        residual/=n;
        total+=residual; worst=std::max(worst,residual); perfect += residual<1e-20;
    }
    std::printf("Direct dense Gram objective %.14g max-cut %.14g near-perfect %d/35\n",total,worst,perfect);
}
