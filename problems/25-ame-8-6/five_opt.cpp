#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
#include <algorithm>
#include <array>
#include <cmath>
#include <chrono>
#include <string>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <random>
#include <vector>

using Z=std::complex<double>;
using Matrix=std::vector<Z>;
using Pauli=std::pair<int,int>;
constexpr int nt=6561, nl=8, ds=81, width=ds*nl, nq=1296;
const Z roots[]={{1,0},{0,1},{-1,0},{0,-1}};
int pc(int x){return __builtin_popcount(unsigned(x));}
Pauli generator(int a,int u,int v){
    const int t=(2*a%8)^((a&4)?3:0);
    Pauli result{};
    for(int i=0;i<8;++i){
        result.first|=(u^(pc(a&i)%2))<<i;
        result.second|=(v^(pc(t&i)%2))<<i;
    }
    return result;
}
Z phase(Pauli p,int bits){
    return roots[(pc(p.first&p.second)+2*pc(p.second&bits))%4];
}
using Basis=std::array<std::array<Z,256>,nl>;
Basis basis(){
    Basis states{};
    int found=0;
    std::array<Pauli,5> gens={generator(1,0,0),generator(2,0,0),
        generator(4,0,0),generator(0,1,0),generator(0,0,1)};
    for(int seed=0;seed<256;++seed){
        bool used=false;
        for(int a=0;a<found;++a) used|=states[a][seed]!=Z{};
        if(used) continue;
        std::array<Z,256> w{};
        w[seed]=1;
        for(Pauli p:gens){
            auto temp=w;
            for(int j=0;j<256;++j) temp[j^p.first]+=phase(p,j)*w[j];
            w=temp;
        }
        double norm=0;
        for(auto z:w) norm+=std::norm(z);
        if(!norm) continue;
        if(found==nl) std::abort();
        for(int j=0;j<256;++j) states[found][j]=w[j]/std::sqrt(norm);
        ++found;
    }
    if(found!=nl) std::abort();
    return states;
}
struct Logical {
    Pauli physical;
    std::array<int,nl> target;
    std::array<Z,nl> coefficient;
};
struct Cut {
    int mask;
    std::array<int,nt> indices;
    std::vector<Logical> paulis;
};
std::vector<Cut> build(const Basis& states){
    std::vector<Pauli> stabilizer;
    for(int a=0;a<8;++a) for(int u=0;u<2;++u) for(int v=0;v<2;++v)
        stabilizer.push_back(generator(a,u,v));
    std::array<int,256> owner, first{};
    owner.fill(-1);
    for(int a=0;a<nl;++a) for(int j=255;j>=0;--j) if(states[a][j]!=Z{}){
        owner[j]=a; first[a]=j;
    }
    std::vector<Cut> cuts;
    for(int mask=1;mask<256;mask+=2) if(pc(mask)==4){
        Cut cut{};
        cut.mask=mask;
        for(int x=0;x<256;++x) for(int z=0;z<256;++z){
            if((x|z)&~mask) continue;
            bool commutes=true;
            for(auto [u,v]:stabilizer) commutes&=(pc(x&v)+pc(z&u))%2==0;
            if(!commutes) continue;
            Logical l{};
            l.physical={x,z};
            for(int a=0;a<nl;++a){
                int j=first[a], k=j^x, b=owner[k];
                if(b<0) std::abort();
                l.target[a]=b;
                l.coefficient[a]=phase({x,z},j)*states[a][j]/states[b][k];
            }
            cut.paulis.push_back(l);
        }
        if(cut.paulis.size()!=nl) std::abort();
        for(int j=0;j<nt;++j){
            int value=j,row=0,col=0,rs=1,cs=1;
            for(int site=0;site<8;++site){
                const int digit=value%3;
                value/=3;
                if((mask>>site)&1){row+=digit*rs;rs*=3;}
                else {col+=digit*cs;cs*=3;}
            }
            cut.indices[row*ds+col]=j;
        }
        cuts.push_back(cut);
    }
    return cuts;
}
void gemm(int m,int k,int n,const Z* A,const Z* B,Z* C,bool adjoint,double beta=0){
    constexpr Z one=1.;
    const Z accum=beta;
    cblas_zgemm(CblasRowMajor,CblasNoTrans,adjoint?CblasConjTrans:CblasNoTrans,
                m,n,k,&one,A,k,B,adjoint?k:n,&accum,C,n);
}

double objective(const std::vector<Cut>& cuts,const Matrix& V,Matrix* grad,
                 std::vector<double>* profile=nullptr){
    if(grad) grad->assign(V.size(),Z{});
    if(profile) profile->clear();
    Matrix X(ds*width),Y(ds*width),M(ds*ds),G(ds*width);
    double value=0;
    constexpr double scale=81.0/64;
    for(const auto& cut:cuts){
        for(int r=0;r<ds;++r) for(int a=0;a<nl;++a) for(int c=0;c<ds;++c)
            X[r*width+a*ds+c]=V[nl*cut.indices[r*ds+c]+a];
        std::fill(G.begin(),G.end(),Z{});
        double residual=-1.;
        for(const auto& L:cut.paulis){
            for(int r=0;r<ds;++r) for(int a=0;a<nl;++a){
                const int b=L.target[a];
                const Z coefficient=std::conj(L.coefficient[a]);
                for(int c=0;c<ds;++c) Y[r*width+a*ds+c]=coefficient*X[r*width+b*ds+c];
            }
            gemm(ds,width,ds,Y.data(),X.data(),M.data(),true);
            for(auto z:M) residual+=scale*std::norm(z);
            if(grad) gemm(ds,ds,width,M.data(),Y.data(),G.data(),false,1.);
        }
        if(grad) for(int r=0;r<ds;++r) for(int a=0;a<nl;++a) for(int c=0;c<ds;++c)
            (*grad)[nl*cut.indices[r*ds+c]+a]+=4*scale*G[r*width+a*ds+c];
        value+=residual;
        if(profile) profile->push_back(residual);
    }
    return value;
}
void qr(Matrix& V){
    for(int a=0;a<nl;++a){
        for(int b=0;b<a;++b){
            Z overlap=0.;
            for(int i=0;i<nt;++i) overlap+=std::conj(V[i*nl+b])*V[i*nl+a];
            for(int i=0;i<nt;++i) V[i*nl+a]-=overlap*V[i*nl+b];
        }
        double norm=0;
        for(int i=0;i<nt;++i) norm+=std::norm(V[i*nl+a]);
        for(int i=0;i<nt;++i) V[i*nl+a]/=std::sqrt(norm);
    }
}
void project(const Matrix& V,Matrix& G){
    Z H[nl][nl]{};
    for(int a=0;a<nl;++a) for(int b=0;b<nl;++b)
        for(int i=0;i<nt;++i) H[a][b]+=std::conj(V[i*nl+a])*G[i*nl+b];
    for(int i=0;i<nt;++i) for(int a=0;a<nl;++a) for(int b=0;b<nl;++b)
        G[i*nl+a]-=V[i*nl+b]*(H[b][a]+std::conj(H[a][b]))*.5;
}
double orthogonality(const Matrix& V){
    double max_error=0;
    for(int a=0;a<nl;++a) for(int b=0;b<nl;++b){
        Z overlap=0.;
        for(int i=0;i<nt;++i) overlap+=std::conj(V[i*nl+a])*V[i*nl+b];
        max_error=std::max(max_error,std::abs(overlap-double(a==b)));
    }
    return max_error;
}
double direct(const Cut& cut,const Basis& states,const Matrix& V,double norm2=8.){

    Matrix U(nq*nq),gram(nq*nq);
    for(int b=0;b<256;++b){
        int row=0,col=0,rs=1,cs=1;
        for(int i=0;i<8;++i){
            const int digit=(b>>i)&1;
            if((cut.mask>>i)&1){row+=digit*rs;rs*=2;}
            else{col+=digit*cs;cs*=2;}
        }
        for(int r=0;r<ds;++r) for(int c=0;c<ds;++c){
            Z amp=0;
            const int j=cut.indices[r*ds+c];
            for(int a=0;a<nl;++a) amp+=states[a][b]*V[nl*j+a];
            U[(row*ds+r)*nq+col*ds+c]=36/std::sqrt(norm2)*amp;
        }
    }
    cblas_zherk(CblasRowMajor,CblasUpper,CblasNoTrans,nq,nq,1,U.data(),nq,0,gram.data(),nq);
    double residual=0;
    for(int i=0;i<nq;++i){
        residual+=std::norm(gram[i*nq+i]-1.);
        for(int j=i+1;j<nq;++j) residual+=2*std::norm(gram[i*nq+j]);
    }
    return residual/nq;
}
#ifndef FIVE_OPT_LIBRARY
bool save_rounded(const Matrix& V,const char* path,double scale){
    std::ofstream out(path,std::ios::binary);
    out.write("FIVEZ1LE",8);
    for(auto z:V) for(double component:{z.real(),z.imag()}){
        long x=std::lround(scale*component);
        if(x < -32768 || x > 32767) return false;
        const auto bits=static_cast<uint16_t>(x);
        const uint8_t bytes[]={static_cast<uint8_t>(bits),static_cast<uint8_t>(bits>>8)};
        out.write(reinterpret_cast<const char*>(bytes),2);
    }
    return static_cast<bool>(out);
}
double inner(const Matrix& a,const Matrix& b){
    double sum=0;
    for(size_t i=0;i<a.size();++i) sum+=(std::conj(a[i])*b[i]).real();
    return sum;
}

double refine_rcg(const std::vector<Cut>& cuts,Matrix& V,Matrix& G,std::vector<double>& profile,
                  double value,int iterations,double step){
    using Clock=std::chrono::steady_clock;
    const auto start=Clock::now();
    project(V,G);
    Matrix direction=G,trial,trial_gradient,old_gradient;
    std::vector<double> trial_profile;
    for(auto& z:direction) z=-z;
    double norm2=inner(G,G);
    int evaluations=0;
    std::printf("rcg step 0 objective %.14g worst %.14g tangent gradient %.12g\n",value,
                *std::max_element(profile.begin(),profile.end()),std::sqrt(norm2));
    std::fflush(stdout);
    for(int iteration=1;iteration<=iterations;++iteration){
        if(norm2==0.) break;
        double slope=inner(G,direction);
        if(slope>=-0.01*norm2){
            direction=G;
            for(auto& z:direction) z=-z;
            slope=-norm2;
        }
        bool accepted=false;
        double next=0;
        for(int attempt=0;attempt<25;++attempt){
            trial=V;
            for(size_t i=0;i<V.size();++i) trial[i]+=step*direction[i];
            qr(trial);
            next=objective(cuts,trial,&trial_gradient,&trial_profile);
            ++evaluations;
            if(next<=value+1e-4*step*slope){
                accepted=true;
                break;
            }
            step*=.5;
        }
        if(!accepted) break;
        value=next;
        V.swap(trial);
        profile.swap(trial_profile);
        project(V,trial_gradient);
        old_gradient=G;
        project(V,old_gradient);
        project(V,direction);
        const double next_norm2=inner(trial_gradient,trial_gradient);
        double beta=std::max(0.,(next_norm2-inner(trial_gradient,old_gradient))/norm2);
        if(iteration%30==0) beta=0;
        for(size_t i=0;i<V.size();++i) direction[i]=beta*direction[i]-trial_gradient[i];
        G.swap(trial_gradient);
        norm2=next_norm2;
        if(iteration%10==0 || iteration==iterations){
            double elapsed=std::chrono::duration<double>(Clock::now()-start).count();
            std::printf("rcg step %d step-size %.8g objective %.14g worst %.14g tangent gradient %.12g evaluations %d elapsed %.3f s\n",
                        iteration,step,value,*std::max_element(profile.begin(),profile.end()),
                        std::sqrt(norm2),evaluations,elapsed);
            std::fflush(stdout);
        }
        step=std::min(step*1.08,1.);
    }
    return value;
}
int main(int argc,char** argv){
    const auto seed=argc>1?std::strtoull(argv[1],nullptr,10):25;
    const int iterations=argc>2?std::atoi(argv[2]):100;
    double step=argc>3?std::atof(argv[3]):.15;
    auto states=basis();
    auto cuts=build(states);
    Matrix V(nt*nl),G, trial;
    std::mt19937_64 rng(seed);
    std::normal_distribution<double> normal;
    for(auto& z:V){const double re=normal(rng);z={re,normal(rng)};}
    qr(V);
    std::vector<double> profile;
    double value=objective(cuts,V,&G,&profile);
    const double init_direct=direct(cuts[0],states,V);
    std::printf("seed %llu steps %d initial step %.8g objective %.14g worst %.14g\n",seed,iterations,step,
                value,*std::max_element(profile.begin(),profile.end()));
    std::printf("initial cut %d logical %.14g dense %.14g\n",cuts[0].mask,profile[0],init_direct);
    std::fflush(stdout);
    if(std::abs(init_direct-profile[0])>1e-9) return 2;
    const auto probe=677;
    constexpr double epsilon=1e-6;
    trial=V;trial[probe]+=epsilon*Z(0,1);
    const auto plus=objective(cuts,trial,nullptr);
    trial[probe]-=2*epsilon*Z(0,1);
    const auto minus=objective(cuts,trial,nullptr);
    const auto numeric=(plus-minus)/(2*epsilon);
    std::printf("finite difference %.12g analytic %.12g\n",numeric,G[probe].imag());
    std::fflush(stdout);
    if(std::abs(numeric-G[probe].imag())>1e-6) return 3;
    for(int iteration=1;iteration<=iterations;++iteration){
        project(V,G);
        double norm2=0;
        for(auto z:G) norm2+=std::norm(z);
        while(true){
            trial=V;
            for(size_t i=0;i<trial.size();++i) trial[i]-=step*G[i];
            qr(trial);
            const double next=objective(cuts,trial,nullptr);
            if(next<value-0.1*step*norm2 || step<1e-9) break;
            step*=.5;
        }
        V.swap(trial);
        value=objective(cuts,V,&G,&profile);
        if(iteration%5==0||iteration==iterations){
            std::printf("step %d size %.8g objective %.14g worst %.14g\n",iteration,step,value,
                        *std::max_element(profile.begin(),profile.end()));
            std::fflush(stdout);
        }
        step=std::min(step*1.04,1.);
    }
    const bool refine=argc>4 && std::string(argv[4])=="--rcg";
    if(refine){
        const int extra=argc>5?std::atoi(argv[5]):200;
        const double rcg_step=argc>6?std::atof(argv[6]):.07;
        value=refine_rcg(cuts,V,G,profile,value,extra,rcg_step);
    }
    const auto end_direct=direct(cuts[0],states,V);
    std::printf("final cut %d logical %.14g dense %.14g orthogonality %.6g\n",
                cuts[0].mask,profile[0],end_direct,orthogonality(V));
    if(std::abs(end_direct-profile[0])>1e-9 || orthogonality(V)>1e-12) return 4;
    if(refine && argc>7 && !save_rounded(V,argv[7],argc>8?std::atof(argv[8]):8192.)) return 5;
    if(argc>4 && !refine && !save_rounded(V,argv[4],argc>5?std::atof(argv[5]):8192.)) return 5;
}
#endif
