#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <numeric>
#include <random>
#include <string>
#include <vector>

constexpr int n=1296;
using Vec=std::array<double,n>;
using Digits=std::array<int,4>;
using Labels=std::array<std::array<int,2>,4>;

int mod(int x,int p) { return (x%p+p)%p; }
Digits digits(int index,int p) {
    Digits d;
    for(int i=3;i>=0;--i) {d[i]=index%p; index/=p;}
    return d;
}
int plus_index(const Digits& a,const Digits& b,int p) {
    int k=0;
    for(int i=0;i<4;++i) k=p*k+(a[i]+b[i])%p;
    return k;
}
Labels code(const Digits& a,int p) {
    auto [ax,az,bx,bz]=a;
    return {{{ax,az},{bx,bz},{(ax+bx)%p,(az+bz)%p},
             {mod(ax-bz,p),(az+bx+(p==2)*bz)%p}}};
}
int label_index(const Labels& x,const Labels& y,int i) {
    return ((2*x[i][0]+x[i][1])*9+3*y[i][0]+y[i][1]);
}

struct Cut {
    int mask,width;
    double weight;
    std::vector<uint16_t> old;
    std::vector<uint16_t> packed;
};

std::vector<Cut> build() {
    Labels binary[n],ternary[n];
    Digits b[n],t[n];
    for(int k=0;k<n;++k) {
        b[k]=digits(k/81,2); t[k]=digits(k%81,3);
        binary[k]=code(b[k],2); ternary[k]=code(t[k],3);
    }
    std::vector<Cut> cuts;
    for(int mask=1;mask<256;mask+=2) {
        if(__builtin_popcount(unsigned(mask))!=4) continue;
        int limit=0, left=-1,right=-1;
        for(int site=0;site<4;++site) {
            const int state=(mask>>(2*site))&3;
            if(state==3) {left=site;++limit;}
            if(state==0) right=site;
        }
        if(limit==2) continue;
        std::vector<int> order(n);
        std::iota(order.begin(),order.end(),0);
        if(left>=0) std::stable_sort(order.begin(),order.end(),[&](int a,int b){
            return label_index(binary[a],ternary[a],left)<label_index(binary[b],ternary[b],left);
        });
        const int width=left<0 ? n : 36;
        Cut cut{mask,width,1.0/(left<0 ? n*n : 36*36*36),{},{}};
        for(int d=1;d<n;++d) {
            if(right>=0 && label_index(binary[d],ternary[d],right)) continue;
            for(int c:order) {
                int f2=0, f3=0;
                for(int site=0;site<4;++site) {
                    const int state=(mask>>(2*site))&3;
                    if(state!=1 && state!=2) continue;
                    const int coordinate=state==1 ? 1 : 0;
                    f2-=binary[d][site][coordinate]*binary[c][site][1-coordinate];
                    f3-=ternary[d][site][coordinate]*ternary[c][site][1-coordinate];
                }
                const int target=81*plus_index(b[c],b[d],2)+plus_index(t[c],t[d],3);
                cut.old.push_back(c);
                cut.packed.push_back(target+2048*mod(3*f2+2*f3,6));
            }
        }
        cuts.push_back(std::move(cut));
    }
    return cuts;
}

double evaluate(const std::vector<Cut>& cuts,const Vec& angles,Vec* grad,
                std::vector<double>* profile=nullptr,double beta=0) {
    const double half=std::sqrt(3.0)/2;
    const double rc[]={1,.5,-.5,-1,-.5,.5}, ic[]={0,half,half,0,-half,-half};
    double x[6][n],y[6][n], tx[n],ty[n];
    for(int c=0;c<n;++c) {
        const double u=std::cos(angles[c]),v=std::sin(angles[c]);
        for(int k=0;k<6;++k) {x[k][c]=rc[k]*u-ic[k]*v; y[k][c]=rc[k]*v+ic[k]*u;}
    }
    if(grad) grad->fill(0);
    if(profile) profile->clear();
    double total=0;
    std::vector<Vec> cut_gradients;
    std::vector<double> cut_values;
    for(const auto& cut:cuts) {
        Vec* active=grad;
        if(grad && beta>0) {
            cut_gradients.emplace_back();
            active=&cut_gradients.back();
        }
        double subtotal=0;
        for(size_t start=0;start<cut.old.size();start+=cut.width) {
            double rx=0,ry=0;
            for(int i=0;i<cut.width;++i) {
                const int c=cut.old[start+i], value=cut.packed[start+i], e=value&2047, k=value>>11;
                tx[i]=x[k][e]*x[0][c]+y[k][e]*y[0][c];
                ty[i]=y[k][e]*x[0][c]-x[k][e]*y[0][c];
                rx+=tx[i]; ry+=ty[i];
            }
            subtotal+=rx*rx+ry*ry;
            if(active) {
                const double a=2*cut.weight*ry, b=-2*cut.weight*rx;
                for(int i=0;i<cut.width;++i) {
                    const double delta=a*tx[i]+b*ty[i];
                    (*active)[cut.packed[start+i]&2047]+=delta;
                    (*active)[cut.old[start+i]]-=delta;
                }
            }
        }
        total += cut.weight*subtotal;
        if(profile) profile->push_back(cut.weight*subtotal);
        if(beta>0) cut_values.push_back(cut.weight*subtotal);
    }
    if(beta>0) {
        const double maximum=*std::max_element(cut_values.begin(),cut_values.end());
        double sum=0;
        for(size_t i=0;i<cut_values.size();++i) {
            const double weight=std::exp(beta*(cut_values[i]-maximum));
            sum+=weight;
            if(grad) for(int c=0;c<n;++c) (*grad)[c]+=weight*cut_gradients[i][c];
        }
        if(grad) for(double& entry:*grad) entry/=sum;
        return maximum+std::log(sum)/beta;
    }
    return total;
}

Vec baseline() {
    constexpr int w2[]={1,1,1,1,1,1,0,1,1,0}, w3[]={0,0,1,0,0,1,0,2,2,2};
    const double pi=std::acos(-1.);
    Vec a;
    for(int k=0;k<n;++k) {
        auto b=digits(k/81,2),t=digits(k%81,3);
        int q2=0,q3=0, index=0;
        for(int i=0;i<4;++i) for(int j=i;j<4;++j,++index) {
            q2+=w2[index]*b[i]*b[j]*(i==j?1:2);
            q3+=w3[index]*t[i]*t[j]*(i==j?2:1);
        }
        a[k]=pi*mod(q2,4)/2+2*pi*mod(q3,3)/3;
    }
    return a;
}

void report(const std::vector<Cut>& cuts,const Vec& a) {
    std::vector<double> profile;
    auto objective=evaluate(cuts,a,nullptr,&profile);
    int perfect=3;
    for(double residual:profile) perfect+=residual<1e-20;
    std::printf("objective %.14g max-cut %.14g near-perfect %d/35\n",objective,
                *std::max_element(profile.begin(),profile.end()),perfect);
}

#ifndef BELL_OPT_LIBRARY
void save(const std::string& path,const Vec& angles) {
    const auto temporary=path+".tmp";
    {
        std::ofstream out(temporary);
        out << std::setprecision(17);
        for(double theta:angles) out << theta << '\n';
    }
    if(std::rename(temporary.c_str(),path.c_str())!=0) std::exit(4);
}

int minimax(const std::vector<Cut>& cuts,const char* input,int iterations,const char* output,
            double first_beta,double last_beta,double scale) {
    std::ifstream in(input);
    Vec angles, gradient, m{}, v{};
    for(double& a:angles) if(!(in>>a)) return 2;
    std::vector<double> profile;
    evaluate(cuts,angles,&gradient,&profile,first_beta);
    const double h=1e-5;
    Vec perturbed=angles;
    perturbed[77]+=h;
    const double plus=evaluate(cuts,perturbed,nullptr,nullptr,first_beta);
    perturbed[77]-=2*h;
    const double minus=evaluate(cuts,perturbed,nullptr,nullptr,first_beta);
    if(std::abs((plus-minus)/(2*h)-gradient[77])>1e-7) return 3;
    double best=*std::max_element(profile.begin(),profile.end());
    double correction1=1, correction2=1;
    for(int i=1;i<=iterations;++i) {
        correction1*=.9;correction2*=.999;
        const double progress=double(i)/iterations;
        const double beta=first_beta*std::pow(last_beta/first_beta,progress);
        const double rate=scale*(.1+.9*std::cos(.5*std::acos(-1.)*progress));
        for(int c=0;c<n;++c) {
            m[c]=.9*m[c]+.1*gradient[c];v[c]=.999*v[c]+.001*gradient[c]*gradient[c];
            angles[c]-=rate*(m[c]/(1-correction1))/(std::sqrt(v[c]/(1-correction2))+1e-10);
        }
        evaluate(cuts,angles,&gradient,&profile,beta);
        const double worst=*std::max_element(profile.begin(),profile.end());
        if(worst<best) {
            best=worst;
            save(output,angles);
        }
        if(i%10==0 || i==iterations) {
            std::printf("minimax %d beta %.4f sum %.12f worst %.12f best %.12f\n",
                        i,beta,std::accumulate(profile.begin(),profile.end(),0.),worst,best);
            std::fflush(stdout);
        }
    }
    return 0;
}

int main(int argc,char** argv) {
    const auto cuts=build();
    Vec a=baseline(), gradient;
    std::printf("Baseline "); report(cuts,a); std::fflush(stdout);
    if(argc>=3 && std::string(argv[1])=="--verify") {
        std::ifstream in(argv[2]);
        for(double& v:a) if(!(in>>v)) return 2;
        std::printf("Saved angles "); report(cuts,a);
        evaluate(cuts,a,&gradient);
        std::printf("Gradient Euclidean norm %.14g\n",
                    std::sqrt(std::inner_product(gradient.begin(),gradient.end(),gradient.begin(),0.)));
        return 0;
    }
    if(argc==8 && std::string(argv[1])=="--minimax")
        return minimax(cuts,argv[2],std::atoi(argv[3]),argv[4],
                       std::atof(argv[5]),std::atof(argv[6]),std::atof(argv[7]));
    if(argc<5) return 0;
    const auto seed=std::strtoull(argv[1],nullptr,10);
    const auto iterations=std::atoi(argv[2]);
    const auto noise=std::atof(argv[3]);
    std::mt19937_64 random(seed);
    std::normal_distribution<double> perturbation(0,noise);
    for(double& v:a) v+=perturbation(random);
    double initial=evaluate(cuts,a,&gradient);
    std::printf("seed %llu iterations %d noise %.6g initial %.14g\n",seed,iterations,noise,initial);
    std::fflush(stdout);
    unsigned probe=77;
    const double step=1e-5;
    Vec plus=a,minus=a;
    plus[probe]+=step;minus[probe]-=step;
    const double difference=(evaluate(cuts,plus,nullptr)-evaluate(cuts,minus,nullptr))/(2*step);
    if(std::abs(difference-gradient[probe])>1e-7) return 3;
    double best=initial;
    Vec best_angles=a,m{},v{};
    double correction1=1,correction2=1;
    for(int k=1;k<=iterations;++k) {
        correction1*=.9; correction2*=.999;
        const double rate=.09*(.2+.8*std::cos(.5*std::acos(-1.)*k/iterations));
        for(int c=0;c<n;++c) {
            m[c]=.9*m[c]+.1*gradient[c]; v[c]=.999*v[c]+.001*gradient[c]*gradient[c];
            a[c]-=rate*(m[c]/(1-correction1))/(std::sqrt(v[c]/(1-correction2))+1e-10);
        }
        const double objective=evaluate(cuts,a,&gradient);
        if(objective<best) {best=objective;best_angles=a;}
        if(k==iterations || k%50==0) {
            std::printf("iteration %d objective %.14g best %.14g\n",k,objective,best);
            std::fflush(stdout);
            std::ofstream out(argv[4]);
            out << std::setprecision(17);
            for(double theta:best_angles) out << theta << '\n';
        }
    }
    std::printf("Best "); report(cuts,best_angles);
    return 0;
}
#endif
