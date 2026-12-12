// Dyadic polynomial approximations for the beta quantile.
// Discovery only. The acceptance test never uses this class.
struct Quantile {
    static constexpr int width=32,degree=9;
    struct Poly { double c[degree+1]; };
    std::array<Poly,2*width*48> table{};
    double m;
    explicit Quantile(int mm):m(mm) {}
    void fill(Poly& a,double s0,double H) {
        double* c=a.c;
        double p=1/m,R=(1-s0)/H;
        c[0]=inverse(s0,m,0);
        double q[degree+1]={},r[degree+1]={};
        double g=(1+p)*.5, M=g*(1+2*p);
        for(int j=0;j<degree;++j) {
            for(int i=0;i<=j;++i)q[j]+=c[i]*c[j-i];
            for(int i=0;i<=j;++i)r[j]+=c[i]*q[j-i];
            double F=(j==0?1.:0.)+(1-p)*c[j]+(g-p)*q[j]-p*g*r[j];
            double h=(3*F/M+j*r[j])/((j+1)*R);
            double rest=0;
            for(int i=1;i<=j;++i)
                rest+=c[i]*q[j+1-i]+c[0]*c[i]*c[j+1-i];
            c[j+1]=(h-rest)/(3*q[0]);
        }
    }
    inline double operator()(double s) {
        bool hi=s>.5;
        double r=hi?1-s:s;
        if(r<0x1p-40)return inverse(s,m,0);
        int e;
        double f=2*std::frexp(r,&e);
        int k=int(f*width)-width;
        double b=1+(k+.5)/width;
        auto& a=table[((hi?48:0)-e)*width+k];
        if(a.c[0]==0) {
            double H=std::ldexp(1.,e-1);
            fill(a,hi?1-b*H:b*H,H);
        }
        double u=hi?b-f:f-b, v=a.c[degree];
        for(int j=degree-1;j>=0;--j)v=v*u+a.c[j];
        return v;
    }
};
