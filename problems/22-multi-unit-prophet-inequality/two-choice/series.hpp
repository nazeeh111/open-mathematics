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
        for(int j=0;j<degree;++j) {
            double prod=0,inner=0;
            for(int i=0;i<=j;++i)prod+=c[i]*c[j-i];
            for(int i=1;i<=j;++i)inner+=c[i]*c[j+1-i];
            double rhs=2*((j==0?1.:0.)+(1-p)*c[j]-p*prod)+(1+p)*j*prod;
            c[j+1]=(rhs/((1+p)*(j+1)*R)-inner)/(2*c[0]);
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

