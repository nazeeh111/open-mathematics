#include "spline.hpp"
#include "proposal.hpp"
#include <iomanip>
#include <fstream>
#include <string>
using spline::I;
using spline::Row;
using spline::U;
using spline::T;
using spline::Box;
using spline::Test;
using spline::W;
using spline::check;

I rounded(double t){
    check(std::isfinite(t)&&std::abs(t)<1e16,"numerical proposal");
    return std::llround(t);
}
Row propose(Proposal& p){
    auto f=p.u;
    p.convex(f);
    Row v(p.z+2);
    v[0]=max(I(0),rounded(f[0]*U*p.M));
    I prev=0;
    for(int i=1;i<=p.z;i++){
        I d=clamp(rounded((f[i]-f[i-1])*U*p.M),prev,U);
        v[i]=v[i-1]+d;
        prev=d;
    }
    v[p.z+1]=v[p.z]+U;
    I extra=max(I(0),p.J*U-v[p.z]);
    for(I& x:v)x+=extra;
    return v;
}

struct Input{
    char type;
    int l,u,a,b,R,n,sig,passes,taps,theta,mass;
    bool read(){
        cin>>ws;
        if(cin.eof())return false;
        check(bool(cin>>type>>l>>u>>a>>b>>R>>n>>sig>>passes>>taps>>theta>>mass),"input");
        check((type=='S'&&b==0)||type=='D',"mode");
        check(50<=R&&R<=320&&200<=n&&n<=2200&&10<=sig&&sig<=200,"resolution");
        check(1<=passes&&passes<=5&&0<=taps&&taps<=10,"proposal controls");
        check(500<=theta&&theta<=2000&&20<=mass&&mass<=120,"penalty parameters");
        return true;
    }
    I run(int ordinal){
        Box domain=type=='S'?Box::selection(l,u,a):Box::large(l,u,a,b);
        double rate=type=='S'?1.45-.98/sqrt(l):1.56;
        Proposal p(domain.k,R,n,sig*.001,rate*(theta*.001),mass*.001);
        p.dxH=fixed::show(domain.dU);
        p.dxL=fixed::show(domain.dL);
        p.ex=.85*domain.lag/T;
        p.k=pow(2./fixed::show(domain.hL+domain.hU)/(1+.5*fixed::show(domain.pL+domain.pU)),2);
        if(domain.clamp)p.K=max(76,int(round(p.k)));
        Row x{0},y{0};
        if(domain.k<=5){
            ifstream desc("fee"+to_string(domain.k)+".txt");
            check(bool(desc),"missing knots");
            p.pen.ax.push_back(0);
            p.pen.ay.push_back(0);
            I t,w;
            while(desc>>ws && !desc.eof()){
                check(bool(desc>>t>>w),"price input");
                check(t>x.back()&&t<4*U&&w>=y.back()&&w<=100*U,"price knot");
                x.push_back(t);
                y.push_back(w);
                p.pen.ax.push_back(double(t)/U);
                p.pen.ay.push_back(double(w)/U);
            }
            check(x.size()>1&&desc.eof(),"empty price data");
            x.push_back(4*U);
            y.push_back(y.back()+11*(x.back()-x[x.size()-2]));
        }else for(double q=1e-6;q<=102;q*=1.05){
            x.push_back(rounded(q*U));
            y.push_back(rounded(p.pen(q)*U));
        }
        spline::Fee fee(domain.k,x,y);
        const I bill=domain.totalFee(fee);
        V initial=p.u;
        vector<V> correction(n,V(p.z+1));
        I best=U,bestRoot=0,bestError=0;
        int chosen=0;
        for(int pass=1;pass<=passes;pass++){
            Test proof(R,p.J,domain,fee);
            p.u=initial;
            double t=0;
            proof.add(0,propose(p));
            for(int j=0;j<n;j++){
                double next=pow(double(j+1)/n,1.8);
                p.adjust=correction[j];
                p.forward(t,next);
                proof.add(rounded(T*next),propose(p));
                t=next;
            }
            check(proof.dates.back()==T,"unfinished time grid");
            I total=0;
            Row local;
            for(int j=0;j<n;j++){
                I amount=proof.error(j,local);
                check(amount<=U&&total+amount<=U,"correction");
                total+=amount;
                if(pass==passes)continue;
                // The next proposal can use the location of the residuals.
                V hit(local.size());
                double dt=(proof.dates[j+1]-proof.dates[j])/double(T);
                for(int i=0;i<=p.z;i++)hit[i]=double(local[i])/U/dt;
                V next=hit;
                for(int h=0;h<taps*taps;h++){
                    for(int i=1;i<p.z;i++)next[i]=.25*(hit[i-1]+2*hit[i]+hit[i+1]);
                    hit=next;
                }
                for(int i=0;i<=p.z;i++)correction[j][i]+=.85*hit[i];
            }
            I root=proof.root();
            if(root+total+bill<best){
                best=root+total+bill;
                bestRoot=root;
                bestError=total;
                chosen=pass;
            }
        }
        check(chosen>0,"candidate");
        I gap=domain.loss-best*(fixed::S/U);
        cout<<ordinal<<" "<<type<<" "<<l<<" "<<u<<" "<<a<<" "<<b
            <<" "<<domain.loss<<" "<<bestRoot<<" "<<bestError<<" "<<bill
            <<" "<<chosen<<" "<<gap<<endl;
        return gap;
    }
};
int main(int argc,char** argv){
    check(argc==1||argc==3,"optional start and end row");
    int start=argc==3?stoi(argv[1]):1,last=argc==3?stoi(argv[2]):1000;
    check(1<=start&&start<=last&&last<=1000,"range");
    Input box{};
    int ordinal=0;
    bool ok=true;
    while(box.read()){
        check(++ordinal<=1000,"too many rows");
        if(ordinal<start||ordinal>last)continue;
        I gap=box.run(ordinal);
        if(W(gap)*20000<W(47)*fixed::S){
            cerr<<"insufficient margin at row "<<ordinal<<": "<<fixed::show(gap)<<endl;
            ok=false;
        }
    }
    check(ordinal>=start,"empty range");
    return !ok;
}
