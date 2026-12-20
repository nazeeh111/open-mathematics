// Alternate continuum bound using the distribution function of the
// triangular kernel. Only a numerical proposal is shared with bands.cpp.
#include "proposal.hpp"
#include <array>
#include <stdexcept>
#include <fstream>
#include <cstdint>
#include <string>

namespace alt {
using I=int64_t;
using W=__int128;
using Row=vector<I>;
constexpr I H=I(1)<<36,Q=I(1)<<48,T=I(1)<<30,A=I(1)<<17;
void need(bool ok,const char* msg){if(!ok)throw runtime_error(msg);}
I above(W n,W d){
    need(d>0,"bad denominator");
    W q=n>0?(n+d-1)/d:n/d;
    need(-(W(1)<<62)<q&&q<(W(1)<<62),"quotient");
    return I(q);
}
I below(W n,W d){return -above(-n,d);}
I rnd(double x){
    need(std::isfinite(x)&&abs(x)<1e16,"bad proposal");
    return I(llround(x));
}

I poisson(I k,I v,I w){
    // Upper and lower relative masses accumulated separately, with the total
    // bounded from below. No tail needed in the positive part.
    W mean=W(k)*v;
    I j=I(mean/w);
    if(!mean)return H;
    I anchor=I(1)<<58;
    W total=anchor,loss=W(max<I>(0,k-j))*anchor;
    for(int sign:{-1,1}){
        I l=anchor,u=l;
        for(I i=j+sign;i>=0&&i<=max(k,j+I(40+10*sqrt(j)));i+=sign){
            W num=sign>0?mean:W(i+1)*w;
            W den=sign>0?W(i)*w:mean;
            need(num<=den,"Poisson mode");
            l=below(l*num,den);
            u=above(u*num,den);
            total+=l;
            if(i<k)loss+=W(u)*(k-i);
            if(sign>0&&i>=k&&l==0)break;
        }
    }
    return above(loss*H,total*k);
}

struct Bill {
    Row x{0},f{0};
    I cost=0;
    Bill(int k,bool clamp,I multiplier,Proposal& P){
        Row u{0},v{0};
        if(k<=5){
            ifstream in("fee"+to_string(k)+".txt");
            I a,b;
            while(in>>a>>b){u.push_back(a);v.push_back(b);}
            need(in.eof()&&u.size()>2,"fee input");
            for(size_t i=0;i<u.size();i++){
                P.pen.ax.push_back(double(u[i])/H);
                P.pen.ay.push_back(double(v[i])/H);
            }
            v.push_back(v.back()+11*(4*H-u.back()));u.push_back(4*H);
        }else{
            for(double q=1e-6;q<=102;q*=1.05){
                u.push_back(rnd(q*H));v.push_back(rnd(P.pen(q)*H));
            }
        }
        // From the current knot choose the least forward slope.
        W expectation=0;
        I atOne=0;
        for(int i=0;i+1<int(u.size());){
            int l=i+1;
            for(int j=l+1;j<int(u.size());j++){
                if(W(v[j]-v[i])*(u[l]-u[i])<=W(v[l]-v[i])*(u[j]-u[i]))l=j;
            }
            I width=u[l]-u[i],delta=v[l]-v[i];
            need(width>0&&width<256*H&&0<=delta&&delta<=12*width,"fee slope");
            if(x.size()>=2){
                int n=int(x.size())-1;
                need(W(delta)*(x[n]-x[n-1])>=W(width)*(f[n]-f[n-1]),"fee convexity");
            }
            expectation+=W(width)*poisson(k,delta,width);
            x.push_back(u[l]);f.push_back(v[l]);
            atOne=max(atOne,u[l]-v[l]);
            i=l;
        }
        cost=above(W(above(expectation,H))*multiplier,Q)+(clamp?atOne:0);
    }
    I operator()(I t)const{
        if(t<=0)return 0;
        auto j=lower_bound(x.begin(),x.end(),t)-x.begin();
        need(j<int(x.size()),"conjugate range");
        return above(W(x[j]-t)*f[j-1]+W(t-x[j-1])*f[j],x[j]-x[j-1]);
    }
};

I minusLog(I x){
    // Lower approximation by powers of 1-x where 1/2 <= x <= 1.
    constexpr I scale=I(1)<<54;
    I y=scale-(scale/T)*x,sum=0,v=y;
    for(int j=1;j<=50;j++){
        sum+=v/j;
        v=I(W(v)*y/scale);
    }
    return sum;
}
I profile(I m){
    if(m<=0)return T;
    if(m>=T)return 0;
    I y=m,log=0;
    static I ld=minusLog(T/2);
    while(y<T/2){y*=2;log+=ld;}
    return T-m-below(W(m)*(log+minusLog(y)),I(1)<<54);
}

struct Offset{
    I u,v;
    Offset(I h,I p,I g,int R,bool more){
        auto direct=more?above:below;
        u=direct(W(h)*g*R*A,W(T)*Q);
        v=direct(W(u)*p,Q);
        need(0<=v&&v<=u&&u<=2*R*A,"offsets");
    }
};

struct Sums {
    I p=0,q=0,r=0;
    Sums add(I w,I i)const{return {p+w,q+w*i,r+w*i*i};}
    Sums operator-(const Sums& k)const{return {p-k.p,q-k.q,r-k.r};}
    // Sum over knots i of mass[i]*(x-i A)*(y-i A).
    W eval(I x,I y)const{return W(p)*x*y-W(q)*(x+y)*A+W(r)*A*A;}
};

struct Measure {
    vector<Sums> data{{}};
    void put(int i,I w){
        auto m=data.back().add(w,i);
        need(abs(m.p)<=H&&i<=2100,"variation");
        data.push_back(m);
    }
    Sums thru(I x)const{
        return x<0?Sums{}:data[min<I>(1+x/A,I(data.size())-1)];
    }
    // The distribution function of the position on the triangle with
    // offsets 0,v,u is y²/(uv) for y in [0,v], then
    // 1-(u-y)²/(u(u-v)) for y in [v,u]. At v=0 or v=u one term is absent.
    // Knots crossed by a weight cannot occur in the interior of this subcell.
    void values(I x,I y,const Offset& z,int R,I* result)const{
        I u=z.u,v=z.v;
        Sums mid=thru(x-v),belowV=thru(x)-mid,aboveV=mid-thru(x-u);
        for(int j=0;j<3;j++){
            I a=j==2?y:x,b=j==0?x:y;
            result[j]+=above(W(R)*mid.p,2);
            if(v>0)
                result[j]+=above(W(R)*belowV.eval(a,b),W(2)*u*v);
            if(u>v)
                result[j]+=above(-W(R)*aboveV.eval(a-u,b-u),W(2)*u*(u-v));
        }
    }
};
struct Field {
    Row v;
    Measure pos,neg;
    Field(Proposal& P) {
        V u=P.u;
        P.convex(u);
        v.push_back(max<I>(0,rnd(u[0]*P.M*H)));
        I prev=0;
        for(int i=1;i<=P.z;i++){
            I gap=clamp(rnd((u[i]-u[i-1])*P.M*H),prev,H);
            v.push_back(v.back()+gap);
            prev=gap;
        }
        I t=max<I>(0,H*P.J-v.back());
        for(I& a:v)a+=t;
        need(v.back()<5000*H&&v.back()>=P.J*H&&v[0]>=0,"dominance");
        I old=0;
        for(int i=0;i<=P.z+1;i++){
            I dif=get(i+1)-2*get(i)+get(i-1);
            need(dif>=0&&dif<=H,"curvature");
            pos.put(i,max<I>(0,dif-old));
            neg.put(i,min<I>(0,dif-old));
            old=dif;
        }
        need(old==0,"tail");
    }
    I get(int i)const{
        int last=int(v.size())-1;
        if(i<0)return v[0];
        if(i>last)return v.back()+(i-last)*H;
        return v[i];
    }
    W value(int i,I x,I y)const{
        I v0=get(i);
        return W(2)*v0*A*A+W(get(i+1)-v0)*x*y+W(get(i-1)-v0)*(A-x)*(A-y);
    }
};

struct Domain{
    int id,l,u,a,b,R,n,sig,passes,taps,theta,mass,k;
    char mode;
    I h,H0,p,P,d,D,lag,c,multiplier;
    bool read(){
        return bool(cin>>id>>mode>>l>>u>>a>>b>>R>>n>>sig>>passes>>taps>>theta>>mass
          >>k>>h>>H0>>p>>P>>d>>D>>lag>>c>>multiplier);
    }
    I error(const vector<Field>& X,const Row& times,int row,int center,const Bill& bill,V& adjust)const{
        I t=times[row],dt=times[row+1]-t,last=min(T,t+dt+lag);
        int stop=int(lower_bound(times.begin(),times.end(),last)-times.begin());
        I required=0;
        int end=2*center+int(above(W(R)*H0,Q))+2;
        for(int i=0;i<=end;i++){
            I left=2*(i-center)-1;
            I g=profile(t-lag+below(W(left)*(left<0?D:d)*T,W(2)*R*Q));
            Offset hi(H0,P,g,R,true),lo(h,p,g,R,false);
            array<I,6> pts{0,hi.u%A,hi.v%A,lo.u%A,lo.v%A,A};
            sort(pts.begin(),pts.end());
            I local=-100*H;
            for(int m=0;m<5;m++){
                I xl=pts[m],xr=pts[m+1];
                if(xl==xr)continue;
                I y=i*A+xl,z=i*A+xr;
                I bound[3]={},before[3]={};
                for(int j=row;j<=stop;j++){
                    I q[3]={};
                    X[j].pos.values(y,z,lo,R,q);
                    X[j].neg.values(y,z,hi,R,q);
                    for(int e=0;e<3;e++){
                        if(times[j]>last)
                            q[e]=before[e]+above(W(q[e]-before[e])*(last-times[j-1]),
                                             times[j]-times[j-1]);
                        bound[e]=max(bound[e],q[e]);
                        before[e]=q[e];
                    }
                }
                for(int e=0;e<3;e++){
                    I s=e==2?xr:xl,t2=e==0?xl:xr;
                    I needInc=above(W(dt)*bill(above(W(g)*g*bound[e],W(T)*T)),T);
                    I realInc=below(X[row+1].value(i,s,t2)-X[row].value(i,s,t2),W(2)*A*A*R);
                    local=max(local,needInc-realInc);
                }
            }
            required=max(required,local);
            if(i<=2*center)adjust[i]=double(local)/H/(double(dt)/T);
        }
        return required;
    }
    void run()const{
        bool large=mode=='D';
        double rate=large?1.56:1.45-.98/sqrt(l);
        Proposal gen(k,R,n,sig*.001,rate*(theta*.001),mass*.001);
        gen.dxL=double(d)/Q;
        gen.dxH=double(D)/Q;
        gen.ex=.85*lag/T;
        gen.k=pow(2./(double(h+H0)/Q)/(1+.5*(double(p+P)/Q)),2);
        if(large)gen.K=max(76,int(round(gen.k)));
        Bill bill(k,large,multiplier,gen);
        V start=gen.u;
        vector<V> correction(n,V(gen.z+1));
        for(int pass=1;pass<=passes;pass++){
            vector<Field> X;
            gen.u=start;
            X.emplace_back(gen);
            Row t{0};
            double now=0;
            for(int j=0;j<n;j++){
                gen.adjust=correction[j];
                double next=pow(double(j+1)/n,1.8);
                gen.forward(now,next);
                I u=rnd(next*T);
                need(u>t.back(),"unordered times");
                t.push_back(u);
                X.emplace_back(gen);
                now=next;
            }
            need(t.back()==T,"time endpoint");
            I errorSum=0;
            for(int j=0;j<n;j++){
                V local(gen.z+1);
                errorSum+=error(X,t,j,gen.J,bill,local);
                need(errorSum<=H,"residual range");
                if(pass==passes)continue;
                V v=local;
                for(int b=0;b<taps*taps;b++){
                    for(int i=1;i<gen.z;i++)v[i]=.25*(local[i-1]+2*local[i]+local[i+1]);
                    swap(local,v);
                }
                for(int i=0;i<=gen.z;i++)correction[j][i]+=.85*local[i];
            }
            I base=above(X.back().value(gen.J,A/2,A/2),W(2)*A*A*R);
            I gap=c-1024*(base+errorSum+bill.cost);
            // The auxiliary computation needs just one certified witness.
            if(W(gap)*20000>=W(47)*(I(1)<<46)){
                cout<<id<<" "<<mode<<" "<<l<<" "<<u<<" "<<a<<" "<<b<<" "
                    <<c<<" "<<base<<" "<<errorSum<<" "<<bill.cost<<" "
                    <<pass<<" "<<gap<<endl;
                return;
            }
            if(pass==passes)cerr<<id<<" gap "<<gap<<endl;
        }
        throw runtime_error("insufficient margin");
    }
};
}
int main(int argc,char** argv){
    int first=1,last=1000;
    if(argc==3){first=stoi(argv[1]);last=stoi(argv[2]);}
    alt::need((argc==1||argc==3)&&1<=first&&first<=last,"arguments");
    alt::Domain z{};
    int count=0;
    while(z.read()){
        alt::need(z.id==++count,"ordinal");
        if(z.id>=first&&z.id<=last)z.run();
    }
    alt::need(cin.eof()&&count>=first,"incomplete input");
}
