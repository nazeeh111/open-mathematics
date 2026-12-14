// Independent polynomial test. Only the real-valued proposal generator is shared.
#include "propose.hpp"
#include <stdexcept>
#include <cstdint>
using H = __int128;
using I = int64_t;
using R = vector<I>;
constexpr I S = 1LL<<36, T = 1LL<<30, A = 1LL<<19;
void need(bool ok){ if(!ok)throw runtime_error("independent check"); }
I ceilq(H x,I d){
    need(d>0 && x>=0);
    H q=(x+d-1)/d;need(q<(H(1)<<62));return I(q);
}
I logbound(I x){ // lower bound on -log(x/T)*2^54, T/2<=x<=T
    I D=1LL<<54;
    I q=I(H(D)*(T-x)/T),s=0,r=q;
    for(int i=1;i<50;i++){s+=r/i;r=I(H(r)*q/D);}
    return s;
}
I shift(I t,I k,I L){
    if(!t)return 0; // handle t=0 separately in test
    I a=t,d=0;while(2*a<T){a*=2;d+=logbound(T/2);}
    I q=(T-t)-I(H(t)*(d+logbound(a))/(1LL<<54));
    need(0<=q&&q<=T);
    I r=I(ceil(double(q)/T*L*A/sqrt(k)));
    H b=H(q)*L*A;
    while(H(r)*r*T*T*k<b*b)r++;
    need(0<=r&&r<=A*L);
    return r;
}
// E[(gamma/k-w/v)+] using relative weights, with a different normalization.
I pos(I k,I w,I v){
    need(v>0&&0<=w&&w<=12*v);
    I n=k*w,j0=n/v,K=max(k,j0+1100);
    constexpr I D=1LL<<57;
    H den=0,num=0;
    auto add=[&](I j,I z){
        den+=z;
        if(j<k)num+=H(k-j)*(z+K);
    };
    add(j0,D);
    I c=D;
    for(I j=j0;j>0;j--){
        c=I(H(c)*j*v/n);add(j-1,c);
    }
    c=D;
    for(I j=j0+1;j<=K;j++){
        c=I(H(c)*n/(j*v));add(j,c);
    }
    return I((num*S+den*k-1)/(den*k));
}
struct Price {
    R x,y;I fee;
    Price(Proposal& p,int k){
        R a(1),b(1);
        for(double q=1e-6;q<=102;q*=1.05){
            a.push_back(llround(S*q));b.push_back(llround(S*p.pen(q)));
        }
        int last=int(a.size())-1,i=0;
        H sum=0;
        x.push_back(0);y.push_back(0);
        while(i<last){
            int j=i+1;
            for(int l=i+2;l<=last;l++){
                if(H(b[l]-b[i])*(a[j]-a[i])<=H(b[j]-b[i])*(a[l]-a[i]))j=l;
            }
            need(0<a[j]-a[i]&&a[j]<=256*S&&b[j]>=b[i]&&b[j]<=1024*S);
            sum+=H(a[j]-a[i])*pos(k,b[j]-b[i],a[j]-a[i]);
            x.push_back(a[j]);y.push_back(b[j]);i=j;
        }
        fee=ceilq(sum,S);
    }
    I bound(I q)const{
        if(q<=0)return 0;
        need(q<=x.back());
        int j=int(lower_bound(x.begin(),x.end(),q)-x.begin());
        return ceilq(H(y[j])*(q-x[j-1])+H(y[j-1])*(x[j]-q),x[j]-x[j-1]);
    }
};
R knots(Proposal& p){
    V v=p.u;p.convex(v);
    R a(p.z+2);
    a[0]=max(0LL,llround(v[0]*S*p.M));I d=0;
    for(int j=1;j<=p.z;j++){
        d=clamp<I>(llround((v[j]-v[j-1])*S*p.M),d,S);
        a[j]=a[j-1]+d;
    }
    a.back()=a[p.z]+S;
    I offset=max<I>(0,p.J*S-a[p.z]);
    for(auto& x:a)x+=offset;
    need(0<=a[0]&&a[p.z]>=p.J*S&&a.back()<5000*S);
    d=0;
    for(int j=1;j<=p.z+1;j++){
       need(d<=a[j]-a[j-1]&&a[j]-a[j-1]<=S);
       d=a[j]-a[j-1];
    }
    need(d==S);
    return a;
}
struct Sample {
    H v,d;
    Sample(const R& row,int i,I z){
        I l=row[max(0,i-1)],m=row[max(0,i)],r=row[i<0?0:i+1],b=A-z;
        v=H(l+m)*b*b+H(4*m)*b*z+H(m+r)*z*z;
        d=H(2)*(H(m-l)*b+H(r-m)*z);
    }
};
I test(const R& v,const R& w,I time,I dt,int m,int k,int lo,int hi,const Price& P){
    I a=shift(time,k,m);
    if(!time){
        I h=I(ceil(double(m)*A/sqrt(k)));
        while(H(h)*h*k<H(m)*m*A*A)h++;
        a=h;
    }
    // Work on doubled coordinates, so every relevant midpoint is integral.
    a+=a%2;
    I b=a%A,out=0,units=2*m*A*A,den=16LL*lo*lo;
    for(int i=0;i<=int(w.size())-2;i++)for(int part=0;part<2;part++){
        I start=part?b:0,end=part?A:b;
        if(start==end)continue;
        H change[3],loss[2][3];
        for(int j=0;j<=2;j++){
            I u=(start*(2-j)+end*j)/2,y=u-b+(part?0:A);
            int id=i-int(a/A)-(part?0:1);
            Sample old(v,i,u),now(w,i,u);
            change[j]=now.v-old.v;
            loss[0][j]=Sample(v,id,y).v-old.v+a*old.d;
            loss[1][j]=Sample(w,id,y).v-now.v+a*now.d;
        }
        auto recover=[](H *r){r[1]=2*r[1]-(r[0]+r[2])/2;};
        recover(change);recover(loss[0]);recover(loss[1]);
        for(int j=0;j<3;j++){
            H q=max<H>(0,max(loss[0][j],loss[1][j]));
            I x=ceilq(k*q,units);
            x+=ceilq(H(x)*(hi-lo)*(hi-lo),den);
            I bill=ceilq(H(dt)*P.bound(x),T);
            H gap=H(bill)*units-change[j];
            if(gap>0)out=max(out,ceilq(gap,units));
        }
    }
    return out;
}
int main(){
    int l,h,m,n,u,next=5;
    while(cin>>l>>h>>m>>n>>u){
        need(l==next&&h>=l&&h<=4095&&h*2<=3*l&&m>=100&&m<=250&&n>=500&&n<=1600);
        next=h+1;
        Proposal p(l,m,n,u*.001,1.45-.98/sqrt(l),.055);
        need(p.J>=m&&p.J<=2*m&&p.z==2*p.J);
        Price fee(p,l);
        I total=0,t=0;
        R v=knots(p);
        for(int j=1;j<=n;j++){
            double a=pow(double(j-1)/n,1.8),b=pow(double(j)/n,1.8);
            p.forward(a,b);
            R w=knots(p);
            I t1=llround(b*T);need(t<t1&&t1<=T);
            I e=test(v,w,t,t1-t,m,l,l,h,fee);
            if(h!=l)e=max(e,test(v,w,t,t1-t,m,h,l,h,fee));
            need(e<=S&&total+e<=S);total+=e;
            swap(v,w);t=t1;
        }
        need(t==T);
        I value=ceilq(Sample(v,p.J,A/2).v,2*m*A*A);
        cout<<l<<" "<<h<<" "<<m<<" "<<n<<" "<<value<<" "<<total<<" "<<fee.fee
            <<" "<<value+total+fee.fee<<endl;
    }
    need(next==4096);
}
