// The two finite quotas. Enclose the stopped moment on an interval of 1/N.
// Uses only operations from exact.hpp. Included by tilt.cpp in the same namespace.
I reduction(int k) {
    return k==1?lo(82,10000):k==2?lo(85,100000):0;
}
I exprel(I r){
    // Upper bound on (exp(r)-1)/r.
    need(0<=r&&r<=3*S,"exprel argument");
    I v=2*S;
    for(int n=20;n>=2;n--)v=S+ceilq(up(r,v),n);
    return v;
}
I logrel(I r){
    // Lower bound on -log(1-r)/r.
    need(0<=r&&r<S,"log argument");
    I v=S,total=S;
    for(int n=2;n<=45;n++){
        v=dn(v,r);
        total+=v/n;
    }
    return total;
}
bool rare(int l,bool slots,I x,I X){
    // The small quota l is k if slots, M otherwise.
    I omega=l*x,Omega=l*X;
    I rl=sqrtDown(l*(S-Omega)),ru=sqrtUp(l*(S-omega));
    I u=rl/l,U=ceilq(ru,l),v=dn(x,low(l*S,ru)),V=up(X,high(l*S,rl));
    I d=slots?v:u,D=slots?V:U,e=slots?u:v,E=slots?U:V;
    I h=d+e,H=D+E;
    I x0=lo(27,10)+e/2-ceilq(3*D,10), y0=lo(27,10)-squareUp(E)-ceilq(65*D,100);
    I x1=hi(27,10)+ceilq(E,2)-3*d/10, y1=hi(27,10)-squareDn(e)-65*d/100;
    I s=dn(h,x0),sU=up(H,x1),ex=expAbove(dn(h,y0));
    I A=(squareDn(d)+dn(d,e)+squareDn(e))/12
        -ceilq(up(cubeUp(H),cubeUp(D)+cubeUp(E)),120);
    I B=S/2-A;
    I c=target(d,e,E)-(slots?reduction(l):0);
    I rhs=expBelow(B+up(x1+y1-dn(e,B),c));
    // Contribution from having spent the more numerous outcome first.
    I p=slots?Omega+up(S-Omega,ex):expAbove(dn(S-Omega,s));
    I power=expAbove(dn(l*(S-Omega),logrel(omega)));
    I term=S,total=0;
    for(int j=0;j<l;j++){
        total=up(p,total+term);
        term=ceilq(up(term,l*(S-(l-j)*x)),j+1);
    }
    I shortSide=up(power,total);
    // The l-th occurrence of the less numerous outcome comes first.
    I lead=S;
    for(int i=1;i<=l;i++)lead=ceilq(up(lead,l*(S-i*x)),i);
    I arg;
    if(slots){
        // z=(1-omega) exp(omega s). Need z>=1.
        if(dn(S-Omega,s)<S&&dn(dn(S-Omega,s),S+dn(omega,s)/2)<S)return false;
        arg=l*(up(up(S-omega,sU),exprel(up(Omega,sU)))-S);
        lead=up(lead,expAbove(dn(l*(S-Omega),s)));
    }else{
        arg=high(l*ex,S-Omega);
        lead=up(lead,up(S-dn(omega,S-ex),expAbove(dn(l*(S-(l+1)*X),logrel(omega)))));
    }
    if(arg>10*S)return false;
    term=S;total=S;
    for(int i=1;i<=40;i++){
        term=up(term,up(arg,max(I(0),S-(l+i)*x)));
        if(slots)term=ceilq(W(term)*(l+i-1),i*(l+i));
        else term=ceilq(term,l+i);
        total+=term;
    }
    // Every next ratio is at most 10/41.
    I moment=shortSide+up(lead,total+term);
    return moment<rhs;
}
I endpoints=0,missing=0;
void rareVisit(int l,bool slots,I a,I b,int depth){
    if(a>0&&S/a<ceilq(S,b)){++missing;return;}
    if(depth>=4&&rare(l,slots,a,b)){endpoints++;return;}
    if(depth>=28){
        std::cerr<<"thin box "<<l<<" "<<slots<<" "<<show(a)<<" "<<show(b)<<"\n";
        need(false,"thin split");
    }
    I c=(a+b)/2;
    rareVisit(l,slots,a,c,depth+1);
    rareVisit(l,slots,c,b,depth+1);
}
