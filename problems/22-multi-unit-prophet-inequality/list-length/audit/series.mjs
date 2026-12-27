// Independent directed fixed-point replay. All real endpoints are
// integers in units 10^-22, with a separate power series evaluation.
const S=10n**22n;
function down(a,b) {
    if (a<0n || b<=0n) throw Error("negative quotient");
    return a/b;
}
const up=(a,b)=>down(a+b-1n,b);
const product=(x,y)=>down(x*y,S);
const more=(x,y)=>up(x*y,S);
const ratio=(x,y)=>down(x*S,y);
const high=(x,y)=>up(x*S,y);
const square=x=>more(x,x), lowSquare=x=>product(x,x);
const pairs=new Map();

function inverse(x) {
    if (x<0n || x>16n*S) throw Error("argument");
    if (pairs.has(x)) return pairs.get(x);
    let lo=S,hi=S,p=S,q=S;
    for (let i=1n;i<=80n;i++) {
        p=down(x*p,i*S);
        q=up(x*q,i*S);
        lo+=p;
        hi+=q;
    }
    // Terms after degree 80 have consecutive ratio at most 16/81.
    hi+=up(q*16n,65n);
    const iv=[ratio(S,hi),high(S,lo)];
    pairs.set(x,iv);
    return iv;
}
const expLo=x=>inverse(x)[0], expHi=x=>inverse(x)[1];

function check(g,G,d,B,X,A,Y,F) {
    if (A+F+3n*B>S || X<Y || Y<1n) throw Error("blocks");
    function block(m,a) {
        const z=m*G, w=m*g, r=more(z,B), t=S-r;
        if (t<=0n) throw Error("unit interval");
        const low=w+product(lowSquare(w),d)/2n;
        const highArg=z+high(more(square(z),B),2n*t);
        const f=(a===0n)?S:S+high(square(r),8n*product(lowSquare(t),t));
        return [expHi(low),expLo(more(a,highArg)),more(expHi(product(a,low)),f)];
    }
    const [x,p,P]=block(X,A),[y,q,R]=block(Y,F);
    const U=G+high(more(square(G),B),2n*(S-more(G,B)));
    const T=expLo(U),W=expHi(g+product(lowSquare(g),d)/2n);
    const J=product(product(p,q),expLo(more(U,S-A-F)));
    const a=up(S-p,X),b=up(more(P,S-q),Y);
    const loss=J-more(P,more(R,W))-more(a,x)-more(b,y);
    const mass=more(P,R)-J+a+b;
    const trial=ratio(loss,mass);

    const exH=h=>expHi(h-up(more(square(h),B),2n));
    const bottom=S-more(S+g,exH(g));
    if (bottom<=0n || more(B,S+G)>=S) throw Error("denominator");
    const T0=high(S-product(g,d)-T,bottom);
    const C=high(G,S+product(G,d))-S+exH(G);
    const H=up(more(T0,more(G,B)),2n);
    const c=ratio(S-2n*B,S+more(G,B));
    if (c<S/2n || C<=0n) throw Error("rank tail");
    const TC=more(T0,C);
    let cost=8n*more(high(TC,g),expHi(8n*S))+64n*more(H,expHi(8n*c));
    for (let j=1n; j*g<8n*S; j++) {
        const a=j*g, z=j*G;
        const first=(j*TC<=S)?0n:more(j*TC-S,expHi(a+product(lowSquare(a),d)/2n));
        const next=first+more(more(H,square(z)),expHi(product(c,a)));
        if (next>cost) cost=next;
    }
    if (trial<=cost) throw Error("failed rectangle at "+[g,G,d,B].join(" "));
    return down((trial-cost)*1000000n,S);
}

let count=0, old=250n;
for (const [last,width,parts] of [[400n,1n,3n],[800n,2n,2n],[1600n,4n,2n],
        [2000n,5n,2n],[2200n,4n,4n],[2400n,2n,7n],[3200n,2n,10n]]) {
    if ((last-old)%width!==0n) throw Error("partition");
    let minimum=S;
    for (let j=0n;j<parts;j++) {
        const d=down(j*S,96n*parts), B=up((j+1n)*S,96n*parts);
        for (let i=old; i<last; i+=width) {
            const g=S*i/2000n, G=S*(i+width)/2000n;
            const args=(last<=1600n)?[(3n*S/2n+ratio(4n*S,g+G))/S,47n*S/100n,1n,0n]:
                (last<=2400n)?[4n,23n*S/100n,2n,32n*S/100n]:[3n,19n*S/100n,2n,26n*S/100n];
            const margin=check(g,G,d,B,...args);
            if (margin<minimum) minimum=margin;
            count++;
        }
    }
    console.log([old,last,width,parts,minimum].join(" "));
    old=last;
}
console.log('Rational boxes',count);
