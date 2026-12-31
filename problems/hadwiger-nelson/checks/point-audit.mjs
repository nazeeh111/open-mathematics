// Independent replay of points.md, adapted from a separate numerical review.
// Locate minimizers by derivative sign. Use squared inequalities for the
// angle choices. The two checkers share the data and mathematical premises.
import {readFileSync} from "node:fs";
import assert from "node:assert/strict";
const read = name => readFileSync(new URL(name,import.meta.url),"utf8");
const report = JSON.parse(read("points.json"));
const knots = JSON.parse(read("points.py").match(/HOLE = (\[[^\]]+\])/s)[1]);
const ceil = (x,d) => (x+d-1n)/d;
const min = (a,b) => a<b?a:b, max = (a,b) => a>b?a:b, pos = a => max(0n,a);
function exactRoot(n) {
  // The floating value only starts the search.
  let z=BigInt(Math.floor(Math.sqrt(Number(n))));
  while (z*z > n) --z;
  while ((z+1n)**2n <= n) ++z;
  return z;
}
function directions() {
  const U=10**12, W=923111560246, N=50000, dt=U/N;
  const Q=[], R=[], h=[], U2=BigInt(U)**2n;
  for (let j=0;j<=29000;j++) {
    const z=exactRoot(U2-BigInt(j*dt)**2n);
    Q[j]=Number(z);
    R[j]=Number(ceil(U2,z))+200000000;
    const k=Math.floor(j/27), s=j%27;
    h[j]=k>=17?0:Math.floor(((27-s)*knots[k]+s*knots[k+1])/27);
  }
  const sums=Array(51).fill(0n);
  let breaks=0, slack=Infinity;
  for (let row=0;row<=1250;row++) {
    const y=5*row, u=25000-y, v=12500+y, l=12500-y;
    const rho=Math.floor((Q[u]+2*W-Q[v])/2);
    const lo=Math.max(867e9,rho-8e9), hi=Math.min(979e9,rho+8e9);
    assert(lo<hi && 2*W-lo<980e9 && 2*W-hi>866.1e9);
    const events=[], cs=[0n,0n,0n,0n];
    function add([x,a,b],s) {
      cs[0]+=s*a; cs[1]+=s*b; cs[2]+=s*a*x; cs[3]+=s*b*x;
    }
    for (let j=0;j<=4000;j++) {
      const mult=(j===0||j===4000)?1:2;
      function term(index,sign,a,dir) {
        const x=a+sign*(h[j]-3002), height=sign>0?hi-x:x-lo;
        if (j===4000) slack=Math.min(slack,-height);
        if (height<=0) return;
        const z=[BigInt(x),BigInt(mult*R[index]),BigInt(dir*mult*U)];
        if (sign<0) add(z,-1n);
        if (x<=lo) add(z,1n);
        else if (x<hi) events.push(z);
      }
      term(u-j,1,Q[u-j],-1);
      term(v-j,-1,2*W-Q[v-j],1);
      term(l-j,-1,2*W-Q[l-j],1);
      term(v+j,1,2*W-Q[v+j],1);
      term(u+j,-1,Q[u+j],-1);
    }
    breaks+=events.length;
    events.sort((a,b)=>Number(a[0]-b[0]));
    const pref=[cs.slice()];
    for (const event of events) { add(event,1n); pref.push(cs.slice()); }
    for (let ii=0;ii<=50;ii++) {
      const i=BigInt(ii-25);
      let left=0,right=pref.length;
      while (left<right) {
        const mid=(left+right)>>1, p=pref[mid];
        if (100n*p[0]+i*p[1]>=0n) right=mid;
        else left=mid+1;
      }
      const r=left===0?BigInt(lo):left===pref.length?BigInt(hi):events[left-1][0];
      const p=pref[Math.min(left,pref.length-1)];
      const val=100n*(p[0]*r-p[2])+i*(p[1]*r-p[3]);
      assert(val>=0n);
      sums[ii]+=val*((row===0||row===1250)?1n:2n);
    }
  }
  const den=BigInt(2*10000*2*50000*100)*U2;
  const costs=Array.from({length:26},(_,j)=>
    ceil((sums[25-j]+sums[25+j])*2n*10n**35n,den*BigInt(W)*314159n));
  assert.deepEqual(costs.map(Number),report.angle_costs);
  assert(slack>0);
  return {slack,breaks,costs};
}

const U=10n**12n,W=923111560246n,N=11160n,H=540000000n,S=10n**18n;
function forest() {
  const knot=knots.map(BigInt);
  const grid=Array.from({length:35},(_,k)=>BigInt(k-17)*H);
  function width(y) {
    if (y<0n) y=-y;
    const i=Number(y/H);
    if (i>=17) return 0n;
    return knot[i]-ceil((knot[i]-knot[i+1])*(y%H),H);
  }
  function common(x,y) {
    const ts=grid.concat(grid.map(t=>t+y))
      .filter(t=>t<=17n*H && t>=y-17n*H).sort((a,b)=>Number(a-b));
    let sum=0n,p,t0;
    for (const t of ts) {
      const a=width(t), b=width(t-y), c=min(2n*min(a,b),a+b-x);
      if (t0!==undefined) {
        sum+=c===p?(t-t0)*2n*pos(c):(t-t0)*(pos(c)**2n-pos(p)**2n)/(c-p);
      }
      t0=t; p=c;
    }
    return sum*S/(2n*W*U);
  }
  const q=ceil(2n*H*(2n*knot.reduce((a,b)=>a+b)-knot[0])*S,U*W);
  const h=7300000000n,g=[];
  for (let j=1n;j<=16384n;j++)
    g.push(min(g.at(-1)??S,common(ceil(h*j,16384n),ceil(h*h*j*j,2n*U*16384n**2n))));
  const gs=g.reduce((a,b)=>a+b),B0=2n*h*gs*113n/(355n*U*16384n),short=[];
  for (const [d,cap] of [[5300000000n,26100000000000n],[7348000000n,7200000000000n]]) {
    let total=0n;
    const p=8192n;
    for (let j=1n;j<=p;j++) {
      const t=j-1n, x=ceil(d*(p*p-t*t),p*p+t*t), y=ceil(2n*d*j*p,p*p+j*j);
      total+=min(cap,common(x,y))*2n*p/(p*p+j*j);
    }
    short.push([Number(2n*total*113n/355n),Number(1000n*g.reduce((a,b)=>a+pos(b-cap),0n)/gs)]);
  }
  assert.deepEqual({blank:Number(q),unit:Number(B0),short},report.forest);
  assert(B0>=112500000000n && short[0][0]>=15970000000000 && short[0][1]>=340);
  assert(short[1][0]>=3030000000000 && short[1][1]>=750);
  return q;
}
function verify(costs,q) {
  const B=112500000000n,C=15970000000000n,E=3030000000000n;
  let count=0,top=-1n,worst,edgeUpper;
  for (let m=315529n;;m+=24n) {
    const Vn=N*(N*(N-1n)-840n*(m-22n*N+253n)+m)-2n*m*m;
    if (Vn<0n) break;
    assert(Vn*2n<N**3n);
    const M=m+23n;
    edgeUpper=Number(M);
    for (let j=0n;j<64n;j++) {
      const a=Vn*(j+1n),d=64n*N**3n,Hn=Vn*(64n-j),Hd=64n*N;
      let idx=25n;
      const p=N*Hn*a*(d-a),b=4n*m*m*Hd;
      for (;idx>0n;idx--) {
        const rem=(25n-idx)*d-50n*a;
        if (rem>=0n && rem*rem*b>=2500n*p) break;
      }
      const eta=ceil(a*S,d)+exactRoot(ceil(S*S*p,b*d*d))+1n;
      assert.equal(idx,pos((25n*S-50n*eta)/S));
      function penalty(z,Y) {
        const denom=Y*N*1000n-2n*M*B*z;
        assert(denom>0n);
        return ceil(B**2n*z*z*N*Hn,2n*1000n*denom*Hd);
      }
      const price=min(M*B,max(penalty(830n,C),penalty(125n,E-13n*B)));
      assert(costs[Number(idx)]>B);
      const bound=N*q+M*(costs[Number(idx)]-B)+price;
      if (bound>top) {top=bound; worst=[m,M,j,idx].map(Number);}
      count++;
    }
  }
  assert.equal(count,report.boxes);
  assert.equal(edgeUpper,report.edge_upper);
  assert.equal(String(top),read("points.json").match(/"maximum":\s*(\d+)/)[1]);
  assert.deepEqual(worst,report.box);
  assert(top<S);
  return {count,top:String(top),worst,edgeUpper};
}
const {slack,breaks,costs}=directions();
console.log(JSON.stringify({slack,breaks,angles:costs.length,...verify(costs,forest())}));
