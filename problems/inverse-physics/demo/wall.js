"use strict";
// Single-current recovery. Voltages are labelled by physical arclength.
// No reference geometry enters this module. The internal angular grid is
// power-of-two, while the measurement count can be any integer >= 5.
function recoverWall(samples, cut) {
  const n=1024, tau=2*Math.PI, m=samples.length;
  const buf=()=>new Float64Array(n);
  if(m<5||!Number.isInteger(cut)||cut<1||2*cut>=m||!samples.every(Number.isFinite))
    throw new Error("Invalid voltage trace or band.");
  function fft(x,y,inverse=false){
    for(let a=1,b=0;a<n;a++){
      let k=n>>1;
      for(; b&k; k>>=1)b^=k;
      b^=k;
      if(a<b){
        const p=x[a],q=y[a]; x[a]=x[b]; y[a]=y[b]; x[b]=p; y[b]=q;
      }
    }
    for(let z=2;z<=n;z*=2){
      const phase=(inverse?tau:-tau)/z,co=Math.cos(phase),si=Math.sin(phase);
      for(let i=0;i<n;i+=z){
        let r=1,s=0;
        for(let j=i;j<i+z/2;j++){
          const k=j+z/2, p=x[k]*r-y[k]*s, q=x[k]*s+y[k]*r;
          x[k]=x[j]-p;y[k]=y[j]-q;x[j]+=p;y[j]+=q;
          const old=r; r=r*co-s*si; s=old*si+s*co;
        }
      }
    }
    if(inverse)for(let j=0;j<n;j++){x[j]/=n;y[j]/=n}
  }
  const theta=buf(),cos=buf(),sin=buf(),w=buf(),b=buf(),bi=buf();
  for(let j=0;j<n;j++){
    theta[j]=j*tau/n; cos[j]=Math.cos(theta[j]);sin[j]=Math.sin(theta[j]);
  }
  for(let j=1;j<=cut;j++){
    for(let k=0;k<m;k++){
      const v=samples[k]*n/m;
      b[j]+=v*Math.cos(tau*k*j/m); bi[j]-=v*Math.sin(tau*k*j/m);
    }
    b[n-j]=b[j];bi[n-j]=-bi[j];
  }
  fft(b,bi,true);
  for(let j=0;j<n;j++) b[j]+=sin[j];
  function at(t){
    const x=t*n/tau,i=Math.floor(x),u=x-i;
    const p=b[(i-1+n)%n], q=b[(i+n)%n], r=b[(i+1+n)%n], s=b[(i+2+n)%n];
    return q+.5*u*(r-p+u*(2*p-5*q+4*r-s+u*(-p+3*q-3*r+s)));
  }
  let iterations=0;
  for(;iterations<100;iterations++){
    const x=buf(),y=buf(),vx=buf(),vy=buf();
    for(let k=0;k<n;k++){
      const a=Math.cos(w[k])-1, v=Math.sin(w[k])-w[k];
      x[k]=at(theta[k]+w[k])-sin[k]*a-cos[k]*v;
      y[k]=cos[k]*a-sin[k]*v;
    }
    fft(x,y);
    for(let j=2;j<=Math.floor(n/3);j++){
      vx[n-j]=x[n-j+1];vy[n-j]=y[n-j+1];
    }
    fft(vx,vy,true);
    let diff=0;
    for(let k=0;k<n;k++){
      const inc=2*vx[k]-w[k];
      diff=Math.max(diff,Math.abs(inc));w[k]+=.85*inc;
    }
    if(diff<2e-11)break;
    if(!(diff<1.8)) throw new Error("Unstable lift.");
  }
  if(iterations>=100)throw new Error("Angle solve did not converge.");
  const x=w.slice(),y=buf();
  fft(x,y);
  for(let j=0;j<n;j++){
    const h=j<n/2?j:j-n,v=x[j];
    x[j]=-h*y[j]; y[j]=h*v;
  }
  fft(x,y,true);
  for(let j=0;j<n;j++){
    if(!(1+x[j]>.001)) throw new Error("Angle order lost.");
    x[j]=Math.log1p(x[j]); y[j]=0;
  }
  fft(x,y);
  for(let j=1;j<n;j++){
    const gain=j<n/2?2:0;
    x[j]*=gain; y[j]*=gain;
  }
  fft(x,y,true);
  for(let j=0;j<n;j++){
    const mod=Math.exp(x[j]);
    x[j]=mod*Math.cos(y[j]); y[j]=mod*Math.sin(y[j]);
    if(!(x[j]>0))throw new Error("Fold safeguard triggered.");
  }
  fft(x,y);
  const xx=buf(),yy=buf();
  let area=0;
  for(let j=0;j<n/2;j++){
    const d=j+1;
    xx[d]=x[j]/d; yy[d]=y[j]/d;
    area+=Math.PI*(x[j]**2+y[j]**2)/(n*n*d);
  }
  fft(xx,yy,true);
  const outline=[], count=256;
  const time=k=>tau*k/n+w[(k+n)%n];
  let i=-Math.floor(n/2),cx=0,cy=0;
  for(let j=0;j<count;j++){
    const t=tau*j/count;
    while(time(i+1)<t)i++;
    const a=(i+n)%n,z=(a+1)%n,k=(t-time(i))/(time(i+1)-time(i));
    const v=xx[a]*(1-k)+xx[z]*k,h=yy[a]*(1-k)+yy[z]*k;
    cx+=v/count; cy+=h/count; outline.push([v,h]);
  }
  return {area,iterations:iterations+1,outline:outline.map(([x,y])=>[x-cx,y-cy])};
}
