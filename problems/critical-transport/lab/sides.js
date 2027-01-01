function sides(){
 const {sk:k,sj:j,which,pair,show}=state
 const r=data.sides[k][j][pair],name=['Both left','Reversal','Between the points','Both right'][which]
 const small=v=>perc(v,v<.001?5:4)
 const colors=['A and B lie on the left.','A is on the right, B on the left.','A is on the left, B on the right.','A and B lie on the right.']
 header(3,'Can a polymer double back?','Follow the polymer from a to b. The two points are fixed. A reversal puts the upper point on the right of the curve and the lower one on its left.',name,'Before counting','Chance of this event','Why the points move together')
 html('controls',chips('sk','Mesh size k',[[4,4],[6,6],[8,8]])+chips('sj','End shift',[[-1,'−1'],[0,'0'],[1,'+1']])+opt('pair','Point spacing',[['primary','Interior pair'],['neighbors','Adjacent faces'],['edge','Near both edges']])+info(`${4*k-1} × ${4*k} · ${sep(4*k*(4*k-1))} sites`))
 html('layer',opt('which','Selected outcome',[[1,'Reversal'],[2,'Between the points'],[0,'Both left'],[3,'Both right']],true))
 html('forecast',metric('Independent sides',small(r.base[which]))+metric('Side correlation',fmt(r.corr,5),'Predicted by the random walk between the points')+large(small(r.guess[which]),'Two-point forecast'))
 const gap=100*(r.guess[which]-r.truth[which])
 verdict('Reveal the path sum',metric('Polymer probability',small(r.truth[which]))+metric('Measured correlation',fmt(r.real,5))+`<p>The prediction is <b>${fmt(Math.abs(gap),4)} points ${gap>0?'high':'low'}</b>.</p>`,show?`The four outcomes here are probabilities. A finer forecast combining them with eight region visits produces ${r.neg} negative weights out of 1,024.`:'The displayed path illustrates the chosen event. Its probability comes from summing all paths.')
 html('explanation','<p>The chance of passing to one side depends on a walk’s chance of exiting on that side. To combine two points we also need the walk’s expected number of visits to one from the other.</p>'+eq('both right = p q + ρ √[p(1−p) q(1−q)]')+'<p>Here p and q are the predicted one-point probabilities and ρ is their predicted correlation. Change the endpoint. The formula for ρ stays fixed.</p>')
 html('method',`<p>The predictions were published in Open Mathematics commit b173485 before the two-point count. The formula of Simmons and Cardy, proved for SLE by Beliaev and Johansson Viklund, is evaluated with a walk on complete triangular-lattice faces. The polymer uses critical honeycomb edge weights. A positive transfer records each crossing parity at the middle row. In each case the illustration is selected for the displayed outcome. Rare examples can be drawn by conditioning the seam state. No path sample enters the measured probabilities.</p><p>The uncut four-way comparison isolates the two walk observables. The joint experiment also uses the magnet to predict avoidance of every subset of the eight regions. Inclusion and exclusion then gives all 1,024 weights. No negative entries were clipped. See side_laws.csv and side_scores.csv.</p>`)
 html('caption',`<b>${colors[which]}</b> The dots mark the centers of two faces. Count crossings from each dot toward the top of the drawing. Odd means right.`)
 html('actions',key(sea,'One example')+key(rust,'A')+key(blue,'B')+`<span>${r.paths[which].length-1} steps</span>`)
 const {c,w,H,segment,dot,label,end}=surface()
 const nx=4*k-1,ny=4*k,S=Math.sqrt(3)/2
 const scale=Math.min((w-54)/(1.5*(ny-1)+.5),(H-60)/((nx-1)*S))
 const at=i=>[w/2+((Math.floor(i/nx)-(ny-1)/2)*1.5+(i%2?-.25:.25))*scale,H/2+(i%nx-(nx-1)/2)*S*scale]
 for(let i=0;i<nx*ny;i++){
   if(i%nx<nx-1)segment(...at(i),...at(i+1),'#cddad8',.9)
   if(i%2===0&&i<nx*(ny-1))segment(...at(i),...at(i+nx),'#cddad8',.9)
 }
 c.setLineDash([3,4]);segment(w/2,15,w/2,H-15,'#819594',1.25);c.setLineDash([])
 const path=r.paths[which]
 for(const [width,col] of [[Math.min(7,.54*scale),'#fff'],[Math.min(4.6,.32*scale),sea]])
   for(let p=1;p<path.length;p++)segment(...at(path[p-1]),...at(path[p]),col,width)
 end(...at(path[0]),'a',-1);end(...at(path.at(-1)),'b',1)
 r.x.forEach((x,i)=>{
    const X=w/2,Y=H/2+(x-(nx-1)/2)*S*scale,col=i?blue:rust
    const tx=X+(i?1:-1)*24,ty=Y+(i?1:-1)*13
    segment(X,Y,tx,ty,'#fff',3.3);segment(X,Y,tx,ty,col,1.25)
    dot(X,Y,Math.min(5,scale*.42),col,'white',1.1)
    dot(tx,ty,9,col,'white',1.2);label(tx,ty+.4,i?'B':'A','#fff',12)
 })
 drawing=null
}
