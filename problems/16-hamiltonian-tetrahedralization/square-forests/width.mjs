// Independent check by increasing width. Input is the printed output
// of small_check.py. The primary C++ program takes no data from here.
import { readFileSync } from 'node:fs'
const rows=readFileSync(process.argv[2]??'small_check.log','utf8').split(/\r?\n/)
const data=rows.filter(t=>/^\d+ /.test(t)).map(t=>t.trim().split(/\s+/))
if(data.map(x=>x.length).join()!=='11,26,16')throw Error('missing strip inputs')
function audit(data,policy=0,send=console.log) {
  // Generate cyclic matchings recursively, by the partner of the first point.
  function words(s) {
    if(!s.length) return ['']
    const out=words(s.slice(1))
    for(let j=1;j<s.length;j++)for(let p of words(s.slice(1,j)))for(let q of words(s.slice(j+1))) out.push(s[0]+s[j]+p+q)
    return out
  }
  const cyclic=Array.from({length:8},(_,k)=>words('0123456'.slice(0,k)).sort())
  const bit=cyclic[7].map((_,i)=>1n<<BigInt(i))
  const full=cyclic.map(w=>bit[w.length]===undefined?(1n<<BigInt(w.length))-2n:bit[w.length]-2n)
  const unpacked=new Map()
  function unpack(m) {
    let out=unpacked.get(m); if(out)return out
    out=[]
    let v=m
    for(let j=0;v;j++,v>>=1n)if(v&1n)out.push(j)
    unpacked.set(m,out)
    return out
  }
  const [T,Q,F]=full.slice(3,6),I=3n, z=1n
  const kernels=new Map()
  function kernel(out,x,y,fixed=[]) {
    const key=[out,x,y,...fixed.map(([s,t])=>s+'-'+String(t))].join('/')
    if(kernels.has(key))return kernels.get(key)
    // Two occurrences of an internal side must agree on crossing it.
    // Only keep the two ends of each partial path.
    const list=[[x,null],[y,null],...fixed], n=out.length
    let names=[...new Set(out+list.map(([s])=>s).join(''))].join('')
    let seen=0, occ=Array(names.length).fill(0)
    const parts=list.map(([s,t])=>{
      const v=[...s].map(c=>names.indexOf(c)), mask=v.reduce((m,i)=>m|(1<<i),0)
      const overlap=seen&mask; seen|=mask
      for(const i of v)occ[i]++
      const ids=t==null?cyclic[s.length].map((_,i)=>i):unpack(t)
      let by=new Map()
      for (const i of ids) {
        const ends=[...cyclic[s.length][i]].map(j=>v[+j])
        const used=ends.reduce((m,j)=>m|(1<<j),0)
        if(!by.has(used&overlap))by.set(used&overlap,[])
        by.get(used&overlap).push({ends,used,i})
      }
      return {by,overlap}
    })
    if(names.length>30||occ.some((v,i)=>v!==(i<n?1:2)))throw Error('incidence '+key)
    const table=cyclic[x.length].map(()=>cyclic[y.length].map(()=>0n))
    const values=new Map(cyclic[n].map((w,i)=>[w,bit[i]]))
    const blank=Array(names.length).fill(-1)
    function walk(pos,mate,used,a,b) {
      if(pos===parts.length) {
        let w=''
        for(let k=0;k<n;k++)if(mate[k]>k)w+=String(k)+String(mate[k])
        const m=values.get(w)
        if(m==null)throw Error('crossed '+key+' '+w)
        table[a][b]|=m
        return
      }
      const {overlap,by}=parts[pos]
      step: for(const {ends,used:sel,i} of by.get(overlap&used)??[]) {
        const m=mate.slice()
        for(let k=0;k<ends.length;k+=2) {
          let u=ends[k],v=ends[k+1]
          if(m[u]===v)continue step
          let p=m[u]<0?u:m[u],q=m[v]<0?v:m[v]
          m[u]=m[v]=-1; m[p]=q;m[q]=p
        }
        walk(pos+1,m,used^sel,pos===0?i:a,pos===1?i:b)
      }
    }
    walk(0,blank,0,0,0)
    // Accumulate one factor, then process individual words of the other.
    const cache=new Map()
    function column(y) {
      let result=cache.get(y)
      if(!result) {
        result=table.map(row=>unpack(y).reduce((v,j)=>v|row[j],0n))
        cache.set(y,result)
      }
      return result
    }
    function product(a,b) {
      let result=0n
      const vec=column(b)
      for(const i of unpack(a))result|=vec[i]
      return result
    }
    function each(A,B,f) {
      for(const b of B) {
        const vec=column(b).map(Number)
        for(const a of A) {
          let v=0
          for(const i of unpack(a)) {
            v|=vec[i];if(v===2097150)break
          }
          f(v)
        }
      }
    }
    const api={product,each}
    kernels.set(key,api)
    return api
  }
  function small(out,...parts) { return kernel(out,'','',parts).product(z,z) }
  const J=small('ABCD',['ADz',T],['BCz',T])
  const [triple,four,child]=data.map(row=>row.map(BigInt))
  function subtract(lost) {
    return lost.reduce((m,s)=>m&~bit[cyclic[5].indexOf(s)],F)
  }
  const Y=[ [T],[Q],[subtract(['02','03','1234','14']),subtract(['0134','02','13','24'])] ]
  const singles=cyclic[5].filter(w=>w.length===2)
  function misses(v) {
    return cyclic[5].slice(1).filter((_,k)=>!(v&(2<<k)))
  }
  function accepted(lost) {
    for (let i=0;i<5;i++) {
      let rest=[0,1,2,3,4].filter(j=>j!==i)
      let missing=rest.map(j=>lost.includes([i,j].sort().join('')))
      if(missing.some((v,j)=>v&&missing[(j+1)%4]))return false
    }
    return lost.every(w=>w.length===2)
  }
  function disjoint(loss) { return new Set(loss.join('')).size===loss.length*2 }
  const all=[]
  for(let s=0;s<1024;s++) {
    const v=singles.filter((_,i)=>(1<<i)&s)
    if(!accepted(v))continue
    if(policy==1&&!disjoint(v))continue
    if(policy==2&&v.length>2)continue
    if(policy==3&&v.length>1)continue
    if(policy==4&&v.length>0)continue
    all.push(subtract(v))
  }
  const low=a=>a.filter(x=>!a.some(y=>x!==y&&(x&y)===y))
  Y[2].push(...low(all))
  const tally={}
  function observer(name) {
    let q=tally[name]={count:0,fail:0,hist:{},types:{}}
    return v=>{
      q.count++
      if(v===2097150)return
      let fail=misses(v),flag=fail.length
      q.hist[flag]=(q.hist[flag]??0)+1
      if(!accepted(fail))q.fail++
      let label=fail.join(' ')
      q.types[label]=(q.types[label]??0)+1
    }
  }

  const seq='ABCDEFG', edge=(v,u,c,e)=>c?[v+u+e,T]:[v+u,I]
  function grow(d,m,square) {
    const ext=seq.slice(0,4+d)
    const extra=square?[['uBCv',Q]]:[['uBk',T],['kCv',T]]
    return kernel(ext,'AuvD'+ext.slice(4),'',extra).product(m,z)
  }
  function append(a,b,flag) {
    const out=seq.slice(0,a.d+b.d+flag+4)
    const r=kernel(out,'ABxy'+out.slice(4+b.d+flag),'zxCD'+out.slice(4,4+b.d),[edge('y','z',flag,out[4+b.d])])
    return {d:out.length-4, w:Math.min(5,a.w+b.w), s:a.s+b.s, m:r.product(a.m,b.m)}
  }
  function end(s) {
    return s[0]==='S'?1:s[0]==='J'?s.startsWith('JJ')?3:2:0
  }
  const rev=s=>[...s].reverse().join('')
  function key(o) {return ''+o.d+o.w+end(o.s)+end(rev(o.s))}
  function add(row,m) {
    if(!m||m&1n)throw Error('bad mask')
    if(row.some(t=>(m&t)===t))return false
    for(let i=row.length-1;i>=0;i--)if((m&row[i])===m)row.splice(i,1)
    row.push(m);return true
  }
  const plain={d:0,w:1,s:'J',m:J}, virtual={d:0,w:2,s:'S',m:Q}
  const zero=[plain,virtual]
  const blocks=[zero],prefix=[zero],U=[[],[],[]],B=[[],[],[]]
  for(const m of triple) add(U[2],m)
  // Weight matters up to five. A prefix of a prescribed width d
  // either comes from smaller-width parts, or has exactly one
  // positive-width letter of width d, with a possible zero-width
  // letter at each end. This orders growth by width, without a
  // global saturation queue.
  for(let d=1;d<=3;d++) {
    const rows=new Map(), ordinary=[]
    function include(o) {
      if(o.d!==d||o.s.includes('JJJ'))return
      const k=key(o)
      if(!rows.has(k))rows.set(k,[])
      let row=rows.get(k)
      if(row.some(y=>(y.m&o.m)===y.m))return
      rows.set(k,row.filter(y=>(y.m&o.m)!==o.m).concat(o))
    }
    function process(o) {
      include(o)
      if(end(rev(o.s))===0) for(const t of zero) include(append(o,t,0))
    }
    function single(o) {
      process(o)
      for(const t of zero) process(append(t,o,0))
    }
    for(let a=0;a<d;a++)for(let b=0;b<d;b++) {
      const flag=d-a-b
      if(flag<0||flag>1)continue
      for(const A of prefix[a])for(const Z of blocks[b]) {
        if((!flag&&end(rev(A.s))&&end(Z.s))||(A.s+Z.s).includes('JJJ'))continue
        process(append(A,Z,flag))
      }
    }
    if(d<=2) {
      blocks[d]=[]
      const ext=seq.slice(0,d+4)
      for(const t of Y[d]) {
        const m=kernel(ext,'AuD'+ext.slice(4),'',[['uBC',T]]).product(t,z)
        const o={d,w:1,s:'Y',m}
        blocks[d].push(o);single(o)
      }
      // A virtual blue child takes a square with two upper sectors,
      // or the two bottom contacts of an ordinary strip.
      for(let u=0;u<=d;u++)for(let v=0;v<=d;v++) {
        let f=d-u-v
        if(f<0||f>1||(!u&&!v&&!f))continue
        let op=kernel(ext,'Agy'+ext.slice(4+v+f),'xhD'+ext.slice(4,4+v),[edge('y','x',f,ext[4+v]),['ghCB',Q]])
        for(let m of Y[u])for(let n of Y[v]) add(B[d],op.product(m,n))
      }
      if(d==2) {
        for(let x of child)add(B[d],x)
        for(let x of triple)add(B[d],grow(d,x,true))
      }
      const included=new Set(),wrapped=new Set()
      for(let rep=0; ;rep++) {
        if(rep>30) throw Error('closure')
        for(let m of B[d]) if(!included.has(m)) {
          included.add(m)
          single({d,w:2,s:'K',m})
        }
        let changed=false
        for(const row of rows.values())for(const x of row)if(x.w>=3&&!wrapped.has(x.m)) {
          wrapped.add(x.m);add(ordinary,x.m);add(U[d],x.m)
          changed=add(B[d],grow(d,x.m,false))||changed
          changed=add(B[d],grow(d,x.m,true))||changed
        }
        if(!changed)break
      }
      blocks[d].push(...B[d].map(m=>({d,w:2,s:'K',m})))
    }
    prefix[d]=Array.from(rows.values()).flat()
    send([d,rows.size,prefix[d].length,ordinary.length,U[d]?.length,B[d]?.length])
  }

  function ring(a,b,f,g) {
    if(a+b+f+g!==5)throw Error('not a pentagon')
    const label=seq.slice(0,5)
    return kernel(label,'pvwr'+rev(label.slice(0,a)),'swvt'+rev(label.slice(a+f,a+b+f)),[edge('r','s',f,label[a]),edge('t','p',g,'E')])
  }
  const classes=new Map()
  for(const o of prefix.flat()) {
    let k=key(o)
    if(!classes.has(k))classes.set(k,{...o,tables:[]})
    classes.get(k).tables.push(o.m)
  }
  const objects=[...classes.values()]
  const o=observer('ordinary'),r3=observer('three'),r4=observer('four')
  function ok(s,t,f) {
    return f>=0&&f<=1&&(f||!(end(rev(s))&&end(t)))&&!(s+t).includes('JJJ')
  }
  for(const a of objects)for(const b of objects) {
    const f=2-a.d,g=3-b.d
    if(a.w+b.w<5||!ok(a.s,b.s,f)||!ok(b.s,a.s,g))continue
    ring(a.d,b.d,f,g).each(a.tables,b.tables,o)
  }
  for(const a of objects)for(let n of [3,4]) {
    if(n+a.w<5)continue
    if(n===3&&(a.s.startsWith('J')||a.s.endsWith('J')))continue
    if(a.d===0&&a.w===1)continue
    for(let f=0;f<=1;f++){
      let g=6-n-a.d-f
      if(g<0||g>1||(!f&&end(a.s))||(!g&&end(rev(a.s))))continue
      ring(n-1,a.d,f,g).each(n===3?triple:four,a.tables,v=>{if(v!==2097150&&misses(v).length>1&&(n!==3||key(a)!=="2200"))throw Error("unclassified double defect"); (n===3?r3:r4)(v)})
    }
  }


  const upper=Y.map((tables,d)=>({d,w:1,tables}))
  const sq=upper.concat(U.slice(1).map((tables,i)=>({d:i+1,w:2,tables})))
  const regular=observer('triangle'),blue=observer('blue'),paired=observer('red')
  function contour(options,degree,report) {
    function visit(word,left,space) {
      if(left) {
        for(const q of options)if(q.w<=left&&q.d<=space)
          visit([...word,q],left-q.w,space-q.d)
        return
      }
      let n=word.length
      next:for(let selection=0;selection<1<<n;selection++) {
        let width=0
        for(let j=0;j<n;j++) {
          let f=selection>>j&1
          if(!word[j].d&&!word[(j+1)%n].d&&(degree===3||!f))continue next
          width+=f
        }
        if(width!==space)continue
        let axes="jklm".slice(0,degree),shift=0,pos=0
        let fixed=[[axes,degree===3?T:Q]],panels=[]
        for(let j=0;j<n;j++) {
          const {d,w,tables}=word[j]
          const start="pqrs"[j],end="tuvw"[j],after="pqrs"[(j+1)%n]
          const pins=start+axes.slice(shift,shift+w)+end+rev(seq.slice(pos,pos+d))
          shift+=w;pos+=d
          panels.push([pins,tables])
          const f=selection>>j&1;fixed.push(edge(end,after,f,seq[pos]));pos+=f
        }
        if(pos!==5||shift!==degree)throw Error('boundary')
        panels.sort((x,y)=>y[1].length-x[1].length)
        function remaining(k,items) {
          if(k<panels.length) {
            for(const m of panels[k][1])remaining(k+1,[...items,[panels[k][0],m]])
            return
          }
          kernel('ABCDE',panels[0][0],panels[1][0],items).each(panels[0][1],panels[1][1],report)
        }
        remaining(2,fixed)
      }
    }
    visit([],degree,5)
  }
  contour(upper,3,regular)
  for(let a of upper.slice(1))for(let b of upper.slice(1))for(let i=0;i<=1;i++)for(let j=0;j<=1;j++) {
    let k=5-a.d-b.d-i-j
    if(k<0||k>1)continue
    const fixed=[['xyzv',Q],edge('x','p',i,'A'),edge('q','r',j,seq[i+a.d]),edge('s','v',k,'E')]
    kernel('ABCDE','pyq'+rev(seq.slice(i,i+a.d)),'rzs'+rev(seq.slice(i+a.d+j,5-k)),fixed).each(a.tables,b.tables,paired)
  }

  contour(sq,4,blue)


  const yy=kernel('ABCDEF','ABikF','liCDE',[['kl',I]]).product(blocks[1][0].m,blocks[1][0].m)
  const moved=observer('move')
  for(const f of [0,1])ring(2,2,f,1-f).each(triple,[...child,yy],moved)
  const pairedLoss=new Set()
  let common=2097150
  ring(3,0,1,1).each(four,[J],v=>{
    const L=misses(v).filter(w=>w.length===2)
    if(L.length>2) throw Error("large five-ring loss")
    if(L.length===2) pairedLoss.add(L.join(","))
    common&=v
  })
  let covered=0
  for(let k=0;k<5;k++) {
    let t="ABCDE".slice(k)+"ABCDE".slice(0,k)
    covered|=Number(kernel("ABCDE",t,"").product(BigInt(common),z))
  }
  if(pairedLoss.size>=5 || misses(covered).some(w=>w.length===4))throw Error("ring rotations")
  send({fiveExceptions:[...pairedLoss]})
  for(const name in tally) {
    const q=tally[name]
    if(q.fail||Object.keys(q.hist).some(n=>+n>(name==="three"?2:1)))throw Error(name)
  }
  return tally
}

const stats=audit(data,0,v=>console.log(JSON.stringify(v)))
console.log(JSON.stringify(stats,null,2))
