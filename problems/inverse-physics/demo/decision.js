/* All routines in this file take only candidate predictions, never the oracle. */
const Decisions = (() => {
  function predictions(models, port, index, calib) {
    return models.map(m => {
      const v = m[port][index], e = calib.noise + calib.allowance * (calib.floor + Math.abs(v));
      return {id:m.id, n:m.disks.length, lo:v-e, hi:v+e, v};
    });
  }
  function worst(intervals) {
    return Math.max(0,...intervals.map(({lo:y}) => intervals.filter(p=>p.lo<=y && p.hi>=y).length));
  }
  function rank(models, port, menu, calib, used=[]) {
    return menu.map((label,index)=>{
      const intervals=predictions(models,port,index,calib);
      return {label,index,intervals,worst:worst(intervals)};
    }).filter(row=>!used.includes(row.label)).sort((a,b)=>a.worst-b.worst||(a.label<b.label?-1:1));
  }
  function admit(models, intervals, y) {
    const ids=new Set(intervals.filter(v=>v.lo<=y&&y<=v.hi).map(v=>v.id));
    return models.filter(m=>ids.has(m.id));
  }
  function separate(menu,a,b) {
    const gaps=menu.map(t=>{
      const A=t.intervals.find(i=>i.id===a), B=t.intervals.find(i=>i.id===b);
      return {label:t.label, gap:Math.max(A.lo-B.hi,B.lo-A.hi)};
    });
    return gaps.filter(t=>t.gap>0).sort((a,b)=>b.gap-a.gap)[0];
  }
  function minimax(models,rows,identify=false){
    if(models.length>30)throw new Error("Use the Python planner for a larger catalog");
    if(!models.length)return {cost:Infinity,label:null};
    const id=new Map(models.map((m,i)=>[m.id,1<<i]));
    const single=models.reduce((s,m)=>s|(m.disks.length===1?id.get(m.id):0),0);
    const terminal=s=>identify?!(s&(s-1)):!(s&single)||!(s&~single);
    const info=rows.map(r=>{
      const masks=new Set();
      for(const {lo:y} of r.intervals){
        let s=0;
        for(const a of r.intervals)if(a.lo<=y&&y<=a.hi)s|=id.get(a.id);
        masks.add(s);
      }
      return {label:r.label,masks:[...masks].filter(s=>![...masks].some(t=>s!==t&&((s&t)===s)))};
    }).sort((a,b)=>a.label<b.label?-1:1);
    const memo=new Map();
    function policy(s){
      if(terminal(s))return {cost:0,label:null};
      if(memo.has(s))return memo.get(s);
      let best={cost:Infinity,label:null};
      for(const action of info){
        if(action.masks.some(c=>(s&c)===s))continue;
        let cost=1;
        for(const child of action.masks){
          const v=s&child;
          if(v)cost=Math.max(cost,1+policy(v).cost);
          if(cost>=best.cost)break;
        }
        if(cost<best.cost)best={cost,label:action.label};
        if(cost===1)break;
      }
      memo.set(s,best);
      return best;
    }
    return policy((1<<models.length)-1);
  }
  return {predictions,worst,rank,admit,separate,minimax};
})();
if (typeof module!=="undefined") module.exports=Decisions;
