// C round 10: exact necessary virtual-square interval relaxation.
// No geometric or owner realization claimed. Run: node C-round-10-virtual.js
(function run(log){
  "use strict";
  function assert(x,m){if(!x)throw Error(m)}
  function* perms(a){
    if(!a.length){yield [];return}
    for(let i=0;i<a.length;i++){
      if(i&&a[i]===a[i-1])continue;
      for(const p of perms(a.slice(0,i).concat(a.slice(i+1))))yield [a[i],...p]
    }
  }
  const ps=[...perms([0,0,1,1,2,2,3,3])].filter(p=>p[0]===0);
  assert(ps.length===630,"source cyclic words (first color zero)");
  const pair=(a,b)=>[a,b].sort().join(""),mod=x=>(x+800)%8;
  const stats={rowPatterns:0,matched:0,preserving:0,finite4mod8:0,mixedInfinite:0};
  const signatures={preserving:new Map(),finite4mod8:new Map(),mixedInfinite:new Map()};
  function record(kind,c,m){
    stats[kind]++;
    const key=JSON.stringify({c,m,anchors:m.filter(x=>x===-1).length});
    signatures[kind].set(key,(signatures[kind].get(key)||0)+1);
  }
  for(const c of perms([0,1,2,3])){
    // S corners 0,1,2,3 CCW; c[i] is color of root or flat image on side i.
    // Fields: ordered colors, normal-angle index in units pi/4, frame (P=0,S=1).
    const ts=c.flatMap((x,i)=>[[i,x,2*i,1],[x,(i+1)%4,2*i,1]]);
    const m=Array(8).fill(-2);
    function rec(){
      let i=m.indexOf(-2);
      if(i>=0){
        m[i]=-1;rec();m[i]=-2; // pair to a P exterior edge, of length b=1
        for(let j=i+1;j<8;j++)if(m[j]===-2&&pair(ts[i][0],ts[i][1])===pair(ts[j][0],ts[j][1])){
          m[i]=j;m[j]=i;rec();m[i]=m[j]=-2
        }return
      }
      if(!m.includes(-1))return; // C53 mandatory P-S length anchor
      // Exact scalar feasibility for this relaxation: two intervals per row sum a>2.
      // Pair edges equal. A path between two P length1 endpoints must have even #rows.
      // Cycles always allow all lengths a/2. No same-row pair, since corners distinct.
      let seen=new Set();
      for(let k=0;k<4;k++)if(!seen.has(k)){
        let st=[k],r=0,u=0;seen.add(k);
        while(st.length){
          let z=st.pop();r++;
          for(let j=2*z;j<2*z+2;j++){
            if(m[j]<0)u++;
            else{let v=m[j]>>1;if(!seen.has(v)){seen.add(v);st.push(v)}}
          }
        }
        assert(u===0||u===2,"degree-two component ends");
        if(u===2&&r%2)return
      }
      stats.rowPatterns++;
      const at=m.map((x,i)=>x===-1?i:-1).filter(i=>i>=0);
      const ss=m.flatMap((x,i)=>x>i?[[8+i,8+x]]:[]);
      for(const p of ps){
        const es=p.map((x,i)=>[x,p[(i+1)%8],i,0]).concat(ts);
        const e=es.map(t=>pair(t[0],t[1]));
        function r2(left,a,pp=[]){
          if(a.length){
            for(const j of left)if(e[j]===e[8+a[0]])r2(left.filter(i=>i!==j),a.slice(1),[...pp,[j,8+a[0]]]);
            return
          }
          if(left.length){
            let [i,...rest]=left;
            // A P-P pair must transport each endpoint to the other P corner of that color.
            // Monochrome edges would map to themselves; adjacent pairs return at their common corner.
            if(e[i][0]===e[i][1])return;
            for(const j of rest)if(e[i]===e[j]&&j-i!==1&&j-i!==7)
              r2(rest.filter(k=>k!==j),[],[...pp,[i,j]]);
            return
          }
          stats.matched++;
          const relations=pp.concat(ss).map(([i,j])=>{
            let [a,b,d,h]=es[i],[u,v,f,l]=es[j],same=h===l;
            return {d,h,f,l,shift:same?4:0,
              plus:same?a===v&&b===u:a===u&&b===v,
              minus:same?a===u&&b===v:a===v&&b===u}
          });
          if(relations.every(r=>r.plus)){
            record("preserving",c,m);
            if(Array.from({length:8},(_,k)=>k).some(k=>relations.every(r=>
              mod(r.f+r.l*k+r.shift-r.d-r.h*k)%2===0)))
              record("finite4mod8",c,m)
          }
          // Normalize square frame by an actual group word from one P-S pair.
          // Mixed infinite: the rational-angle subgroup is identity plus at most one reflection.
          // 2*axis-angle index is d+f modulo 8, after normal sign correction.
          for(let k=0;k<8;k++){
            let ax=Array.from({length:8},(_,i)=>i);
            for(const r of relations){
              const d=mod(r.d+r.h*k),f=mod(r.f+r.l*k+r.shift);
              if(r.plus&&d===f)continue;
              if(!r.minus){ax=[];break}
              ax=ax.filter(i=>i===mod(d+f))
            }
            if(ax.length){record("mixedInfinite",c,m);break}
          }
        }
        r2([...Array(8).keys()],at)
      }
    }
    rec()
  }
  assert(stats.rowPatterns===10&&stats.matched===88,"relaxation counts");
  assert(stats.preserving===36&&stats.mixedInfinite===40,"normal counts");
  assert(signatures.mixedInfinite.size===2,"infinite residual patterns");
  for(const s of signatures.mixedInfinite.keys()){
    const o=JSON.parse(s);assert(o.anchors===4,"all four rows anchored");
    assert(o.c.every((x,i)=>x===(i+2)%4)||o.c.every((x,i)=>x===(i+3)%4),"two cyclic color patterns");
  }
  log(JSON.stringify(stats));
  for(const [kind,ss] of Object.entries(signatures)){
    log(kind+" distinct row patterns "+ss.size);
    for(const [k,n] of ss)log(k+" count="+n)
  }
})(console.log);
