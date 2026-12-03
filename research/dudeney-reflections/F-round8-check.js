// Independent finite regressions for F-round8.md. Run with node.
// Tests of grid cell subsets are NOT a proof for general arrangements.
function grid(N) {
  const n=N*N, all=(1<<n)-1;
  const adj=Array.from({length:n},(_,i)=>{
    const x=i%N,y=(i/N)|0;
    return [[x-1,y],[x+1,y],[x,y-1],[x,y+1]]
      .filter(([a,b])=>a>=0&&b>=0&&a<N&&b<N).map(([a,b])=>b*N+a);
  });
  const border=Array.from({length:n},(_,i)=>i).filter(i=>i%N===0||i%N===N-1||i<N||i>=n-N);
  const flood=(mask,roots)=>{
    let seen=0, stack=roots.filter(i=>mask&(1<<i));
    while(stack.length){const i=stack.pop(),b=1<<i;if(seen&b)continue;seen|=b;
      for(const j of adj[i])if((mask&(1<<j))&&!(seen&(1<<j)))stack.push(j);}
    return seen;
  };
  let connected=0,eligible=0,holes=0,pinches=0;
  const bad=[];
  for(let mask=1;mask<=all;mask++){
    const seed=31-Math.clz32(mask&-mask);
    const own=flood(mask,[seed])===mask;
    const rest=all^mask, comp=flood(rest,border)===rest;
    if(own)connected++;
    if(!own||!comp)continue;
    eligible++;
    const vs=new Set(),es=new Map();let F=0;
    const point=(x,y)=>y*(N+1)+x;
    const edge=(a,b)=>{const k=a<b?a+":"+b:b+":"+a;es.set(k,(es.get(k)||0)+1);};
    for(let i=0;i<n;i++)if(mask&(1<<i)){
      F++;const x=i%N,y=(i/N)|0;
      const v=[point(x,y),point(x+1,y),point(x+1,y+1),point(x,y+1)];
      for(let j=0;j<4;j++){vs.add(v[j]);edge(v[j],v[(j+1)%4]);}
    }
    const bd=new Map(), ba=new Map();let Eb=0;
    for(const [e,c] of es)if(c===1){Eb++;const [u,v]=e.split(":").map(Number);
      bd.set(u,(bd.get(u)||0)+1);bd.set(v,(bd.get(v)||0)+1);
      if(!ba.has(u))ba.set(u,[]);if(!ba.has(v))ba.set(v,[]);ba.get(u).push(v);ba.get(v).push(u);}
    if(vs.size-es.size+F!==1)bad.push(["Euler",mask]);
    if([...bd.values()].some(d=>d!==2)||Eb!==bd.size)bad.push(["boundary-degree",mask]);
    const seen=new Set(), stack=[bd.keys().next().value];
    while(stack.length){const u=stack.pop();if(seen.has(u))continue;seen.add(u);for(const v of ba.get(u)||[])stack.push(v);}
    if(seen.size!==bd.size)bad.push(["boundary-connected",mask]);
    for(let x=0;x<=N;x++)for(let y=0;y<=N;y++){
      const occ=[[x,y],[x-1,y],[x-1,y-1],[x,y-1]].map(([a,b])=>a>=0&&b>=0&&a<N&&b<N&&!!(mask&(1<<(b*N+a))));
      const blocks=occ.reduce((s,b,i)=>s+(b&&!occ[(i+3)%4]?1:0),0);
      if(blocks>1)bad.push(["sector",mask,x,y]);
    }
  }
  // Explicit invalid-domain examples.
  const diag=(1<<0)|(1<<(N+1));
  if(flood(diag,[0])!==diag)pinches++;
  if(N>=3){
    const annulus=all^(1<<(N+1));
    if(flood(all^annulus,border)!==(all^annulus))holes++;
  }
  if(bad.length)throw Error(JSON.stringify(bad.slice(0,5)));
  return {N,nonemptySubsets:all,connected,eligible,invalidExamples:{pinches,holes},failures:bad.length};
}
function hexNoSourceFlat(){
  // Necessary resource lists, stronger forbidden anchor constraints for D40:
  // t>0 tree cannot contain any S corner or S root; t=0,s>0 tree impossible
  // without a source flat. bP/bS are open roots, cP/cS split corner counts,
  // fS flat count. Only relax actual source root/valence and cc data.
  const types=[];
  for(const t of [0,3,6])for(const s of [0,2,4])for(let p=0;p<=4;p++){
    const q=p+t/3-s/2;
    if(q<0||q>4)continue;
    for(let beta=0;beta<=5;beta++){
      if(!t&&!s&&beta===0)continue;
      if(!beta&&((t&&s)||(!t&&s)))continue;
      const M=p+q-t-s+2-2*beta;
      if(M<0)continue;
      for(let bp=0;bp<=Math.min(p,M);bp++)for(let bs=0;bs<=Math.min(q,M-bp);bs++){
        if(!beta&&t&&bs)continue;
        const fs=M-bp-bs;
        if(bs+fs>q)continue;
        for(let cp=0;cp<=Math.min(t,p-bp);cp++)for(let cs=0;cs<=Math.min(s,q-bs-fs);cs++){
          if(!beta&&t&&cs)continue;
          if(!t&&!s&&!p&&!q)continue; // free ordinary cycles irrelevant
          types.push({t,s,p,q,beta,bp,bs,fs,cp,cs});
        }
      }
    }
  }
  let lists=0, survive=0;
  function go(T,S,P,Q,start,tot){
    if(T===0&&S===0&&P===0&&Q===0){
      lists++;const {bp,bs,cp,cs,fs}=tot,Jp=bp+cp,Js=bs+cs;
      if(Jp>=2&&Js>=2&&4+cs<=2*Js&&bs>=1&&cs<=2)survive++;
      return;
    }
    for(let i=start;i<types.length;i++){
      const z=types[i];if(z.t>T||z.s>S||z.p>P||z.q>Q)continue;
      const next={};for(const k of ["bp","bs","cp","cs","fs"])next[k]=tot[k]+z[k];
      go(T-z.t,S-z.s,P-z.p,Q-z.q,i,next);
    }
  }
  go(6,4,4,4,0,{bp:0,bs:0,cp:0,cs:0,fs:0});
  if(survive!==0)throw Error("hexagon relaxation survives: "+survive);
  return {types:types.length,resourceLists:lists,survive};
}
const result={grids:[grid(3),grid(4)],hexNoSourceFlat:hexNoSourceFlat()};
console.log(JSON.stringify(result,null,2));
