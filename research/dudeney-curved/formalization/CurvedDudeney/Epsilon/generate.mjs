function* compositions(n) {
  if(n===0) yield [];
  for(const a of [1,2]) if(n>=a) for(const r of compositions(n-a)) yield [a,...r];
}

function lex(a,b) {
  if(!Array.isArray(a)) return a-b;
  for(let i=0;i<Math.min(a.length,b.length);i++){const c=lex(a[i],b[i]);if(c)return c}
  return a.length-b.length;
}

function* words(n,T){
  const opts=[];
  for(const c of T?[0]:[0,1,2]) for(let b=0;b<5-c;b++) for(const L of compositions(b)) if(!T||L.length) opts.push([c,L]);
  function* rec(w,left){
    if(w.length===n){
      const p=w.reduce((s,[c,L])=>s+c+L.reduce((a,b)=>a+b,0),0);
      if(p<2||w.reduce((s,[c,L])=>s+(c>0?1:0)+L.length,0)<2||!w.some(x=>x[1].length))return;
      const refl=Array.from({length:n},(_,i)=>[w[(n-i)%n][0],[...w[(2*n-i-1)%n][1]].reverse()]);
      for(const v of [w,refl]) for(let i=0;i<n;i++) if(lex(w,[...v.slice(i),...v.slice(0,i)])>0)return;
      yield w;
    } else for(const [c,L] of opts){
      const b=c+L.reduce((a,b)=>a+b,0);
      if(b<=left) yield* rec([...w,[c,L]],left-b);
    }
  }
  yield* rec([],4);
}

function base(w,T){
  const p=[],rows=[],tips=[];
  for(let i=0;i<w.length;i++){
    const [c,L]=w[i];tips.push(p.length);p.push([c,T?2:3]);rows.push(T?i:i+3);
    for(const a of L){p.push([a,6]);rows.push(T?i:i+3)}
  }
  const n=p.length,junc=p.map((x,i)=>x[0]?i:-1).filter(i=>i>=0);
  let good=false;
  for(let k=0;k<3**junc.length;k++){
    let z=k,col=[];for(let j=0;j<junc.length;j++){col.push(z%3);z=Math.floor(z/3)}
    if(col.some((x,j)=>x===col[(j+col.length-1)%col.length]))continue;
    const ow=tips.map(i=>{
      let j=junc.length-1;
      for(let k=0;k<junc.length;k++)if(junc[k]<=i)j=k;
      if(p[i][0]===2)return [0,1,2];
      if(p[i][0]===1)return [col[j],col[(j+col.length-1)%col.length]];
      return [col[j]];
    });
    if(T&&new Set(ow.map(o=>o[0])).size!==3)continue;
    if(!T&&(ow[0].some(x=>ow[2].includes(x))||ow[1].some(x=>ow[3].includes(x))))continue;
    good=true;break;
  }
  if(!good)return null;
  const sign=T?1:-1,q=4-p.reduce((s,x)=>s+x[0],0);
  const d=[...p.map(x=>x[0]+1),...Array(q).fill(3)];
  const c=[...p.map(([b,A])=>sign*(A-6*(b+1))),...Array(q).fill(-6*sign)];
  const l=Array.from({length:n},(_,i)=>[i,(i+1)%n,rows[i],1,T?0:1]);
  return {d,c,l,q,n,p};
}

function buildModels(){
  const T=[...words(3,true)].map(w=>base(w,true)).filter(Boolean);
  const S=[...words(4,false)].map(w=>base(w,false)).filter(Boolean);
  const seen=new Set(),out=[];
  for(const t of T)for(const s of S){
    const off=t.d.length,d=[...t.d,...s.d],c=[...t.c,...s.c],l=[...t.l,...s.l.map(([i,j,r,sg,g])=>[i+off,j+off,r,sg,g])],side=[...Array(off).fill(0),...Array(s.d.length).fill(1)];
    for(let ft=0;ft<=Math.min(t.q,2);ft++)for(let fs=0;fs<=Math.min(s.q,2-ft);fs++){
      const f=ft+fs;
      if(f===0&&l.length%2)continue;
      if(f){let ok=false;for(let rt=0;rt<=t.q-ft;rt++)for(let rs=0;rs<=s.q-fs;rs++)if(t.n+2*t.q-ft-2*rt===s.n+2*s.q-fs-2*rs)ok=true;if(!ok)continue}
      if(f===2&&t.q+s.q===2&&![...t.p,...s.p].some(x=>x[0]===2))continue;
      const passes=[...Array.from({length:ft},(_,i)=>t.n+i),...Array.from({length:fs},(_,i)=>off+s.n+i)];
      const d0=[...d];for(const x of passes)d0[x]=2;
      const runs=[passes.map(x=>[x])];if(f===2&&side[passes[0]]===side[passes[1]])runs.push([passes]);
      for(const rr of runs){
        function extend(k,deg,ch,ss,ll){
          if(k===rr.length){
            if(ll.length%2)return;
            if(new Set(ll.map(([i,j])=>`${Math.min(i,j)},${Math.max(i,j)}`)).size!==ll.length)return;
            const cnt=Array(deg.length).fill(0);for(const [i,j] of ll){cnt[i]++;cnt[j]++}
            if(cnt.some((x,i)=>x%2||x>2*deg[i]))return;
            const key=JSON.stringify([deg,ch,ll]);if(seen.has(key))return;seen.add(key);
            out.push({f,d:deg,c:ch,l:ll,r:Math.max(...ll.map(x=>x[2]))+1,g:Math.max(...ll.map(x=>x[4]))+1});return;
          }
          const run=rr[k],pside=side[run[0]],n=deg.length;
          const aopts=[...Array.from({length:n},(_,i)=>i).filter(i=>ss[i]===pside&&deg[i]>=2&&!run.includes(i)),n];
          for(const a of aopts){
            const d1=[...deg,...(a===n?[2]:[])],c1=[...ch,...(a===n?[0]:[])],s1=[...ss,...(a===n?[pside]:[])];
            const bopts=[...Array.from({length:d1.length},(_,i)=>i).filter(i=>s1[i]===pside&&d1[i]>=2&&!run.includes(i)&&i>a),d1.length];
            for(const b of bopts){
              const d2=[...d1,...(b===d1.length?[2]:[])],c2=[...c1,...(b===d1.length?[0]:[])],s2=[...s1,...(b===d1.length?[pside]:[])];
              if(b===a)continue;
              for(const rrun of run.length===2?[run,[...run].reverse()]:[run])for(const flags of run.length===1?[[0]]:[[0,0],[0,1]]){
                const x=[a,...rrun.filter((_,i)=>flags[i]===0),b],y=[b,...rrun.filter((_,i)=>flags[i]===1).reverse(),a],nl=[];
                for(let i=0;i+1<x.length;i++)nl.push([x[i],x[i+1],7+k,1,2+k]);
                for(let i=0;i+1<y.length;i++)nl.push([y[i],y[i+1],7+k,-1,2+k]);
                extend(k+1,d2,c2,s2,[...ll,...nl]);
              }
            }
          }
        }
        extend(0,d0,c,side,l);
      }
    }
  }
  return {models:out,profiles:[T.length,S.length]};
}

function popcount(x){x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24}

function pivot(x){return 31-Math.clz32(x&-x)}

function buildDuals(r){
  const a=[];
  for(let k=0;k<3**r;k++){
    let z=k,u=0,v=0,y=[];
    for(let i=0;i<r;i++){const x=z%3-1;z=Math.floor(z/3);y.push(x);if(i<3)u+=x;else if(i<7)v+=x}
    const p=3*u+2*v,q=2*u+v;
    if(p<=0&&q<=0)a.push({y,neg:p<0||q<0});
  }
  return a;
}

function runCertificates(models){
  const memo=new Map(),duals=new Map(),stats=Array.from({length:3},()=>[0,0,0,0,0]),tables=[];
  for(const M of models){
    const {d,c,l,r,g,f}=M,n=d.length,m=l.length,all=(1<<n)-1,leaves=(1<<m)-1;
    const inc=new Int32Array(n),ends=new Int32Array(n),bl=Array.from({length:n},()=>[]);
    for(let i=0;i<m;i++){const [a,b]=l[i];inc[a]|=1<<i;inc[b]|=1<<i;ends[a]++;ends[b]++}
    const sc=new Int16Array(all+1),de=new Int16Array(all+1),en=new Int16Array(all+1),cr=new Int32Array(all+1);
    for(let b=1;b<=all;b++){
      const i=pivot(b),a=b&(b-1);sc[b]=sc[a]+c[i];de[b]=de[a]+d[i]-2;en[b]=en[a]+ends[i];cr[b]=cr[a]^inc[i];
      if(sc[b]!==0||de[b]<-2||de[b]%2!==0||((en[b]-popcount(cr[b]))/2)%2!==0)continue;
      bl[i].push([b,cr[b],2+de[b]/2]);
    }
    if(!duals.has(r))duals.set(r,buildDuals(r));
    if(!memo.has(r))memo.set(r,new Map());
    const md=memo.get(r),used=new Map(),ds=duals.get(r),cover=[],pairs=[],bi=new Int32Array(n),lim=[];
    stats[f][0]++;
    function join(z,a,b){const x=z[a],y=z[b];if(x!==y)for(let i=0;i<z.length;i++)if(z[i]===y)z[i]=x}
    function metric(){
      const codes=[];
      for(const [i,j] of pairs){const A=l[i],B=l[j],x=2*A[2]+(A[3]===1?1:0),y=2*B[2]+(B[3]===1?1:0);codes.push(Math.min(x,y)*(2*r)+Math.max(x,y))}
      const unique=[...new Set(codes)].sort((a,b)=>a-b),key=unique.reduce((k,x)=>k|(1n<<BigInt(x)),0n);
      let cert=md.get(key);
      if(cert===undefined){
        cert=null;
        const cols=unique.map(k=>[Math.floor(k/(2*r)),k%(2*r)]);
        for(const {y,neg} of ds){let ok=true,pos=false;
          for(const [x,z] of cols){const v=(x%2?1:-1)*y[Math.floor(x/2)]+(z%2?1:-1)*y[Math.floor(z/2)];if(v<0){ok=false;break}if(v>0)pos=true}
          if(ok&&(neg||pos)){cert=y;break}
        }
        md.set(key,cert);
      }
      if(cert===null)return false;
      used.set(key,cert);return true;
    }
    function palette(z,rem){
      const cnt=new Int32Array(cover.length),slots=new Int32Array(cover.length);let seen=0;
      for(let i=0;i<n;i++)if(ends[i]&&!(seen&(1<<z[i]))){seen|=1<<z[i];cnt[bi[i]]++}
      for(let a=rem;a;a&=a-1){const j=pivot(a);slots[bi[l[j][0]]]++;slots[bi[l[j][1]]]++}
      for(let i=0;i<cover.length;i++)if(cnt[i]-Math.floor(slots[i]/2)>lim[i])return false;
      return true;
    }
    function recPair(rem,z,gs,half,anchor,allowed){
      if(half&&anchor&&gs.every(x=>x===gs[0]))return;
      if(!rem){
        stats[f][2]++;
        if(!palette(z,0))return;
        stats[f][3]++;
        if(!metric())stats[f][4]++;
        return;
      }
      if(!palette(z,rem))return;
      let a=-1,mi=100;
      for(let q=rem;q;q&=q-1){const i=pivot(q);let k=0;for(const [j] of allowed[i])if(rem&(1<<j))k++;if(k<mi){a=i;mi=k;if(!k)return}}
      const A=l[a];
      for(const [b,rev] of allowed[a])if(rem&(1<<b)){
        const B=l[b],nz=z.slice(),ng=gs.slice();join(nz,A[0],B[rev?1:0]);join(nz,A[1],B[rev?0:1]);join(ng,A[4],B[4]);pairs.push([a,b,rev]);
        recPair(rem^(1<<a)^(1<<b),nz,ng,half||(A[4]===0&&B[4]===0&&A[2]===B[2]&&rev),anchor||(A[4]<2&&A[4]===B[4]&&!rev),allowed);pairs.pop();
      }
    }
    function checkCover(){
      let pos=false;
      for(let j=0;j<cover.length;j++){const [b,_,h]=cover[j];lim[j]=h;for(let q=b;q;q&=q-1){const i=pivot(q);bi[i]=j;if(h>1&&ends[i])pos=true}}
      if(!pos)return;stats[f][1]++;
      const allowed=Array.from({length:m},()=>[]);
      for(let i=0;i<m;i++){const A=l[i];for(let j=0;j<m;j++)if(i!==j)for(const rev of [0,1]){const B=l[j],x=B[rev?1:0],y=B[rev?0:1];if(bi[A[0]]!==bi[x]||bi[A[1]]!==bi[y])continue;if((A[0]===x&&lim[bi[x]]===1)||(A[1]===y&&lim[bi[y]]===1))continue;allowed[i].push([j,rev])}if(!allowed[i].length)return}
      recPair(leaves,Array.from({length:n},(_,i)=>i),Array.from({length:g},(_,i)=>i),false,false,allowed);
    }
    function recCover(rem){
      if(!rem){checkCover();return}
      for(const b of bl[pivot(rem)])if((b[0]&rem)===b[0]&&cover.every(q=>popcount(b[1]&q[1])%2===0)){cover.push(b);recCover(rem^b[0]);cover.pop()}
    }
    recCover(all);
    tables.push(used);
  }
  return {stats,tables,distinct:[...memo].map(([r,m])=>[r,m.size,[...m.values()].filter(x=>x===null).length])};
}

function leanData(models,tables){
  const arr=x=>`[${x.join(",")}]`;
  let out="import CurvedDudeney.RawFinite\n\nset_option autoImplicit false\nnamespace CurvedDudeney.Epsilon\n\n/- External data only: neither these model literals nor certificate tables assert coverage. -/\n";
  for(let i=0;i<models.length;i++){
    const M=models[i],leaf=M.l.map(([a,b,r,s,g])=>`⟨${a},${b},${r},${s===1?"true":"false"},${g}⟩`).join(",");
    const table=[...tables[i]].sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0).map(([k,y])=>`(${k},${arr(y)})`).join(",\n  ");
    out+=`def model${i} : Model := ⟨${arr(M.d)},${arr(M.c)},[${leaf}],${M.r},${M.g}⟩\ndef cert${i} : Array (ℕ × List ℤ) := #[${table}]\n\n`;
  }
  out+="def generatedData : List (Model × Array (ℕ × List ℤ)) := [\n  "+models.map((_,i)=>`(model${i},cert${i})`).join(",\n  ")+"\n]\n\nend CurvedDudeney.Epsilon\n";
  return out;
}

const {models,profiles}=buildModels();
const {stats,tables,distinct}=runCertificates(models);
console.error(JSON.stringify({profiles,stats,distinct}));
if(process.argv[2]==="--split"){
  const fs=await import("node:fs");
  const path=await import("node:path");
  const dir=process.argv[3]||".";
  fs.mkdirSync(dir,{recursive:true});
  const write=(name,s)=>fs.writeFileSync(path.join(dir,name+".lean"),s);
  const hdr="import CurvedDudeney.RawFinite\n\nset_option autoImplicit false\nnamespace CurvedDudeney.Epsilon\n";
  const footer="\nend CurvedDudeney.Epsilon\n";
  const arr=x=>`[${x.join(",")}]`;
  const modelDef=(M,name)=>`def ${name} : Model := ⟨${arr(M.d)},${arr(M.c)},[${M.l.map(([a,b,r,s,g])=>`⟨${a},${b},${r},${s===1?"true":"false"},${g}⟩`).join(",")}],${M.r},${M.g}⟩\n`;
  let md=hdr;
  for(let i=0;i<models.length;i++)md+=modelDef(models[i],"generatedModel"+i);
  md+="\ndef generatedModels : List Model := ["+models.map((_,i)=>"generatedModel"+i).join(",\n")+"]\n"+footer;
  write("GeneratedModels",md);
  const global=new Map();
  for(let i=0;i<models.length;i++){
    const r=models[i].r;
    if(!global.has(r))global.set(r,new Map());
    for(const [k,y] of tables[i])global.get(r).set(k,y);
  }
  const sorted=t=>[...t].sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);
  for(const r of [7,8,9]){
    const entries=sorted(global.get(r)),chunks=[];
    for(let j=0;j<entries.length;j+=400){
      const idx=j/400,name=`Certificates${r}_${idx}`,def=`certificates${r}_${idx}`;
      write(name,hdr+`def ${def} : Array (ℕ × List ℤ) := #[\n  `+entries.slice(j,j+400).map(([k,y])=>`(${k},${arr(y)})`).join(",\n  ")+"\n]\nend CurvedDudeney.Epsilon\n");
      chunks.push([name,def]);
    }
    write("Certificates"+r,chunks.map(([n])=>"import CurvedDudeney.Epsilon."+n).join("\n")+`\n\nnamespace CurvedDudeney.Epsilon\ndef certificates${r} : Array (ℕ × List ℤ) := `+chunks.map(([,d])=>d).join(" ++ ")+"\nend CurvedDudeney.Epsilon\n");
  }
  let samples=hdr;
  for(const i of [273,282,278]){
    samples+=modelDef(models[i],"model"+i);
    samples+=`def cert${i} : Array (ℕ × List ℤ) := #[`+sorted(tables[i]).map(([k,y])=>`(${k},${arr(y)})`).join(",\n  ")+"]\n\n";
  }
  write("GeneratedSamples",samples+"end CurvedDudeney.Epsilon\n");
}else{
  process.stdout.write(leanData(models,tables));
}
