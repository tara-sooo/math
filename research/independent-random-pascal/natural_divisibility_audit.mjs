// Exact finite audits for NATURAL_DIVISIBILITY.md; Node.js, no dependencies.
function audit(log) {
  function check(x, label) { if (!x) throw new Error(label); }
  function fold(x,m) { x=((x%(2*m))+2*m)%(2*m); return Math.min(x,2*m-x); }
  function prune(m,w,energy=true) {
    const M=m+1, size=M**w, pairs=M**(w-1), high=M**(w-1);
    let S=new Uint8Array(size), count=0;
    for(let i=0;i<size;i++){let x=i,ok=true;for(let j=0;j<w;j++){if(x%M===m){ok=false;break;}x=Math.floor(x/M);}if(ok){S[i]=1;count++;}}
    const counts=[count], plus=new Uint16Array(M*M),minus=new Uint16Array(M*M);
    for(let a=0;a<M;a++)for(let b=0;b<M;b++){plus[a*M+b]=fold(a+b,m);minus[a*M+b]=Math.abs(a-b);}
    while(count){
      const L=new Uint8Array(pairs),R=new Uint8Array(pairs);
      for(let i=0;i<size;i++)if(S[i]){
        R[Math.floor(i/M)]|=1<<(i%M%2);
        L[i%pairs]|=1<<(Math.floor(i/high)%2);
      }
      const T=new Uint8Array(size);let nc=0;
      const digits=new Uint16Array(w),aa=new Uint16Array(w-1),bb=new Uint16Array(w-1);
      const okPair=(a)=>energy?(L[a]===3&&R[a]===3):(L[a]>0&&R[a]>0);
      for(let i=0;i<size;i++)if(S[i]){
        if(!okPair(Math.floor(i/M))||!okPair(i%pairs))continue;
        let v=i;for(let j=w-1;j>=0;j--){digits[j]=v%M;v=Math.floor(v/M);}
        for(let j=0;j<w-1;j++){const k=digits[j]*M+digits[j+1];aa[j]=plus[k];bb[j]=minus[k];}
        let good=true;
        for(let c=0;c<(1<<(w-1));c++){let out=0;for(let j=0;j<w-1;j++)out=out*M+((c>>j&1)?aa[j]:bb[j]);if(!R[out]){good=false;break;}}
        if(good){T[i]=1;nc++;}
      }
      counts.push(nc);if(nc===count)break;count=nc;S=T;
    }
    return counts;
  }
  const tests=[
    [3,3,[27,17,6,1,0]],
    [5,3,[125,89,61,17,9,1,0]],
    [7,3,[343,265,187,91,40,13,1,0]],
    [9,3,[729,593,439,343,265,235,105,50,16,1,0]],
    [11,3,[1331,1101,871,871]],
    [27,4,[531441,476633,383186,247126,161347,51064,18430,3439,683,106,1,0]]
  ];
  for(const [m,w,expected] of tests){const got=prune(m,w);if(m===11){check(got.at(-1)===871,"m11 fixed point");}else check(String(got)===String(expected),"prune "+m);log(`pruning m=${m}, width=${w}: ${got.join(",")} PASS`);}
  const stop=prune(9,3,false);check(stop.at(-1)>0,"no-energy fixed point");log(`m=9 without exterior energy: ${stop.join(",")} PASS (nonempty fixed point)`);
  function badCount(n,e){let total=0;while(n>=3){for(let j=0;j<n-2;j++){let t=e>>j&7;if(t===3||t===6)total++;}e=(e^(e>>1))&((1<<(n-1))-1);n--;}return total;}
  let words=0;
  for(let n=1;n<=12;n++){let good=0;for(let e=0;e<(1<<n);e++){const g=badCount(n,e)===0;if(g)good++;if(n>=4){let a=0;for(let j=0;j<n;j+=2)a|=1<<j;const full=(1<<n)-1,expected=[0,full,1,1<<(n-1),1|(1<<(n-1)),a,full^a].includes(e);check(g===expected,"parity classification");}words++;}
    check(good===(n===1?2:n===2?4:n===3?6:7),"good count");}
  log(`parity word classification: ${words} PASS`);
  const memo=new Map();
  function safe(n,e,b){if(e&~b)return false;if(n===1)return true;const key=`${n},${e},${b}`;if(memo.has(key))return memo.get(key);const mask=(1<<(n-1))-1,d=(e^(e>>1))&mask,mixed=(b^(b>>1))&mask,both=(b&(b>>1))&mask;let sub=both,ans=true;while(true){if(!safe(n-1,d,mixed|sub)){ans=false;break;}if(!sub)break;sub=(sub-1)&both;}memo.set(key,ans);return ans;}
  let cases=0;
  for(let n=1;n<=8;n++)for(let e=0;e<(1<<n);e++){let exists=false;for(let b=0;b<(1<<n);b++)if((b&e)===e){cases++;if(safe(n,e,b))exists=true;}check(exists===(badCount(n,e)===0),"support safety");}
  log(`mod-3 support reachability: ${cases} initial parity/support cases PASS`);
  function f(a,b,c){return c?a+b:Math.abs(a-b);}
  function mark(a){return a%6===3?1:0;}
  let triples=0;
  for(const p of [1,5,9]){const q=10-p;let min=Infinity;for(let a=0;a<24;a++)for(let b=0;b<24;b++)for(let c=0;c<24;c++){
      const e=(a%2)*4+(b%2)*2+c%2;if(e!==6&&e!==3)continue;
      let z=0;for(let h=0;h<8;h++){const h0=h&1,h1=h>>1&1,h2=h>>2&1,u=f(a,b,h0),v=f(b,c,h1),y=f(u,v,h2);z+=(mark(a)+mark(b)+mark(c)+mark(u)+mark(v)+mark(y))*(h0?p:q)*(h1?p:q)*(h2?p:q);}
      check(z>=Math.min(p,q)**2*10,"triple inequality");min=Math.min(min,z);triples++;
    }check(min===Math.min(p,q)**2*10,"sharp triple minimum");log(`p=${p}/10 triple minimum ${min}/1000 PASS`);}
  log(`integer triple cases: ${triples} PASS`);
  function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return a;}
  function J(n,a){let z=1;for(let l=2;l*l<=n;l++){if(n%l)continue;let v=1;while(n%l===0){n/=l;v*=l;}z*=(v/l)**a*(l**a-1);}if(n>1)z*=n**a-1;return z;}
  let arith=0;
  for(let a=1;a<=3;a++)for(let x=1;x<=255;x+=2){let sum=0;for(let m=1;m<=x;m+=2)if(x%m===0)sum+=J(m,a);check(sum===x**a,"Jordan");arith++;}
  for(let a=1;a<=3;a++)for(let x=0;x<=40;x++)for(let y=0;y<=40;y++)if((x+y)%2){const g=gcd(x,y);for(let c=0;c<2;c++){const z=f(x,y,c);let sum=0;for(let m=1;m<=z;m+=2)if(z%m===0&&g%m!==0)sum+=J(m,a);check(sum===z**a-g**a,"birth Jordan");arith++;}}
  log(`Jordan and mixed-parity gcd identities: ${arith} PASS`);
}
audit(console.log);
