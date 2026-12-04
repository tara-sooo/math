# R5 — coefficient-pattern audit of epsilon's compressed hints

Actual source: [RoundTwoHints.lean](https://github.com/tara-sooo/math/blob/3e90326cfb7d16c49490e8de6f574481084d7e52/research/dudeney-curved/formalization/CurvedDudeney/Epsilon/RoundTwoHints.lean), blob c144db1b0101c70da5d2ab53e2cc037fa02e64f8. Role branch research/dudeney-curved-formalization-r2-epsilon was resolved read-only to this commit. The shared common base was separately pinned at 5ebbe551a587160317933234378e2ccd1091feb8.

Read actual build-r2-hints.mjs (blob 169ee0581130b7cc55b2b9609b1456c6b3aab8d3), CertifiedHints.lean (17d280f995d5ea2a46bbf982a57cc3c28abe59da), CoverDual.lean (d3e65bcb56a94d5af1c7cda2b58b493a00894123). The generator greedily chooses signed column mask hints from already generated support certificates. CertifiedHints checks the actual coefficient signs and demand; CoverDual uses a superset of compatible columns and only negative demand before pairing. This is not a theorem that every support has a certificate.

Observed 297 literal hints. Counts by rows: 7: 50; 8: 117; 9: 130. Pattern classes: 7: 8; 8: 15; 9: 12 (total 35). All coefficients ternary: true. Negative-demand flag mismatches using the exact two integer endpoint scores: 0.

The class key sorts T coefficients separately, sorts S coefficients separately, and sorts absolute run coefficients (run row signs are arbitrary and demand zero). Thus this is a classification of coefficient multisets under abstract row renaming and run sign changes, NOT an assertion that arbitrary permutations of square rows preserve geometry or that checking the representatives suffices for model coverage.

| Rows | Demand | sorted T | sorted S | sorted absolute run | multiplicity |
|---:|---|---|---|---|---:|
| 7 | negative | -1,-1,0 | 0,1,1,1 |  | 12 |
| 7 | negative | -1,-1,1 | -1,0,1,1 |  | 2 |
| 7 | negative | -1,0,0 | -1,0,1,1 |  | 3 |
| 7 | negative | -1,0,0 | 0,0,0,1 |  | 9 |
| 7 | negative | -1,1,1 | -1,-1,-1,1 |  | 3 |
| 7 | negative | 0,0,1 | -1,-1,0,0 |  | 18 |
| 7 | zero | -1,0,1 | -1,0,0,1 |  | 2 |
| 7 | zero | 0,0,0 | -1,0,0,1 |  | 1 |
| 8 | negative | -1,-1,0 | -1,1,1,1 | 0 | 6 |
| 8 | negative | -1,-1,0 | -1,1,1,1 | 1 | 6 |
| 8 | negative | -1,-1,0 | 0,1,1,1 | 1 | 12 |
| 8 | negative | -1,-1,1 | -1,0,1,1 | 0 | 6 |
| 8 | negative | -1,0,0 | -1,0,1,1 | 0 | 12 |
| 8 | negative | -1,0,0 | 0,0,0,1 | 0 | 12 |
| 8 | negative | -1,0,0 | 0,0,0,1 | 1 | 12 |
| 8 | negative | -1,0,1 | -1,-1,0,1 | 1 | 6 |
| 8 | negative | -1,1,1 | -1,-1,-1,1 | 1 | 8 |
| 8 | negative | 0,0,0 | -1,-1,0,1 | 1 | 4 |
| 8 | negative | 0,0,1 | -1,-1,0,0 | 0 | 6 |
| 8 | negative | 0,0,1 | -1,-1,0,0 | 1 | 15 |
| 8 | zero | -1,0,1 | -1,0,0,1 | 1 | 6 |
| 8 | zero | 0,0,0 | -1,0,0,1 | 0 | 4 |
| 8 | zero | 0,0,0 | -1,0,0,1 | 1 | 2 |
| 9 | negative | -1,-1,0 | -1,1,1,1 | 1,1 | 12 |
| 9 | negative | -1,-1,0 | 0,0,1,1 | 0,0 | 6 |
| 9 | negative | -1,-1,0 | 0,1,1,1 | 0,1 | 24 |
| 9 | negative | -1,-1,0 | 0,1,1,1 | 1,1 | 12 |
| 9 | negative | -1,-1,1 | -1,0,1,1 | 0,1 | 4 |
| 9 | negative | -1,0,0 | 0,0,0,1 | 0,0 | 12 |
| 9 | negative | -1,0,0 | 0,0,0,1 | 0,1 | 4 |
| 9 | negative | -1,1,1 | -1,-1,-1,1 | 1,1 | 20 |
| 9 | negative | 0,0,1 | -1,-1,0,0 | 1,1 | 12 |
| 9 | zero | 0,0,0 | -1,0,0,1 | 0,0 | 2 |
| 9 | zero | 0,0,0 | -1,0,0,1 | 0,1 | 20 |
| 9 | zero | 0,0,0 | -1,0,0,1 | 1,1 | 2 |

Reproduction (Node.js, give local copy of the exact pinned source file):
```js
const fs=require('node:fs');
const a=[...fs.readFileSync(process.argv[2],'utf8').matchAll(/\(\d+,\d+,(true|false),\[([-\d,]+)\]\)/g)]
 .map(m=>({neg:m[1]==='true',y:m[2].split(',').map(Number)}));
const tab=new Map();
for(const {neg,y} of a){
 const u=y.slice(0,3).reduce((a,b)=>a+b,0),v=y.slice(3,7).reduce((a,b)=>a+b,0);
 if(neg!==((3*u+2*v<0)||(2*u+v<0)))throw Error('demand flag mismatch');
 const k=[y.length,neg?'negative':'zero',y.slice(0,3).sort().join(','),y.slice(3,7).sort().join(','),y.slice(7).map(Math.abs).sort().join(',')].join('|');
 tab.set(k,(tab.get(k)||0)+1);
}
console.log(a.length,tab.size,[...tab.entries()].sort());
```
The equivalent JavaScript extraction was actually executed against the fetched text in the connector runtime. No archived program or upstream finite checker was executed. The observed 35 patterns do not imply 35 sufficient geometric proof cases. See README §10 for a paper proof of the general signed-closure and threshold lemmas underlying these certificates; no exhaustive pairing claim follows from this audit alone.
