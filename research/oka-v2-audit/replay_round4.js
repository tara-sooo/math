// Replay identified routines from the pinned supplementary archive.
// node replay_round4.js supplement.zip replay.json
const cp=require('child_process'),fs=require('fs'),assert=require('assert'),crypto=require('crypto');
const archive=process.argv[2];assert.equal(crypto.createHash('md5').update(fs.readFileSync(archive)).digest('hex'),'dfb4dad57bbad7f1853acb43873437ab');
const z=JSON.parse(cp.execFileSync('python3',['-c',`import zipfile,json,sys
z=zipfile.ZipFile(sys.argv[1])
print(json.dumps({n:z.read(n).decode() for n in z.namelist() if n.endswith(('.js','.json')) and any(x in n for x in ['1259','2028','2133','1244','0527','cross_profile','1139'])}))`,archive],{encoding:'utf8',maxBuffer:30000000}));
const get=n=>z[Object.keys(z).find(k=>k.endsWith(n))], j=n=>JSON.parse(get(n));
const key=r=>JSON.stringify([r.m||r.pairs,r.b??r.bits]);const eq=(a,b)=>assert.deepStrictEqual(a.map(key).sort(),b.map(key).sort());
let out={};
let a=new Function(get('early144_20261204_1259.js')+'\nreturn audit()')(),b=j('early144_20261204_1259.json');eq(a.accepted,b.accepted);assert.deepStrictEqual(a.counts,b.counts);out.D1D7={counts:a.counts,forest:a.forest,keys:a.accepted};
let s=get('cross_profile_extra_d2_field_20261202.js'),v=get('d11_exact_vertices_20261203_2028.js'),o=j('d11_exact_vertices_20261203_2028.json');
let d=new Function(v.slice(0,v.indexOf('if(typeof require'))+'\nreturn audit')()(s,{kept:o.kept,removed:[]});eq(d.kept,o.kept);eq(d.rejected,o.rejected);assert.equal(d.missing.length+d.extra.length,0);out.D2D11={counts:d.upstreamCounts,armCount:d.armCount,metricCalls:d.metricCalls,kept:d.kept,rejected:d.rejected.length};
let c=new Function(s.slice(0,s.indexOf('console.log(JSON.stringify(run()))')).replace('for(let typ of [11,12])','for(let typ of [12])')+'return run()')()[0];eq(c.keys,j('cross_profile_d12_restored_keys_20261202.json').profiles[0].keys);out.D2D12=c;
let p=Object.keys(z).find(k=>k.endsWith('group_first_independent_20261204_0527.json')),q=JSON.parse(z[p]);let e=new Function('return '+get('d2e13_signed_dual_20261204_1244.js'))()({path:p,sha:'archive-pinned',data:q});
assert.deepStrictEqual(e.charts,j('d2e13_signed_dual_20261204_1244.json').charts);out.E13=e.charts;
let ribbon=get('zero_team_5_d12_ribbon_walk_20261202_1139.js');out.D12Ribbon=new Function(ribbon.slice(0,ribbon.indexOf('console.log(JSON.stringify(run()'))+'return run()')();
assert.deepStrictEqual(out.D12Ribbon.map(x=>[x.total,x.contour,x.positive]),[[480,9,2],[480,9,2]]);
fs.writeFileSync(process.argv[3],JSON.stringify(out,null,2));