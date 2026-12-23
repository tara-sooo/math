# Square-incidence seat handoff — Round 37

**研究員交代時の固定記録。** 以下の数表は著者の実行記録であって、新たな研究開始・未完チャートの認証ではない。残存プロセスは停止した。既存の正規化・鏡映許可・任意コンパクトの仮定を維持。3対4・一般主定理・Leanは未完成。

## 1. 再計算しない確定結果

* 正三角形の3頂点像のうち、正方形の真rimに着地できるのは高々1個。もしあればその60°sectorの1辺は正方形の真辺に接する。[固定証明と七配置表](triangle_square_at_most_one_rim_apex.md) 179c0a1c9b62b48c086157bf7babd0cc096d19b1、[非接線の短い位相証明](square_rim_tip_must_be_tangent.md)。全3境界、複数接線、非接線着地を再開しない。監査の独立数値リプレイ対象は原稿の指定範囲と区別。
* 通常辺接線 \(Y=(a,0)\)、右方、\(A=(0,0),B=(1,0),C=(1,1),D=(0,1)\)。接線材 \(I\) は[前角と全閉区間 \(YB\)](one_ordinary_tangent_forces_forward_corner.md)を実所有。固定 0bf283ec02b7869d9a4f694a057dac030391392b、監査役全8符号1,581,156箱一致。選択境界arcを \(I,K,P\)（後続・先行）とし、\(I\) に前角 \(B\) を割り当てる。閉材重複は認めたまま。
* 通常辺の[正方形上におけるswitchの幾何](tangent_switch_square_splitter_and_reselection.md) 24df58006a1e37a90af153a642dc1d2a212e2b44。[境界tipは正確に2材](every_square_rim_tip_is_a_two_material_wedge.md) 6bd327719622543dd468bc6396b33028b8b4bf14。通常辺は \(I=60^\circ,P=120^\circ\)（\(K\) は球近傍から欠落）、真角では60°+30°。[3系列96行](tangent_switch_three_owner_full_runs.txt) 908155ece4b72ed2d6b74f940cf1bcd806013136（著者32根ずつ1,339,170 / 809,424 / 1,342,960）。[幾何的条件を緩めたE側の別証明](one_tangent_simpler_replays.md) 744333c26b496635a5dd5e86b5ec6172e26d4718（32根2,911,768、深44、未決0）。これは各配分全体でなく「さらに3色がYに集まる」場合の除外である。
* [通常接線の角配分 (2,2,0) 除外](one_tangent_opposite_domino_elbows.md) 653c70e5780dee41f6bfe80f5d9f70619dfaea53、checker a9b179d83305c3b0021910f899765c2815f75ff7: 全32根1,380,200箱・深36・未決0を監査役も独立再現。
* [通常接線の (2,0,2) 全配置除外](one_tangent_top_gap_dominoes_excluded.md) 04e0af73310c61d66b3b4f308e48766e966a2792（blob a6b722d8a82932f5c2d96d65f1a7b985c83aec1e）。[32行](tangent_top_gap_dominoes_all_runs.txt) 0e438e01f13d2311f70a49fdf395facf2eb715ea。24根basic 8cc56d6445d930702b4330984b95e0ed1b2288fe、6根packet c036e141111da195797e08c9b6c6d1651afccd19、2根named terminals 5233a5a275c2c50db67493cf05a459127725d9dc、計14,034,486箱・深39・未決/stack 0。第三色がYにある仮定も対辺接触仮定も不要。上の744333c2にはnamed terminalなし（24 basic+8 packet）でも14,064,364箱すべて消えた短い別証明と全8行あり。独立監査を依頼済。著者実行を独立全再実行と呼ばないこと。
* よって**通常接線の場合は全材が少なくとも1つの真square角に実接触し、選択個数の可能性は (1,2,1), (1,1,2), (2,1,1) だけ**。各材が専有真角をもつという結論ではない。選んだblockや個数に含まれない追加の実所有・境界接触は許される。
* [両タグの初代rim packet forestと交差予算](first_rim_packet_forests_and_crossing_budget.md) 0c846d84451b58e98b6d5dc666da48cf3e97c37f、監査役が論証を独立確認。[全物理seam中、唯一のJordan曲線は真rim](full_physical_seam_has_only_the_true_rim_cycle.md) 09e864dcd7559cc8fc7ab0572ed3e0d45dca08b1、固定/枝6,596字一致、独立監査依頼済。後者は本問題の既存全wild帰着のまま両ホスト・任意の辺数に適用。任意世代の**実**frontier線分の合併はrimの一点でも欠けばforest。角や凸maskの単なる交叉から実frontierは得られない。

## 2. 屋根 (1,2,1)：部分のみ

この順番では \(I\) が \(B\)、\(K\) が \(C,D\) と屋根の辺全体、\(P\) が \(A\)。コードの物理ラベル順は **0=P、1=K、2=I**（(2,0,2)の0,1と入れ替わる）。他2頂点はopen square。\(K\) の頂点高さ \(h>0\)。roof全体を含む60°coneは真上の方向を含むので \(y<h\) には出ない。一方 \(I\) は \(x\ge a+y/\sqrt3\) にあるため、\(0<y<h,\,0<x<\min(1,a+y/\sqrt3)\) はすべて真の \(U_P\)。閉包した台形も \(A_P\) に入る。上の09e864dc §4で、この領域に沿って \(I\) の60°斜腕の物理prefixが \(P\) と共有され、逆 \(P\) で120°の追加seam腕が得られる。**この追加腕を用いたcomplete checkerは作っていない。**

[基礎のroof packetチェック](check_tangent_roof_packet_forest.js) ff39d07f5aa4945efcfb1ca6d63bc4eb532c4d03、blob 236ae6f3841a22b397d384969762d245daa9908c。元ファイルを変更せずに使う。1行は [config, visited, depth_survivors, maximum_depth, node_types, pending_stack, open_examples]、config=[sign0,sign1,sign2,1,quarter]。次の**21根**がこの基礎版で済み。最後の1根は後記の台形強化版。退出後にバックグラウンドでCPUを消費する仕事は残していない。

```
[[1,1,1,1,0],1845,0,18,[922,260,485,178,0,0,0,0,0,0],0,[]]
[[1,1,-1,1,0],2169,0,17,[1084,285,547,253,0,0,0,0,0,0],0,[]]
[[1,-1,1,1,0],4095,0,19,[2047,432,1244,372,0,0,0,0,0,0],0,[]]
[[1,-1,-1,1,0],3009,0,21,[1504,361,761,383,0,0,0,0,0,0],0,[]]
[[-1,1,1,1,0],39495,0,29,[19747,936,15192,2997,0,0,274,0,1,348],0,[]]
[[-1,1,-1,1,0],617853,0,35,[308926,11292,183753,46854,0,1,28105,6474,885,31563],0,[]]
[[-1,-1,1,1,0],22761,0,29,[11380,554,9237,1550,0,0,0,0,0,40],0,[]]
[[-1,-1,-1,1,0],1007337,0,50,[503668,16576,318984,41621,0,0,12759,1166,17078,95485],0,[]]
[[1,1,1,1,1],68221,0,29,[34110,1498,28651,3502,0,0,2,302,131,25],0,[]]
[[1,1,-1,1,1],906923,0,38,[453461,11299,229611,86168,0,0,30861,31051,7254,57218],0,[]]
[[1,-1,1,1,1],118197,0,33,[59098,1339,47538,9663,0,0,137,326,74,22],0,[]]
[[1,-1,-1,1,1],637161,0,37,[318580,6114,198842,51147,4,0,26726,6645,651,28452],0,[]]
[[-1,1,1,1,1],3287,0,23,[1643,389,892,363,0,0,0,0,0,0],0,[]]
[[-1,1,-1,1,1],3645,0,23,[1822,427,947,449,0,0,0,0,0,0],0,[]]
[[-1,-1,1,1,1],4321,0,22,[2160,523,1159,479,0,0,0,0,0,0],0,[]]
[[-1,-1,-1,1,1],4055,0,22,[2027,504,847,677,0,0,0,0,0,0],0,[]]
[[1,1,1,1,2],3293219,0,43,[1646609,24032,974291,555963,0,0,4071,871,20102,67280],0,[]]
[[1,1,1,1,3],234955,0,38,[117477,4875,84347,27226,0,0,421,24,12,573],0,[]]
[[1,1,-1,1,3],472915,0,39,[236457,9770,122890,66676,0,9,2428,114,21853,12718],0,[]]
[[1,-1,1,1,3],154881,0,33,[77440,3668,57880,14373,5,5,239,39,986,246],0,[]]
[[1,-1,-1,1,3],535951,0,41,[267975,10813,136886,52941,0,0,25547,996,433,40360],0,[]]
```

Trapezoid-enhanced complete row:
```
[[1,1,-1,1,2],3393969,0,40,[1696984,25270,1296143,129177,21,62,96913,46068,77089,26242],0,[]]
```

従って **22/32根が著者で閉じ、次の10根が未認証**（10個に反例を得たという意味ではない）。

```
[1,-1,1,1,2]
[1,-1,-1,1,2]
[-1,1,1,1,2]
[-1,1,-1,1,2]
[-1,-1,1,1,2]
[-1,-1,-1,1,2]
[-1,1,1,1,3]
[-1,1,-1,1,3]
[-1,-1,1,1,3]
[-1,-1,-1,1,3]
```

\((-1,+1,+1,1,3)\) の強化版では停止前に 2,000,000 nodes、depth45/open0/stack13 の途中点のみを確認。これは完走ではない。残りの根は開始済みでも空stackで完走した数表のないものを含む。必要なら完成済み22根に触れず各未完根を単独指定して再開する。

### 台形強化版の再構成

後記の小さなJSONは、固定ff39d07fの基礎ファイルに対する行編集データ [ゼロ起点開始行, 削除行数, 挿入する行配列]。このデータから台形版の全ソースを**文字単位で再構成チェック済**。探索コード本体・基礎論証は上の固定版から読む。新規1ファイルだけで完全な継続資料を返すためにここへ埋め込んだ。状態数の保存であって汎用外部ソフト依存はない。追加判定は上記の \(P\) 台形と既知seamの関係および包含・開競合検査で、8個の細い差分に必要箇所が揃う。改訂は屋根 mode=1 専用で、別順に転用する際は正規化を再検証すること。

例えばPythonで固定基礎ファイルを UTF-8 改行保持で読み分割し、編集を末尾から適用する：

~~~python
import json, pathlib
lines = pathlib.Path("check_tangent_roof_packet_forest.js").read_bytes().decode("utf8").split("\n")
# Copy the following JSON code block as roof-delta.json, with no other text.
for at, drop, add in reversed(json.loads(pathlib.Path("roof-delta.json").read_text())):
    lines[at:at+drop] = add
pathlib.Path("roof_trapezoid.js").write_bytes("\n".join(lines).encode("utf8"))
~~~

単独根のみを実行したい場合、再構成された本体の末尾のmain呼び出しを、同じソース中で `console.log(nrun([a,b,c,1,q],52,4000000))` に置換する。capに達した行は未完、深さを増やすなら元の返り値でdepth survivorsも確認。既報の22根を再実行する必要はない。途中の探索キューを保存・復元したとは主張しない。

```json
[[0,1,[]],[152,1,["  if(kind!==0||mode===0)seg(1,pre,0,K[0],[h,0],0,r[6]+2);seg(1,2,0,[h,0],K[1],r[6]+2,0,true);"]],[171,0,["","  // Under its named motion any compulsory rim segment maps to the physical seam.","  // A point mapped strictly into a unique other open material is impossible.","  function lost(tag,F){","   const tar=1-tag,eps=E[F.l]+max(F.ea,F.eb)+180;","   function vs(s,p){return s===1?[p[0],D-p[0],p[1],D-p[1]]:[p[1],(P*p[0]/D-p[1])/2,(P*(L-p[0])/D-p[1])/2];}","   function span(a,b,shift){","    let u=0,v=1;for(let e=0;e<a.length;e++){let l=a[e]+shift,h=b[e]+shift;if(l<0&&h<0)return null;","     if(l<0)u=max(u,-l/(h-l));if(h<0)v=min(v,l/(l-h));}return u<=v?[u,v]:null;","   }","   for(let i=0;i<3;i++)if(i!==F.l){ // own reverse lies on original host rim and cannot force open","    const p=cp(tar,i,...F.A),q=cp(tar,i,...F.B),e=eps+E[i]+100;","    let s=span(vs(tag,p),vs(tag,q),-e-80);if(!s)continue;","    let possible=[];for(let j=0;j<3;j++)if(j!==i){","     let v=span(vs(tar,cp(tag,j,...p)),vs(tar,cp(tag,j,...q)),e+E[j]+140);if(v)possible.push(v);}","    possible.sort((a,b)=>a[0]-b[0]);let u=s[0];possible.push([s[1],s[1]]);","    for(let [lo,hi] of possible){","     if(lo>u+1e-9){const t=(u+min(lo,s[1]))/2;","      if(t>=s[0]&&t<s[1]){","       const x=[floor(F.A[0]+t*(F.B[0]-F.A[0])),floor(F.A[1]+t*(F.B[1]-F.A[1]))],y=cp(tar,i,...x);","       if(dst(tar,i,...x)>e+40&&[(i+1)%3,(i+2)%3].every(j=>dst(tag,j,...y)<-e-E[j]-64))return true;","      }","     }u=max(u,hi);if(u>=s[1])break;","    }","   }return false;","  }","  if(k>=9)for(let tag=0;tag<2;tag++)for(const F of all[tag])if(lost(tag,F))return true;",""]],[200,0,[" "," function areaSuggestion(tag,level){","  // Every rejecting witness is rechecked at an integer point. The clipper only nominates a point.","  const shape=tag===0?V:K,s2=1-tag;","  const g=shape.map(x=>x.slice());","  function vals(e,pt){return e===1?[pt[0],D-pt[0],pt[1],D-pt[1]]:[pt[1],(P*pt[0]/D-pt[1])/2,(P*(L-pt[0])/D-pt[1])/2];}","  function plane(w,margin=0){const z=w([0,0]),x=w([D,0]),y=w([0,D]);return z.map((q,i)=>[(x[i]-q)/D,(y[i]-q)/D,q-margin]);}","  function cut(g,a,sgn=1){","   if(!g.length)return g;","   let out=[],p=g[g.length-1],u=sgn*(a[0]*p[0]+a[1]*p[1]+a[2]);","   for(let q of g){let v=sgn*(a[0]*q[0]+a[1]*q[1]+a[2]);if((u>=0)!==(v>=0)){const r=u/(u-v);out.push([p[0]+r*(q[0]-p[0]),p[1]+r*(q[1]-p[1])]);}if(v>=0)out.push(q);p=q;u=v;}return out;}","  function center(g){let x=0,y=0;for(let q of g){x+=q[0];y+=q[1];}return [floor(x/g.length),floor(y/g.length)];}","  const zz=[0,1,2].map(i=>plane(p=>vals(s2,cp(tag,i,...p))));","  function reg(g,ms,n,wit){","   if(!g.length)return false;","   if(n===ms.length){let p=center(g);return (tag===0?tri:sq)(...p)>8&&wit(p);}","   for(let a of ms[n]){const v=cut(g,a,-1);if(v.length&&reg(v,ms,n+1,wit))return true;}return false;","  }","  const clear=(a,err)=>a.map(v=>[v[0],v[1],v[2]+err+128]);","  const cutin=(g,a,e)=>{for(const [x,y,z] of a){g=cut(g,[x,y,z-e-128]);if(!g.length)break;}return g;};","  if(reg(g,zz.map((a,i)=>clear(a,E[i])),0,p=>[0,1,2].every(i=>dst(tag,i,...p)<-E[i]-40)))return 4+tag;","  if(level<2)return 0;","  const seq=[0,1,2].map(i=>[0,1,2].map(j=>j===i?[]:plane(p=>vals(tag,cp(s2,j,...cp(tag,i,...p))))));","  function force(i,p){","   if(dst(tag,i,...p)<=E[i]+40)return false;","   const y=cp(tag,i,...p);","   for(const m of [(i+1)%3,(i+2)%3])if(dst(s2,m,...y)>=-E[i]-E[m]-96)return false;","   return true;","  }","  for(let i=0;i<3;i++)for(let l=i+1;l<3;l++){let G=cutin(cutin(g,zz[i],E[i]),zz[l],E[l]);if(!G.length)continue;","   let ms=[];for(const m of [i,l])for(const j of [(m+1)%3,(m+2)%3])ms.push(clear(seq[m][j],E[m]+E[j]+40));","   if(reg(G,ms,0,p=>force(i,p)&&force(l,p)))return 6+tag;","  }","  return 0;"," }"]],[202,0,[""," function roofPhysical(){","  // K's 60-degree triangle, containing the complete top side, lies above y_K.","  // I lies in x >= a + y/sqrt(3). Their complement inside the square belongs to P=0.","  const ht=lo[3],aa=lo[6],u=floor(D*D/(P+1))-8;","  const box=[[0,0],[aa,0],[min(D,aa+floor(u*ht/D)),ht],[0,ht]];","  for(const q of box)if(dst(1,0,...q)<-E[0]-32)return true;","  if(k<6)return false;","  for(const q of box)if(blk(1,0,...q,8,k<15?2:k<25?4:6,false))return true;","  // For points on any named actual segment in the TRIANGLE, its image by P cannot","  // be in the open trapezoid (the source point would then belong to U_P).","  function forced(x,e){const p=cp(0,0,...x),err=e+E[0]+80;","    return min(p[0],D-p[0],p[1],ht-p[1],(aa-p[0]+p[1]*u/D)*.75)>err+32;}","  function st(z,w,e){","   const a=cp(0,0,...z),b=cp(0,0,...w),err=e+E[0]+160;","   const vals=y=>[y[0],D-y[0],y[1],ht-y[1],.75*(aa-y[0]+y[1]*u/D)];","   const a0=vals(a),a1=vals(b);let lo=0,hi=1;","   for(let j=0;j<5;j++){let x=a0[j]-err,y=a1[j]-err;if(x<0&&y<0)return false;","    if(x<0)lo=max(lo,-x/(y-x));if(y<0)hi=min(hi,x/(x-y));}if(hi<=lo)return false;","   const t=(lo+hi)/2;return forced([floor(z[0]+t*(w[0]-z[0])),floor(z[1]+t*(w[1]-z[1]))],e+10);","  }","  // All three true triangle sides are seam, even their unassigned portions.","  for(let i=0;i<3;i++)if(st(V[i],V[(i+1)%3],8))return true;","  // For each definite interior physical kernel/seed, monitor its compulsory closed image.","  for(let i of [1,2]){","   for(let j=0;j<3;j++)if(i!==j){const n=max(0,D-rr[j][i]-6),b=[floor(V[i][0]+n*(V[j][0]-V[i][0])/D),floor(V[i][1]+n*(V[j][1]-V[i][1])/D)];if(st(V[i],b,10))return true;}","  }","  return false;"," }",""," if(roofPhysical())return 2;"]],[293,0,[" if(k>=8&&G===G0)for(let st=0;st<2;st++){const hit=areaSuggestion(st,k>=14?2:1);if(hit)return hit;}"]],[346,1,[" let fixed=[];for(const [i,k] of names)fixed.push(...trg(i,K0[k]));fixed.push(...trg(pre,VY));fixed.push(...trg(0,[[0,0,0],Y[1]]),...trg(0,[[0,6,1],Y[1]]));"," {const e=floor(D*D/(P+1))-8;","  if(b[6]+e*b[3]/D<=D){const m=trg(0,[[0,6,1],Y[1]]);for(let j=0;j<3;j++)m[j][4]+=Norms[0][j][0]*e/D;fixed.push(...m);}","  if(a[6]+e*a[3]/D>=D)fixed.push(...trg(0,[[D,0,0],Y[1]]));"," }"]],[373,5,[" const p=process.argv.slice(2);if(!p.length||!['0','1'].includes(p[0])||p.length>3||(p[1]!==undefined&&!['-1','1'].includes(p[1]))||(p[2]!==undefined&&!['0','1','2','3'].includes(p[2])))throw Error('usage: node program.js mode [first-sign] [free-quarter], mode 0 = (1,1,2), mode 1 = (1,2,1)');"," const mode=Number(p[0]),heads=p[1]?[Number(p[1])]:sgs,qs=p[2]?[Number(p[2])]:[0,1,2,3],total=Array(10).fill(0);let num=0,n=0,depth=0,bad=0;"," for(let a of heads)for(let q of qs)for(let b of sgs)for(let c of sgs){const cfg=[a,b,c,mode,q],o=nrun(cfg,52,2750000);","  console.log('ROOT',JSON.stringify([cfg,o[0],o[1],o[2],o[3],o[4],o[5]]));num++;n+=o[0];depth=max(depth,o[2]);bad+=o[1]+o[4];o[3].forEach((v,i)=>total[i]+=v);}"," console.log('TOTAL',JSON.stringify([num,n,depth,bad,total]));if(bad)process.exitCode=1;"]]]
```

## 3. それ以外の正数配分・真正対辺・角

* (1,1,2) は先行 \(P\) がwestern full bar；(2,1,1) は \(I\) が \(YBC\) （閉じた東elbow）を持つ。公開済みtriple-at-\(Y\) 計算の無条件転用は不可。E正数型の一般チャートは他2材の両方向が自由で、既消去の「Kが\(Y\)にいて西向き」等の偏りを残さないこと。
* source R16/R34 のJordan・connected regular core帰着は壊さない。topology/leadのremote別結果は各々の仕事の固定稿を優先し、ここで独自に完了宣言しない。単一普通接線当人のremoteを含む有無は (2,0,2) 論証の補助仮定ではない。
* 真square角と普通接線の共線prefixをつなぐ簡約：2タグの支持線・向きが一致し共通始点から始まる同材の実prefixがそれぞれ長さ \(s,t\) なら、両方で \(\max(s,t)\) を同じswitchに選べる（残る次材のsuffixを縮めるだけ）。端 \(B\) を超えてtargetが曲がる場合はsourceを \(B\) まで拡張して止める。離れた再接触を排除していないときに「最後に物理的にtouchする点」を使わず、最大の完全prefixを使う。この相関を除いただけの緩いsolverを必要十分と呼ばない。

この交代で独立監査の全再実行中のものを停止・完了と見なさない。上記は本研究員が固定確認した部分の引継ぎである。
