# 正多角形間の最小分割合同 — Round 03：円弧残余の除去と五角形―六角形の4ピース同値性

2026-12-13 JST。閉 Jordan 円板による厳密な閉被覆、内部の対ごとの素性、個別等長変換（鏡映を含む）。一般境界の整長性・面積零・微分可能性を仮定しない。

## 0. 結果と未解決範囲

**PH56-POLY.** 等面積の正五角形と正六角形の任意の4ピース Jordan 証人は、元の全個別等長変換を保持した4ピース多角形証人に置換できる。従って d_J(5,6)<=4 iff d_poly(5,6)<=4。負 Euler 補曲面が存在する全場合を、非存在または離散局所ホロノミーへ帰着させる。証明は §2–3。4ピース証人の存在は主張しない。既存の範囲は 4<=d_J<=d_poly<=7 であり、5ピース上界は仮定しない。

**PENT-TRIPOD / PENT-RECT.** 一辺1の正六角形と等面積の正五角形に、長さ1の120度三叉路、または sqrt(3) × 1/2 の長方形は（任意の平面等長変換を許しても）収まらない。後者は正六角形の対向する平行外周帰還根に対する新しい幾何障害。

**DISK-WORD（任意の枚数、一般単純多角形親）.** 真の丸い円板ピースを任意個含む Jordan 証人に対し、円板でないピースの実際の運動を保持し、円板ピースの運動だけを変更できる。変更後、基準とした非円板運動の逆を施した相対運動群は非円板運動だけで生成される元の部分群に一致する。全ての閉ピース集合と両配置の閉被覆を保持する。同半径円板の対応を交換することを許す。証明は有限選択された円弧の符号付き角度長保存。共通中心を全体に仮定せず、一般 Jordan 境界長を測らない。

**DISK-PROPER.** 異なる正多角形の任意の Jordan 証人について、非円板運動だけが生成する正規化相対群の閉包が全平面平行移動群を含まなければ同数以下で多角形化できる。特に4ピース証人に丸い円板が2個以上あれば同数多角形化できる。丸い円板が1個で他の3個の線形部が同じ場合も同様。非円板相対群に共通固定点があれば、異なる正多角形の元の証人自体が存在しない。

本稿は (3,6),(4,6),(4,8) の無条件の最小値同値性を完成していない。局所円弧一般（全円板でない弧交換）を DISK-WORD で消去できるとは主張しない。新しい厳密最小値差の反例は未構成。Round 03 の中断前の報告のうち (5,6) の証明を全ケース再構成し、円板運動再割当てを完全な形で記録した。正方形―正八角形の追加排除は追補 §§7–8 で完成証明を記録する。

## 1. 固定入力

本研究の [R01](https://github.com/tara-sooo/math/blob/b222708095de65dd7d7ba71ac3fa031bed6dc42b/research/regular-polygon-dissection-equivalence/ROUND-01.md) REGULAR-NO-CENTER, PROPER-CLOSURE-POLY, J-ANGLE-STAB と [R02](https://github.com/tara-sooo/math/blob/142df0dd300706ca492ffbad31cee9a1778f2ee6/research/regular-polygon-dissection-equivalence/ROUND-02.md) §§2,6–8 の外周台帳、RANK2-HOL、TWO-FLAT-R2、LOCAL-TANGENT-FINITE、STAB-CENTER-MODULE を使用する。

- [一般下界 R01–09 固定点](https://github.com/tara-sooo/math/tree/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds)（以下 B1–B9）。[B1 §§1–2](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-01.md) ANGLE/EULER、有限外周帰還、DIAM、no-cross、[B2 §§1,6,9](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-02.md) TF/SCV/TFL、(5,6) の3ピース排除、OCTB、[B3 §1](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-03.md) BETA,CB、[B5 §7](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-05.md) CLASS3、[B7 §§1.2–1.4](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-07.md) HSTAR,HPAIR,PARHEX の実在端点追跡・区間対の論証。HSTAR の最終半径評価は七角形以上用であり、五角形については本稿で置換する。
- [正多角形一般理論 R01–08](https://github.com/tara-sooo/math/tree/f38a5fa05cf49110997a1d8f084502750e80b929/research/regular-polygon-dissection-theory)、とくに [R05 §§2–3](https://github.com/tara-sooo/math/blob/f38a5fa05cf49110997a1d8f084502750e80b929/research/regular-polygon-dissection-theory/ROUND-05.md) GAP,LHP,LOW-POLY と [R08](https://github.com/tara-sooo/math/blob/f38a5fa05cf49110997a1d8f084502750e80b929/research/regular-polygon-dissection-theory/ROUND-08.md) C12。
- [独立研究 R01–02](https://github.com/tara-sooo/math/tree/76eeb30042e5350bd4fd1e60cf5b92a0e7fc2f1b/research/regular-polygon-dissection-independent)。R02 §§4–6 HALF-CENTER、SH-STRIPE、SH5-TRANS を既知結果として区別する。純並進 (4,6) の4ピース多角形化を新発見とは数えない。
- [一般同値性 R01–08 固定点](https://github.com/tara-sooo/math/tree/1379a5e0b6c501a196ddf05297258a875862c086/research/curved-polygonal-dissection-equivalence)、特に [R03 §§2–5](https://github.com/tara-sooo/math/blob/1379a5e0b6c501a196ddf05297258a875862c086/research/curved-polygonal-dissection-equivalence/ROUND-03.md) BALANCE,DISK-3,TWO-ACTIVE-CIRCLE、R05 CONE-REMOVE。本稿 §4 は R03 の円トレースを有限選択により強化する。
- [一般同値性 R10](https://github.com/tara-sooo/math/blob/f9e4bc4e54f4c291c7938fa6efaea1f0fe159eaf/research/curved-polygonal-dissection-equivalence/ROUND-10.md) CONVEX-UNIVERSAL,DIAMETER-KEEP,BUDGET-EXPOSED-TAG。一般上界は同数上界ではない。
- [凸同値性 R04](https://github.com/tara-sooo/math/blob/f2a164657b2df59b279ee6c4537c67da1ab860b9/research/convex-polygon-dissection-equivalence/ROUND-04.md) RATIONAL-78,CONVEX-13,KNESER-CENTER。独立頂点だけでなく有理座標による運動強制が存在するが、共通中心であるその実在 Jordan 証人を正多角形へ直接移植することは R01 により不可能。

既存の定理を明示的な紙上前提として利用する。外部文献の網羅探索、第三者査読、Lean 形式化は行っていない。

## 2. 五角形の幾何補題

### 2.1 寸法と根の資源

六角形辺長を1とする。面積 A=3sqrt(3)/2。等面積五角形の辺長 L、内接円半径 a、外接円半径 R_P、直径 D_P は

    L²=6sqrt(3)tan(pi/5)/5,
    a²=3sqrt(3)/(10tan(pi/5)),
    R_P²=3sqrt(3)/(5sin(2pi/5)),
    D_P²=12sqrt(3)sin(2pi/5)/5.

1<L<2（単位辺長正多角形の面積単調性と tan(pi/5)<1）。D_P<2：sin²(2pi/5)=(5+sqrt(5))/8 なので 27sin²(2pi/5)<25 は sqrt(5)<65/27 から従う。

従って六角形の対向頂点を一つの owner が含むことは不可能。六角形の閉外周 root-to-root 弧は高々3個の連続 tip を含む。六角形の真の外周 root 数 J_H、split tip 数 s_H、open root 数 B_H について

    J_H=B_H+s_H>=2,
    6+s_H<=3J_H.                                  (HROOT)

特に全六角形 tips が unsplit なら少なくとも2 open roots が必要。ちょうど2個なら対向する開辺上にある。さもなければ一つの root-to-root 弧に4個以上の連続 tip が入る。これは added cut の数ではなく真の root に対する主張である。

五角形の refined flat 数 W_P は少なくとも1。実際、分割されない whole long sides は長さ L の別の whole long side としか pair できず、その個数は偶数。従って refined flat を持つ五角形の辺数は奇数。W_P=1,2 の場合は分割された長辺はちょうど一本で、W_P=3 の場合は一本または三本。no-cross では 5+W_P,6+W_H はともに偶数。

### 2.2 PENT-TRIPOD

長さ1の3本の腕が120度で交わる三叉路の端点は、外接円半径1の正三角形である。この三角形は等面積五角形に入らない。

証明。五角形の外向き単位法線を n_j (j=0,...,4)、順に72度ずつとする。三角形の中心を原点とし頂点方向を 0,120,240 度とする。五角形の5法線の角度を120度で割った剰余は間隔24度だから、頂点方向の一つからの角度が delta in [-12,12] 度である法線を n_0 に選べる。三角形側も回転対称性でその頂点を0度に取る。c=cos36度 とすれば

    2c n_0+n_2+n_3=0.

法線 n_0,n_2,n_3 における三角形の支持関数はそれぞれ少なくとも cos(delta), cos(24度+delta), cos(24度-delta)。五角形に含まれるためには、並進を消去した加重支持距離の不等式

    a >= ((c+cos24度)cos(delta))/(1+c)

が必要。c>0.8,c<0.81,cos24度>0.86,cos12度>0.95 から右辺は 0.95*1.66/1.81 >0.87。一方 §2.3 で a<0.8458 を厳密に確認する。矛盾。QED.

**適用 HSTAR-5.** pure hexagon-tip disk (六角形 tips 3、flat 0、反対 cap の頂点なし) は、全ての incident exterior intervals が whole side なら不可能。B7 §1.2 の追跡のうち、三つの unsplit 120度 sector を反対 cap の唯一の trivalent branch へ運び、その三つの実在帰還リンクが各長さ1の腕を与えるまでの証明を使用する。ここで六角形側資源0、五角形側資源1（ANGLE/EULER）。B7 の最終外接円半径による矛盾は五角形に適用しない。代わりに上の PENT-TRIPOD が三叉路を排除する。

### 2.3 PENT-RECT

sqrt(3) × 1/2 の長方形が等面積五角形に入ると仮定する。長方形中心を原点、長辺方向を水平とし、半辺長を A_0=sqrt(3)/2, B_0=1/4 とする。支持関数は A_0|cos theta|+B_0|sin theta|。法線の剰余 modulo 180度 は間隔36度なので水平軸から18度以内の法線がある。長方形の中心対称性、鏡映、五角形の法線の並べ替えにより、実際の法線 n_0 の角度を theta in [0,18度] としてよい（n_0 が負の水平軸寄りなら長方形を180度回転して座標を選ぶ）。

c=cos36度,s=sin36度。n_2,n_3 は n_0 から ±144度、2c n_0+n_2+n_3=0。三つの支持関数を正係数で足し、並進を消去すると

    a >= F(theta)
       = ((sqrt(3)c+s/4)cos(theta)+(c/4)sin(theta))/(1+c).

全区間で F>0 かつ F''=-F<0（ラジアン変数）だから最小値は端点で達成される。以下の有理数境界で両端を厳密に評価する。

    0.80901<c<0.80902,
    0.58778<s<0.58779,
    1.73205<sqrt(3)<1.73206,
    cos18度>0.95105, sin18度>0.30901.

これらは c=(1+sqrt(5))/4, s=sqrt(10-2sqrt(5))/4 と 2.23606<sqrt(5)<2.23607、半角公式から平方比較で得られる。小数はすべて有限有理数として使う。具体的な有理数比較は

    (1.73205*0.80901+0.58778/4)/(1+0.80902)>0.8484,
    ((1.73205*0.80901+0.58778/4)*0.95105+
       0.80901*0.30901/4)/(1+0.80902)>0.8484,
    3*1.73206*0.80902/(10*0.58778)<0.8458².

最後は a²=3sqrt(3)c/(10s) の上界。従って a<0.8458<0.8484<min F。矛盾。QED.

**HROOT-PAR.** 全六角形 tips が unsplit、ちょうど2 true open roots が対向する辺にあって、その二辺の各 proper interval が同辺内 self-pair（逆順）されるか、相互に parallel-pair（逆順）される場合、五角形へ収まる Jordan 証人は不可能。self-pair なら両根はそれぞれ辺の中点。parallel-pair なら対向辺の cyclic fractions は相補（逆順）である。六角形の対向辺を水平、y=±sqrt(3)/2, x in [-1/2,1/2] とすると、両根の x 座標は同じ x_0。一つの root-to-root owner は両根と左の3 tips、他方は両根と右の3 tips を含む。各凸包は幅 x_0+1/2 または 1/2-x_0、高さ sqrt(3) の長方形を含む。一方の幅は少なくとも1/2。owner の像が凸な五角形に入るならその凸包の像も入る。PENT-RECT に矛盾。owner 自身の凸性は仮定しない。

## 3. PH56-POLY：負 Euler 全ケース

### 3.1 台帳と圧縮帰還

五角形を P cap（長辺）、六角形を H cap（短辺）とする。R=6。各補曲面の tip 数を t,v、物理資源を p,q、refined flat 数を w とし、B1 ANGLE/EULER を使用する：

    delta=q-p=2t/5-v/3 in Z,
    2chi=t+v+w-p-q, sum p=sum q=6.

t=0 or5、v=0,3,6。全五角形 tips を含む唯一の補曲面を Y と呼ぶ。Y の w は奇数、他の tip-bearing component の w は偶数。tip-free component の w は正の偶数、chi<=0。g0=tip-bearing components 数、h=tip-free components 数、W=sum w、f=W-2h とすると

    beta_tot=sum(1-chi)=g0+1/2-f/2.                (BETA56)

g0<=3。負 Euler 成分があれば beta_tot>=2。可能な (g0,f,beta_tot) は

    (2,1,2), (3,1,3), (3,3,2).

g0=2 の tip 分割は Y=(5,0) と Z=(0,6)、または Y=(5,3) と Z=(0,3)。g0=3 では Y=(5,0), H_1=(0,3), H_2=(0,3)。

以下、tip-free w=2 の flat を regular と呼び、B3 CB に従い、その flat で連続した cross returns を圧縮する。圧縮した block は各 cap の一つの full side 内で等長、長さ<=1<L、両端は真の tips または exceptional flats（regular でない flats）。長辺の二つの tips を両端とする block は不可能。block の端点は相手側でも同じ補曲面に属する。pure-cap component の頂点を cross endpoint に使えない。mixed disk が一方の cap にただ一つの頂点を持つなら、その頂点の両側の区間は cross（SCV）。それが exceptional vertex なら圧縮後も別々の2 blocks が接する。

tip-free w=2 component は二つの flats のうち一方で cross が起こるなら、各 cap に一つずつ flat があり両方が同じ endpoint circuit に属し、各 flat の両側が cross（B2 TFL）。これを圧縮で消すと cross pair 数 C が1だけ減る。mixed w=2 component に cross が無ければ二つの flats は別々の境界回路にある（回路の cap 切替には cross が必要で、その component の全頂点は二つだけ）。特に **mixed w=2,chi=-1,no-cross at its flats** なら本研究 R02 TWO-FLAT-R2 により離散局所群。以下ではこれを「安全な A」と呼ぶ。その component の R は有限、他が LOW-POLY 型なら全体固定運動多角形化。

全実在 return intervals の数は各 cap で辺数+refined flat 数。従って

    C = 5+W_P = 6+W_H mod 2.                    (CPAR)

圧縮 block 数を C_b とし、C と区別する。下記で regular A が唯一なら C=C_b または C_b+1。pure A では後者はない。

一つの pure H_i=(0,3) disk w=0 は q=0,p=1。従ってその六角形 tips は unsplit、全 incident intervals が whole なら HSTAR-5 で矛盾。より一般に H_i disk w=2 は q=1,p=2。ここで p,q は五角形・六角形側の順。

beta_tot=2 で負 Euler があれば唯一の chi=-1 component、他はすべて disks。従って h<=1。h=1 なら唯一の tip-free component A が負。以下すべてこの区別を保つ。

### 3.2 g0=2,f=1,beta_tot=2

Y の w=1、Z の w=0、h=0 または1。

**h=0,W=1.** W_P>=1 より sole flat は五角形上。L!=2 なので B1 §2.3 により no-cross。Y,Z が pure tips に分かれる場合、全 component は pure cap で X が連結であることに矛盾。Y が mixed tips の場合、no-cross なので mixed Y は nondisk、Z は pure H3 disk。W_H=0 より HSTAR-5。

**h=1,W=3.** A は w=2 の唯一の負 component、Y,Z は disks。

Y が pure pentagon tips の場合：
- Y の flat が H 上なら、exceptional long flat が無いので CB により no-cross。しかし Y は mixed disk、矛盾。
- Y の flat が P 上なら、全 exceptional 頂点が pure-cap disks に属す。A の flats は regular、従って no-cross。X の連結性には A mixed が必要だが、その場合 W_P=2,W_H=1、CPAR と矛盾。

Y が mixed tips (5,3) の場合：
- Y の flat が H 上なら E_L=0 で no-cross、mixed disk に矛盾。
- Y の flat が P 上で A が pure P なら W_H=0、Z の H3 disk は HSTAR-5。
- A が pure H なら W_P=1。mixed Y disk のため cross が必要。一本の長辺の二つの proper intervals は両方 cross でなければならない（他の proper long intervals がなく、片方だけは対にできない）。短辺側に cross を終端できる exceptional flat はなく、A の regular flats は pure なので cross 不可。よって二本とも whole short sides に対応し L=2、矛盾。
- A が mixed なら sole H flat は A のもの。そこが cross であればその short side は regular flat を挟んで全体が一つの圧縮 block となり、端点の H tips は Y に属する（Z は pure cap）。従って Z の3 tips に incident な intervals はすべて whole、HSTAR-5。A の flats に cross が無ければ安全な A、所望の多角形化。

これで g0=2 全場合。

### 3.3 g0=3,f=1,beta_tot=3

Y w=1、H_1,H_2 w=0、全 tip-free components は w=2。全六角形 tips は pure cap components にあり、短辺側の exceptional endpoint は Y の flat が H 上にあるとき一個だけ。後者なら長辺側に exceptional flat 無し。従って常に no-cross（CB または非退化 block に必要な二端不足）。

Y の flat が P 上なら全 tip-bearing groups は pure cap。X の連結性には mixed tip-free component が少なくとも一つ必要。W_H が偶数であるから mixed tip-free components の個数は偶数（pure H は2 flatsずつ）。従って少なくとも2個。各々 beta>=1。負 Euler があるなら beta_tot=3 より、唯一の負 component はそのうち一つ、beta=2、他方 beta=1、残りは tip-bearing disks。負 component は安全な A。これ以外は負 Euler が無いか予算超過。

Y の flat が H 上なら Y は mixed nondisk、beta_Y>=1。W_P は奇数なので mixed tip-free components の個数は奇数、少なくとも一つ。負 Euler があるときの予算3は、Y と一つの mixed A が (beta_Y,beta_A)=(1,2) または (2,1) で使い切る。他の H_1,H_2 は disks、他の tip-free components はない。前者では安全な A。

後者では Y が負、A は annulus（mixed no-cross、2境界回路）。W_P=1,W_H=2。H_1,H_2 の q=0 より六角形 tips は全て unsplit。HROOT により二つの H flats はともに真の open roots、対向辺にある。Y と A の各 H 回路は sole flat の singleton 回路（no-cross）である。各対向辺の二 proper intervals は逆順 self-pair、従ってその辺の二 tips は同じ H_i の回路に属する。B7 HPAIR の端点所属パリティで矛盾：対向辺を 0--1 と 3--4、各三-tip class を U,V とすると、0,1 が U、3,4 が V、2,5 は一つずつ U,V。残り4 whole edges に UU,VV がちょうど一本ずつなので対応する同型の whole partner が無い。この論証は no-cross から whole H edges が H 内で pair するので、H が短い側でも有効。

### 3.4 g0=3,f=3,beta_tot=2：Y が3 flatsを持つ場合

w(Y)=3,w(H_1)=w(H_2)=0。h=0 or1。a_0 を Y の3 flats のうち H 上にある個数とする（§2 の半径 a とは別）。全 H tips は pure cap components にあり、short block の両端はこの a_0 個の exceptional H flats のみ。A があるときその二 flats は regular。

**h=0,W=3.**
- a_0=0：全 component pure cap、no-cross、X 非連結。
- a_0=1：short block の二端不足で no-cross。mixed Y は負 component、H_1,H_2 は disks で全 hex tips unsplit。しかし W_H=1 では HROOT に反する。
- a_0=2：W_P=1。short block は高々一本。もし cross があれば唯一の分割長辺の二 proper intervals が共に cross、圧縮無しで C=2 となり矛盾。よって no-cross、Y は負、H_i は disks。W_H=2 で全 hex tips unsplit だから対向する真の open roots。両 H flats が別々の Y 境界回路なら、各々 singleton 回路なので前節 HPAIR。両 flats が同じ回路なら、B7 PARHEX の実在端点論証を適用する：同辺 self-pair は逆順なら singleton を作り、同順なら flat と tip を同じ回路に入れるので不可能。二分割辺間の parallel pairing に限られ、flat-to-flat,tip-to-tip。対向辺 0--F--1 と 3--G--4 で 0~3,1~4 の型は残り4 whole edges の UU,VV 各1本というパリティ矛盾。従って 0~4,1~3 の型、逆順平行対である。HROOT-PAR により長方形が五角形に入らず矛盾。
- a_0=3：W_P=0 不可能。

**h=1,W=5.** A は w=2 の負、全 tip groups disks、hex tips unsplit。
- a_0=0：no-cross。Y は pure P、連結性には A mixed が必要。しかし W_H=1 で HROOT に反する。
- a_0=1：short block の二端不足、mixed Y disk に矛盾。
- a_0=2：mixed Y disk のため C_b>=1、short endpoints の二個制約から C_b=1。その short block は二つの Y flats を同一 full side 上で結ぶ。A が pure P なら W_H=2、両 flats が唯一の真の open roots でなければならないので対向辺上にあるべき。矛盾。A が pure H なら W_P=1、C=C_b=1 が CPAR に反する。A が mixed なら W_H=3 で C 奇数、C_b=1 より C=1。A の flats は cross しないので安全な A。
- a_0=3：E_L=0、mixed Y disk に矛盾。

### 3.5 g0=3,f=3,beta_tot=2：H_1 が2 flatsを持つ場合

w(Y)=1,w(H_1)=2,w(H_2)=0（H_1,H_2 の交換でよい）。h=0 or1。b=1 if Y の flat が H 上、そうでなければ0。a_1 は H_1 の flats のうち P 上の個数、0,1,2。

6個の (a_1,b) を調べる。H_2 は常に pure H cap で、cross endpoint は置けない。A があるときのみ regular flats を圧縮する。

**(0,0).** Y,H_1,H_2 がすべて pure cap、圧縮 cross 不可。h=0 なら X 非連結。h=1 では A mixed が必要だが W_H=3 となり no-cross パリティに反する。

**(0,1).** E_L=0 で no-cross。h=0 なら W_P=0 不可。h=1 なら Y mixed disk に矛盾。

**(1,0).** Y は pure P、long block の許容端点は H_1 の sole pentagon flat ただ一つ。no-cross。h=1 なら H_1 mixed disk に矛盾。h=0 なら W_H=1 で no-cross パリティに矛盾。

**(1,1).** H_1 の P flat を x、Y の H flat を z とする。long block は x と Y の pentagon tip を結ぶしかない（2 long tips は長さ L>1 のため不可）。Y,H_1 のうち少なくとも一方は disk。Y disk なら z の両側に二本の short blocks、従って双方の long blocks は x に接する。H_1 disk なら x の両側に二本の long blocks、他端の Y tip は唯一の Y の H vertex z に対応する。いずれも二本は長辺側で x のある full side 全体を覆う（外端は真の tips、途中 regular flat の圧縮は可）。長さ和 L。短辺側で双方 z の両側にあり同一 full short side 内、長さ和<=1。矛盾。

**(2,0).** Y pure P。long block の端点は H_1 の二つの P flats x,y のみ。高々一本。h=0 なら W_P=3、CPAR より C 偶数、よって no-cross。mixed H_1 は負、H_2 disk、W_H=0 なので HSTAR-5。h=1 なら mixed H_1 disk から C_b=1。A pure P なら W_H=0 で H_2 の HSTAR-5。A pure H なら W_H=2、C=C_b=1 が CPAR に反する。A mixed なら W_H=1 で C 奇数、C_b=1 だから A で cross はなく、安全な A。

**(2,1).** Y の H flat を z、H_1 の P flats を x,y。hex tips のうち cross endpoint に使えるのは H_1 の3 tips のみ。pentagon の cross block は、Y tip と x または y を結ぶもの（相手は z と H_1 の tip）、または x と y を結ぶもの（相手は H_1 の二 tips、長さ1）に限られる。Y が disk なら z の両側に必ず二本の short blocks があり、その外端は H_1 の真の hex tips、従って長さ和1。x-y 型の block は高々一本。

- h=0: W_P=2,W_H=1。分割長辺は一本。Y が disk なら C>=2、CPAR で C 奇数、長辺の proper intervals が3本しかないので C=3。すべての長辺 proper intervals の長さ和 L は短辺側の二本の z-adjacent intervals（合計1）と一本の whole short side（長さ1）の和2に等しくなり L<2 に矛盾。Y が負なら H_1,H_2 は disks で q=1,0。hex split tips は高々1、open roots は sole flat z に限られるので B_H<=1。HROOT の 6+s_H<=3(B_H+s_H) に反する（右辺との差は 6-3B_H-2s_H>=1）。
- h=1,A pure P: W_H=1、H_1,H_2 disks で q=1,0、同じ HROOT 矛盾。
- h=1,A pure H: W_P=2、x,y は唯一の分割長辺の二 flats。Y disk の二本の z-adjacent blocks は x と y の外側から各 pentagon tip へ達する二 proper intervals である（その外側だけが tip-to-flat）。合計長1。残る内側 proper interval x-y の長さ L-1>0 は、他の長辺 proper intervals が全て cross 済みのため cross でなければならない。A pure で圧縮無し、短辺側で H_1 tips を両端に持つ whole side、長さ1。従って L=2、矛盾。
- h=1,A mixed: W_P=3,W_H=2。もし A の flats で cross が無ければ安全な A。cross があると C=C_b+1、CPAR で C 偶数、従って C_b 奇数。Y disk のため C_b>=2、二本は z に接し他に可能なのは x-y block 一本だけなので C_b=3。この第三 block が存在するには x,y が同一 long side 上。分割長辺数は奇数、W_P=3 だから x,y が同一辺にあるなら他の A の pentagon flat もその辺にあり、分割長辺は一本。長辺側の三本の block は同一辺に含まれ内部の重なりがなく長さ和<=L。短辺側の z-adjacent 二本の合計1と x-y block の長さ1から和2。L<2 に矛盾。

これで全6場合。

### 3.6 結論

BETA56 が許す負 Euler の全三系列を、矛盾または安全な A に帰着させた。後者は必ず chi=-1,tip-free,w=2,mixed,no-cross at its flats の component で、二境界回路それぞれの holonomy は半回転（B9 CIRANGLE）。R02 §6.5,§7.1 により局所 H_A は離散、他の全 component は disk または annulus。局所 LHP と LOW-POLY の証明を component ごとに適用し、有限残余定理 B により全個別運動を保持した同数多角形化を得る。負 Euler がなければ直接 LOW-POLY。

従って任意の4ピース Jordan 証人を4ピース多角形証人に置換できる。CLASS3 から異なる正多角形は3以下不可であり、PH56-POLY が従う。QED.

ここで全体相対群が稠密でもよい。FLAG や J-ANGLE-STAB の強い点安定化を追加仮定していない。PH56-POLY は有限外周帰還と補曲面の局所離散性を使用した完全な4ピース閾値の帰結である。

## 4. DISK-WORD：丸い円板の運動再割当て

### 4.1 有限選択された円トレース

一般の二つの単純多角形親についてよい。固定半径 r>0。各固有 Jordan 境界上で幾何学的半径 r の円と一致する非退化極大閉部分弧（全円も含む）を circular carrier と呼ぶ。有限マークは両配置の親頂点・真の多重点の全 owner occurrences。

異なる carrier の相対内部は固有境界上で交わらない。重なれば同一円に属して極大性から一致する。各マークを含む carrier は高々2（左右の germ ごと）。従ってマークを含む carrier は有限。加えて、半径 r の round disk owners の全円を選択候補とする。候補が空なら全円ピースについての主張は空。そうでなければ最小の正角度長 epsilon>0 を取る。

全固有境界から角度長>=epsilon の半径 r carriers を全て選ぶ。有限性：角度長の正下界は carrier の正直径下界を与える。Jordan 円の一様連続パラメータ表示により対応パラメータ区間の長さに一様な正下界があり、相対内部素なので有限。全円は一つの carrier として扱う。

通常内部継ぎ目における選択の一致は直線担体と同様。二側の正長に重なる同一円 carrier が同じ物理弧なら長さ一致。異なれば少なくとも一方の端点が他方の相対内部にある。その点は真の多重点（通常点なら境界 germ の一致により極大性に反する）。両方の carrier がそのマークを含むので両方選択される。全円と proper arc の場合も同じ。複数の交わらない区間を覆うなどで同じ円上の二 proper arcs が重なる場合にも、異なる connected closed arcs の重なりが正長ならこの端点事実が成立する。親多角形外周に円の開弧はない。

各選択 carrier の角度長に、owner の局所内部が円板側なら正、外側なら負を付ける。側は carrier の相対内部で一定（Jordan の局所側と連結性）。通常内部継ぎ目では両側符号が逆。有限多重点・carrier 端点で細分すれば、両配置それぞれ、各物理中心ごとの有限符号和は零。これは一般 R03 BALANCE の有限円担体版であり、任意の境界の全円弧長の和や無限中心軌道での総和は使わない。

### 4.2 中心の軌道ごとの枚数保存

丸い円板でない owner が少なくとも一つある（多角形の各 exterior side の正長区間は円板境界では覆えない）。その運動 f_0 の逆で目標全体を正規化し、非円板運動を g_i=f_0^{-1}f_i とする。それらの生成群を H とする。正規化目標側の全円板の中心は c'_j、源側中心は c_j。

固定 r に対し、§4.1 の有限選択から H の各中心軌道 O ごとに符号角度長を合計する（選択 carrier は有限だから、O が無限・稠密でも有限和）。非円板 owner の源での寄与と正規化目標での寄与は同一。実際 g_i∈H なので円の中心の H 軌道を保存し、角度長と円板側の符号も鏡映を含め保存する。選択は固有境界上で行ったので両配置で同じである。

両配置の全 owner の寄与はそれぞれ零。非円板寄与を引くと、半径 r の丸い円板の各寄与はその中心軌道で +2pi なので

    #{j: radius(D_j)=r, c_j in O}
       = #{j: radius(D_j)=r, c'_j in O}.            (DISK-ORBIT)

各半径・軌道ごとに源と目標の円板を任意に一対一に対応させ、中心を写す H の実際の元 h_j を選ぶ。半径同じなので h_j は円板を完全に写す。新しい正規化個別運動をその h_j にし、非円板の g_i は保持。源のピース集合も目標のピース集合も変わらず、厳密な閉被覆と内部素性を保持する。同半径の円板を元と別の目標円板に割り当ててもよい。

正規化を戻せば元の非円板個別運動 f_i を全て保持した新証人となる。新相対群は H に含まれ、非円板の元全てを残すので H と一致。QED.

この証明は一般 R03 DISK-3 での無限軌道尾部の排除と異なり、有限選択で任意個の円板、任意の非円板群に対処する。ただし DISK-3 が3ピースで無条件に多角形化したのと異なり、ここで H が任意に稠密な場合の多角形化を主張しない。

### 4.3 DISK-PROPER と正多角形への帰結

異なる正多角形なら DISK-WORD で相対群を H にした後、R01 PROPER-CLOSURE-POLY の仮定 closure(H) が全平面平行移動群を含まないことが満たされれば同数・新運動で多角形化できる。

特に次の完全な部分クラスを得る。
1. 丸い円板でない owner が高々2個なら H は巡回群。閉包は離散またはコンパクト。後者は新証人に対する REGULAR-NO-CENTER に反し、前者は多角形化。従って4ピースで round disks が2個以上ならすべて多角形化可能。
2. 非円板 owners が高々3個で線形部が全て同じなら H は高々2個の並進で生成。独立な二ベクトルなら格子、従属なら一方向なので closure(H) は全平面並進を含まない。従って4ピースで round disk が1個かつ残り3個が同じ線形部なら多角形化。
3. H が共通固定点を持つなら、新証人の全体群が共通固定点を持つので REGULAR-NO-CENTER に反する。従って元の証人は無い。これは元の円板運動の中心が異なっていても成立する。

また、全円が実在 separating interface で、同じ owner subset が源・目標の双方で閉円板を厳密に充填し、その二円板半径が同じと既に分かっている場合、subset を一枚の円板に置換して DISK-WORD を適用できる。元のピース数以下であり、H の条件次第で多角形化する。単に局所ホロノミーがコンパクトであることから、このような完全円や両配置で同一 subset の存在を導くことはできない。

局所の proper circular arc、複数の中心を通る partial exchanges は残る。非円板の signed trace が各中心軌道で保存されても、個別弧が一つの円板を囲むとは限らず、全円の場合の置換をそのまま用いるのは誤り。

## 5. C12 と次の残余

固定の C12 に限った4ピース閾値台帳：

| 組 | d_J<=4 iff d_poly<=4 | 最小値の現状 |
|---|---|---|
| (3,4) | 既知 | 両者4 |
| (3,8),(3,9),(4,7),(4,10),(6,8) | 既存 R01/R02 と固定一般理論 | 4ピース存在未決着 |
| (5,6) | **本稿 PH56-POLY** | 既存範囲 [4,7] |
| (3,5),(4,5) | 未決着 | 既存範囲維持 |
| (3,6),(4,6),(4,8) | 未決着 | 両最小値とも [4,5] |

従って固定 C12 の12候補中7組で閾値同値性、5組が未決着。本稿は C12 を固定一般理論から継承しており、他研究の候補集合の全面監査・再分類を意味しない。

正方形―六角形の純並進4ピースは独立 R02 SH-STRIPE が既に多角形化し、HALF-CENTER は同一向きの ±I の非自明半回転を排除する。正三角形―六角形の ±I も排除済み。これらを全回転・反転混在へ拡張してはいない。正方形―八角形については R02 の W=4,6 tip-free rank-two で二境界回路なら離散、一境界回路なら compact infinite local H_P に円弧残余が残ることを維持する。DISK-WORD は真の円板 owner がある一部を処理するが、これら全ての局所 proper-arc 型を除去するものではない。

(3,5),(4,5),(5,6) の位数5の実在中心を用いる R02 STAB-CENTER-MODULE は引き継ぐが、本稿の (5,6) の閾値定理はそれを仮定しない。五角形の一様な外角によって任意の Jordan 証人に無条件 ANGLE-ORBIT を適用したわけではない。

(3,6),(4,6),(4,8) のいずれかで4ピース閾値を閉じれば既存5ピース上界により完全な最小値同値性を得る、という主目標は残る。今回、無条件の最小値同値性の新規決着はない。

## 6. 検証と保存範囲

§2 の幾何不等式は厳密な根号式と有限有理数比較、§3 は ANGLE/EULER の少数の整数分割と各圧縮端点・真の root・区間長の論証。数値探索の失敗を非存在証明に用いない。§4 は有限担体と有限和の厳密相殺。既存紙上定理に依存するため、第三者査読・Lean kernel 検証・全固定資料の独立再監査は未実施。

中断前に成果の部分報告があったが GitHub のブランチは R02 の 142df0dd300706ca492ffbad31cee9a1778f2ee6 から動いていなかった。今回復元した完全な証明のみをこのファイルに保存する。既存 ROUND-01.md、ROUND-02.md、他の研究ブランチ、Context は変更しない。


## 7. 追補：正方形―正八角形の階数2残余の追加排除（2026-12-13 JST）

前回の中断時の成果報告に対し、具体的な追加排除の完成証明をここに記録する。§§7–8 は今回新たに証明し、実行した内容であり、中断時の未保存の計算を復元したと主張するものではない。

**O4-TWOFLAT-POLY.** (4,8) の4ピース Jordan 証人で W=4、唯一の負 Euler 補曲面が tip-free なら、全ての実際の個別運動を保持して4ピース多角形化できる。負成分が一境界回路の場合は不可能であり、二境界回路の場合は離散局所群である。従ってこの W=4 tip-free 型について、無限コンパクト円弧残余を含めて完全に処理した。

**O4-SINGLE-CIRCUITS.** W=4 で4個の tip-bearing 補曲面が全て r=1,w=1 であり、各補曲面が一境界回路を持つ場合、唯一の外周長さ・所属型を得る。正方形の4辺が全て一度ずつ分割され、各辺は長さ1の cross 区間と長さ a-1 の same-cap 区間を持つ。4成分はいずれも八角形2 tips・正方形1 tip・正方形1 flat。正方形の二つの same-cap return はともに向き保存。八角形の4 cross whole sides は交互の4辺。ここで a=sqrt(2(1+sqrt(2)))。特に W=4 tip-bearing の一境界回路 rank-two 型はこの型しかない。

**O6-COMPACT-RED.** W=6 の tip-free rank-two 一境界回路型は、2-flat 圧縮により O4-SINGLE-CIRCUITS の外周型に帰着する。元の外周型はこの4 cross・4 same-cap pair のうち一つの等長帰還 pair を、対応する同じ内分比で両側から二つへ分けたものに限られる。これは局所線形部の有限性や実在円弧を仮定しない。圧縮された pair の語の一致は主張しない。

**O4-PANTS-POLY.** W=4 tip-bearing rank-two の三穴球面型は、有限外周情報に対する厳密な検査によって、全て局所回転位数が1,2,4の型へ限定される。R02 RANK2-HOL により同数・同運動で多角形化できる。検査は区間長の連続自由度を有理係数線形方程式の厳密な実現可能性で処理し、符号も全て許す。残る二穴射影平面型は、W_square=4, W_octagon=0, t=2,v=1,w=1、負成分の二境界回路は「八角形 singleton tip」と「八角形1 tip・正方形1 tip・正方形1 flat」に限る。前者の回転位数は8。正方形の4辺が全て一度ずつ分割、cross は各辺1本、same-cap return は二つとも向き保存。この型の全平面並進閉包における特異残余はまだ排除していない。

**結論の範囲。** W=0,2,8 の多角形化は R02 と B2,B6,B7,B8 の既存位相分類・LOW-POLY により従う。W=4 の tip-free 型および tip-bearing 三穴球面型が今回閉じた。残る W=4 tip-bearing 一境界回路の compact infinite 型・二穴射影平面の非共通中心型、および W=6 の上記圧縮型の compact infinite 一境界回路は未解決。従って (4,8) の無条件最小値同値性や4ピース不存在をまだ主張しない。C12 の7/12の台帳は変更なし。

### 7.1 固定入力と台帳

R02 §7.2 の OCT/OCTB に従い、八角形を第一 cap、正方形を第二 cap、八角形辺長1、正方形辺長 a とする。a²=2(1+sqrt(2)), 2<a<3、a は無理数。各成分の八角形 tip 数 t=2i、正方形 tip 数 v、r=(i+v)/2、sum r=4、w=r mod2、p=(3r+w)/2-chi、q=(r+w)/2+i-chi。sum chi=W/2、beta_tot<=2。負成分があれば唯一の chi=-1、他は全部 disk。各境界回路には少なくとも1 refined vertex。

追加参照：
- [B2 §1,§9](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-02.md)：SCV, TF, SQARC, OCTB。
- [B6 §5.1,§5.3–5.4](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-06.md)：OCTARC、W=2 の外周配分。
- [B7 §10.1](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-07.md)：W=2 disconnected の唯一の残存位相。
- [B8 §7.1](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-08.md)：O2-RANK の32局所端点対応表。以下はこの表の有限外周上の論証だけを使い、圧縮後に実在する dissection があるとは仮定しない。
- [B9 §3.1](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-09.md)：CIRANGLE。
- R02 §§6–7 と固定一般理論 R05 LOW-POLY。

### 7.2 TWO-FLAT-COMPRESS（同一境界回路にある二つのflat）

一般の有限外周帰還で、ある境界回路 C が相異なる2個の refined flat x,y のみからなるとする。親は単純多角形でよい。端点リンクグラフは2正則の多重グラフであり、C は x,y を結ぶ二本のリンクからなる（各点で自己ループなら回路は連結しない）。従って x の両側の外周区間は、y の両側の外周区間にそれぞれ対をなす。

もし x,y が同じ cap の同一 full side 上で隣接する refined vertices なら、x-y 区間の相手は再び両端が x,y となる区間でなければならず、同じ区間しかないため自由な二元帰還 pair に反する。もし同一 full side 上で隣接しなければ、各 flat の両側の2区間の相対内部は互いに素である。別々の full side または別々の cap の場合もそうである。従って x,y を同時に忘れ、各々で2区間を連結して、それらを一つの等長 pair にすることができる。結合した長さは正で、長さの等式は元の二つの等式を足せばよい。連結区間は同一 full side 内。新 pair の端点リンクは、元の二つの pair の外側端点リンクと同じ。それゆえ他の全ての境界回路と、その refined vertices の所属は完全に保存される。cross の有無も保存する（両 flat が別 cap なら元の2 cross が1 cross に、同 cap なら same-cap pair のみを圧縮する）。

これは外周帰還**データ**の圧縮である。実在の Jordan 分割や一つの運動語への圧縮を主張しない。以降の論証は圧縮後の等長区間の有限対と端点回路のみを使用する。

### 7.3 W=4 の tip-free 負成分は一境界回路ではあり得ない

R02 §7.2 により tip-free 負成分 A は w(A)=2。残りは3 disks で r partition (2,1,1)、w は (0,1,1)。二境界回路なら各々 singleton flat、TWO-FLAT-R2 により離散局所群。

一境界回路と仮定する。全4補曲面が一境界回路しか持たないので N は連結。N が二つの cap 成分に分かれていれば、どの補曲面も両者を接続できず、X が非連結になるためである。よって cross が存在。TWO-FLAT-COMPRESS で A の2 flats を消すと、W'=2 の等長帰還 pair と3つの tip-bearing 回路が残る。cross はまだ存在し、各回路の (r,w) は (2,0),(1,1),(1,1)。

圧縮後の square refined flats が零なら全 square sides は長さ a で cross 不可能。1個なら未分割 whole square sides 3本となり、whole long sides は相互にしか pair できないことに反する。ゆえに W'_square=2,W'_octagon=0。2 flat は別々の square sides にある。同一 side にあれば again whole square sides 3本。cross 数は square intervals 6本の偶数 parity より偶数。各分割 side は長さ a>2 なので2区間の双方が whole octagon sides (length 1) に cross することはない。したがってちょうど2 cross、各分割 side に1 cross (length1) と1 residual (a-1)。二つの残りの full sides は相互に pair、残りの二 proper intervals も相互に pair。

ここからは B8 §7.1 の局所 square endpoint path 表と全く同じである。具体的に square の two cross pairs を外すと2本の open paths と、場合により closed square circuits が残る。2 flats はどちらも cross flag を持つから、別々の r=1 回路に属すには異なる open paths に属さねばならない。各 path に square tip が2個以上あれば、r=1（i+v=2）かつ cross で octagon tip を含むことと矛盾する。B8 の表（split sides が opposite/adjacent、unit が first/last、residual/full pair の各 endpoint order が同順/逆順）は、2 flats が別 path にある全場合で、少なくとも片方の path に2 square tips 以上あることを示している。これは圧縮後の任意の pair bit に適用され、実在運動や親の内部を使わない。矛盾。

よって A 一境界回路型は存在しない。二境界回路型では上記離散性と LOW-POLY の局所証明により、全 witness を同数・同運動で多角形化できる。O4-TWOFLAT-POLY. QED.

### 7.4 O4-SINGLE-CIRCUITS：外周だけによる分類

次の純有限外周命題を証明する。W=4、各 endpoint circuit が r=1,w=1 の4回路、少なくとも1 cross が存在。実在補曲面の Euler 標数は仮定しない。各回路の square tips 数 v は0,1,2、octagon tips 数は4-2v。v=0 の回路数を j とすれば v=2 の回路数も j、v=1 は4-2j（j=0,1,2）。ここでは「純tip型」と「純cap回路」を区別する。v=0 でも flat が square にあれば mixed circuit。v=2 でも flat が octagon にあれば mixed circuit。

square flats 数を s、cross pair 数を C とする。whole long sides の対形成により split square sides 数は0,2,4。C>0、C=s mod2。各 mixed circuit は最低2 cross endpoint flags を必要とするため、mixed circuits 数は C 以下。SCV は一つの cap にただ一つの vertex を持つ mixed circuit のその点の両側の区間が cross と強制する。

s=0 は cross 不可、s=1 は whole long side parity に反する。

**s=2.** 2 split square sides 各1 flat。a>2 より各 side に cross は高々1、従って C=2。
- j=0 なら4 mixed circuits が必要で不可能。
- j=1 なら既に2 mixed tip circuits。v=0,2 の各回路は純 cap、flat は自 cap にある。従って2 mixed tip circuits の一つの flat が square、他が octagon。後者は square に唯一の tip を持つので両側が cross。その2区間は異なる split square sides 上にあり、外端は二つの square flats。一方は純 square 回路に属すため cross 不可。矛盾。
- j=2 なら全4回路は純tip型。square flat 数が2であることから、v=2 回路で flat が octagon の個数と v=0 回路で flat が square の個数が等しい。C=2 と cross の存在より双方1個。後者の sole square flat の両側は cross。しかしその full side は一つだけ flat を持つので2区間長和は a>2、相手側の長さ和は高々2。矛盾。

**s=3.** split square sides は2個、flat 配分は (2,1)。single-flat side は cross 高々1、double-flat side は高々3、C 奇数なので C=1 または3。octagon は唯一の分割 side を持ち、7 whole sides と2 proper intervals。
- C=1 なら mixed circuits は高々1。j=2 で v=0 の1回路のみ mixed（square flats の数3から）。sole square flat の両側 cross を要し、C=1 に反する。
- C=3 がすべて double-flat square side にあるとすると、その side 長 a は3つの whole octagon sides の和3、または1 whole side と2 proper intervals の和2になる。whole octagon sides のうち cross する数は奇数（残りは内部 pair）。従って a が2または3になり矛盾。
- 残る C=3 は double-flat side に2 cross、single-flat side に1 cross。二つの noncross proper long intervals は互いに pair するほかない。従って double-flat side の2 cross 長和は single-flat side の1 cross 長に等しく <=1。前二者はともに proper octagon intervals で、長さ和1、後者は whole octagon interval。sole octagon flat z は2 cross flags を持つ。その相手 flags は double-flat side の二つの区間上にある。z の回路が v=0 なら square vertex を持たず不可能。v=1 なら sole square tip が両 flags の相手となるが、一つの full side の tip はその side の区間一つにしか接しないので不可能。従って z は v=2 回路に属し、二つの flags は double-flat side の両端 tip でなければならない。つまり2 cross intervals は外側二つ、noncross interval は中央。j=1 なら v=2 回路も v=0 回路も mixed（sole oct flat は既に v=2 回路）、さらに2 mixed tip circuits で4>C。j=2 なら二つの v=0 回路の sole square flats はそれぞれ両側に cross を要する。しかし double-flat side の2 cross は中央 noncross で分離、single-flat side は1 cross だけであり、両側に cross を持つ square flat が一つもない。矛盾。

**s=4.** octagon flats なし、C は正の偶数。各 split square side は長さ a が整数ではないので少なくとも1 noncross interval が必要（全て cross なら区間長は全て1）。split side の全 proper intervals 数は split sides 数+4 だから C<=4。
- C=2 の場合、mixed circuits 数4-j<=2 より j=2。二つの v=0 回路の sole square flats はそれぞれ2 cross flags を必要とする。C=2 の4 flags はこれで使い切るので、二つの cross square intervals は共にその二つの flats を結ぶ区間となる。単純な cyclic boundary で同じ相異なる二頂点を結ぶ区間は一つしかない。矛盾。
- C=4 で split square sides が2個なら、それぞれちょうど1 noncross proper interval。その二つは相互に pair するため、同じ長さ。それぞれの cross intervals 数は同じ（長さ1）となり2ずつ。よって2 flats ずつ、3区間のうち2 cross。全 square flats は少なくとも1 cross flag を持つ。j>0 なら v=2 の純 square 回路の flat が cross flag を持つことになり矛盾。
- C=4 で split sides が4個なら各1 flat、各 side 高々1 cross なので各1 cross。sole square flat の両側 cross を要する v=0 回路は存在しないため j=0。

残った場合は全て j=0、4 mixed circuits、C=4。各回路の2 square vertices と2 octagon vertices は、ちょうど2 cross flags を各 cap で一つずつの頂点に分配する。もし片側の同一 vertex に両 cross flags があれば、その側の他の vertex は回路内で前者に接続できず別回路になる。従って各 cap の2 vertices は一つの same-cap link で結ばれる。square では tip-flat link であるため full square side pair は不可能（tip-tip link を生む）。ゆえに4 split sides の場合に限る。各辺は1, a-1 の2区間。各 square tip に1 cross flag という条件から cyclic order で各 side の unit interval はすべて first またはすべて last。same-cap residual pair の両端を tip-flat とするには reverse order のみ。実際の return なら双方 determinant +1 となる。octagon の各 tip に1 cross flag なので、4 unit cross edges は交互に並ぶ。

以上 O4-SINGLE-CIRCUITS. QED.

W=4 tip-bearing rank-two 一境界回路型では全4補曲面が一境界回路なので N 連結、上の命題が直接適用される。W=6 tip-free rank-two 一境界回路型では残り4 disks が (r,w)=(1,1)。全5補曲面が一境界回路なので N 連結。TWO-FLAT-COMPRESS 後に上の命題が適用され、元の pair は1回の対応分割で復元される。圧縮後の長さは固定されるが分割位置は自由。これは O6-COMPACT-RED の主張であり、一境界回路型の完全排除ではない。

## 8. W=4 tip-bearing 多境界回路の厳密有限検査

### 8.1 完備な有限化と検査対象

W=4 で負成分が tip-bearing なら4 tip-bearing complements が r=1,w=1、3 disks と1 chi=-1。負成分の境界回路数が2または3の場合だけをここで処理する。全16 refined vertices（8 oct tips,4 square tips,4 flats）の有限 cyclic positions を使う。oct tips の重み1、square tips の重み2、flat の重み0とすると各成分の総重みは4、flat は1。endpoint circuits は成分内に収まるから各回路も重み<=4,flat<=1。負成分の全回路を合わせて重み4,flat1であり、3 disk 回路が個別に重み4,flat1。

手順は次の通り。
1. 4 flats の全 side allocation を弱組成として生成し、各 cap の独立な dihedral relabeling による重複を除く。全16 exterior intervals を作る。
2. 最初の未対応区間と全ての未対応相手、同順/逆順の2 endpoint bits を列挙。異なる長さの full sides、full side とそれ以下の side の proper interval の組合せを除く。Disjoint-set union (DSU) で endpoint link の connected components を作り、重み4またはflat1を超えた時だけ枝刈りする。
3. 完成した pair では connected components は endpoint circuits に等しい。3個の disk circuits を識別し、残り2または3 circuits を負成分とする。ここで負成分の個々の回路を一回路に誤同一視しない。残りに総重み4,flat1を要求。
4. 正の長さの実現可能性を厳密に検査する。full interval と対になった proper interval は固定長（1またはa）。proper/proper pair に変数 x_j>0 を一つずつ割り当てる。各 split full side の長さ和から A x=b、A の非負整数係数は0,1,2、b は整数係数の 1,a の線形結合。各列は少なくとも1つの正係数を持つので x>=0 の feasible set は有界。各非負変数についてどれかの頂点で正であることが、全変数を同時に正とする点の存在と同値（有限の該当頂点を平均）。全頂点は独立な support columns と同数の independent rows に対する Cramer 解として列挙できる。行列式を整数で計算し、全行の等式と各変数の非負性をチェックする。x+y a の符号判定は a²=2+2sqrt(2) と整数平方比較。a が無理数なので等式の両係数を比較できる。浮動小数計算・近似 LP は使用しない。
5. 真の boundary roots の頂点部分集合を全列挙する。flat が非rootなら added cut。r=1,w=1 から各 disk の (p,q)=(1,2-v)、負成分は (3,4-v)。各 root が資源1以上を消費し、Klocal により added cuts は残り内部資源以下。両 cap に各2以上 true roots。SQARC と B6 OCTARC による閉 root-to-root 弧の tip 数上限2,4を適用する。これらの必要条件を全て満たす root subset が一つも無い場合だけ捨てる。内部物理グラフの実現可能性は別問題である。

この検査は実在分割の必要条件の上集合を扱う。残存数を実在解の個数と解釈しない。圧縮後の円弧形状を仮定しない。

### 8.2 検査結果と局所多角形化

境界回路 C の回転角は B9 CIRANGLE より符号を除いて

    (3 t_C - 2 v_C + 4 w_O,C - 4 w_S,C) pi/4 mod 2pi.

負成分の b=3 の場合、各回路の angle index が偶数なら生成線形巡回群位数は1,2,4。この場合 R02 §6.4 より局所群離散。b=2 の場合、境界指数が0または4なら R02 §6.5 より局所群離散（identity/half-turn）。それ以外を未処理 (unsafe) と数える。

下記のコードを実行した結果（dihedral side-allocation representatives ごとのラベル付き pair/bit 個数；重複する対称性はさらに割っていない）：

| W_square | b | 負成分の v | safe | unsafe |
|---:|---:|---:|---:|---:|
| 3 | 3 | 1 | 12 | 0 |
| 4 | 2 | 1 | 0 | 384 |
| 4 | 3 | 1 | 320 | 0 |

他の全セルは0。従って全 b=3 は safe、LHP で同数同運動多角形化。b=2 unsafe は全て W_square=4,v=1、二回路の index 集合は {3,5}、tip-flat inventory は (t,v,w_O,w_S)=(1,0,0,0),(1,1,0,1)。全4 square sides は1 flat、1 cross interval、same-cap pair 2本の bit は reverse。下記コードはこれらを assert で再確認する。位数8を持つ局所群については nonzero glide または相対中心ずれがあれば稠密並進の可能性が残る。本稿の離散判定だけでこのクラスを除去したとは主張しない。

### 8.3 再現コード

次の C++17 を単独ファイルとして抽出し、g++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all でコンパイルして実行する。assert を有効にする。整数行列サイズは高々4、係数は小整数なので 64-bit 範囲に十分収まり、実行時の signed overflow 検査も付けた。コード内の配列の cap 0 は octagon、1 は square、pair bit 1 は reverse。

```cpp
#include <bits/stdc++.h>
using namespace std;
struct E { int a,b,c,s,full; };
vector<E> e;
vector<int> wt,fl,cap;
int mate[16],bit[16],ne,W;
long long hist[5][4][3][2];
struct DS {
    int p[16],w[16],f[16];
    DS() {
        for(int i=0;i<ne;i++) p[i]=i,w[i]=wt[i],f[i]=fl[i];
    }
    int root(int a) const {while(p[a]!=a)a=p[a];return a;}
    bool join(int a,int b) {
        a=root(a);b=root(b);
        if(a==b)return true;
        if(w[a]+w[b]>4||f[a]+f[b]>1)return false;
        p[b]=a;w[a]+=w[b];f[a]+=f[b];return true;
    }
};
vector<vector<int>> patterns(int n,int w){
    vector<vector<int>> out;
    vector<int>a(n);
    function<void(int,int)> rec=[&](int i,int r){
        if(i==n){
            if(r)return;
            for(int k=0;k<n;k++)for(int s:{1,-1}){
                vector<int>b;
                for(int j=0;j<n;j++)b.push_back(a[(k+s*j+n)%n]);
                if(b<a)return;
            }
            out.push_back(a);return;
        }
        for(int j=0;j<=r;j++){a[i]=j;rec(i+1,r-j);}
    };
    rec(0,w);return out;
}
// sign(x+y*a), a^2=2+2sqrt(2)
int sg(long long x,long long y){
    if(!y)return (x>0)-(x<0);
    if(!x)return (y>0)-(y<0);
    if((x>0)==(y>0))return x>0?1:-1;
    long long X=x*x-2*y*y,Y=2*y*y;
    int z=X<0?-1:(X*X>2*Y*Y?1:-1);
    return x>0?z:-z;
}
long long det(vector<vector<long long>> a){
    int n=a.size();if(!n)return 1;
    long long z=0;
    for(int j=0;j<n;j++)if(a[0][j]){
        vector<vector<long long>> b(n-1,vector<long long>(n-1));
        for(int i=1;i<n;i++)for(int k=0,l=0;k<n;k++)
            if(k!=j)b[i-1][l++]=a[i][k];
        z+=(j%2?-1:1)*a[0][j]*det(b);
    }
    return z;
}
bool lengthOK(){
    map<pair<int,int>,int> rows;
    for(auto a:e)if(!a.full){
        auto key=make_pair(a.c,a.s);
        if(!rows.count(key))rows[key]=rows.size();
    }
    int r=rows.size();
    vector<long long>X(r),Y(r);
    for(auto [key,i]:rows)(key.first?Y:X)[i]=1;
    vector<vector<long long>> cols;
    for(int i=0;i<ne;i++)if(i<mate[i]){
        auto a=e[i],b=e[mate[i]];
        if(a.full&&b.full)continue;
        if(a.full||b.full){
            auto f=a.full?a:b,p=a.full?b:a;
            int j=rows.at({p.c,p.s});
            (f.c?Y:X)[j]--;continue;
        }
        vector<long long> col(r);
        col[rows.at({a.c,a.s})]++;
        col[rows.at({b.c,b.s})]++;
        cols.push_back(col);
    }
    int n=cols.size();unsigned positive=0;bool any=false;
    for(int m=0;m<(1<<n);m++){
        int k=__builtin_popcount((unsigned)m);if(k>r)continue;
        vector<int> cc;
        for(int j=0;j<n;j++)if(m>>j&1)cc.push_back(j);
        for(int rr=0;rr<(1<<r);rr++){
            if(__builtin_popcount((unsigned)rr)!=k)continue;
            vector<int> ri;
            for(int j=0;j<r;j++)if(rr>>j&1)ri.push_back(j);
            vector<vector<long long>> a(k,vector<long long>(k));
            for(int i=0;i<k;i++)for(int j=0;j<k;j++)
                a[i][j]=cols[cc[j]][ri[i]];
            long long D=det(a);if(!D)continue;
            vector<long long> xx(k),yy(k);bool ok=true;
            for(int j=0;j<k;j++){
                auto b=a;
                for(int i=0;i<k;i++)b[i][j]=X[ri[i]];
                xx[j]=det(b);
                for(int i=0;i<k;i++)b[i][j]=Y[ri[i]];
                yy[j]=det(b);
                if(sg(xx[j],yy[j])*(D>0?1:-1)<0){ok=false;break;}
            }
            if(!ok)continue;
            for(int i=0;i<r;i++){
                long long x=-D*X[i],y=-D*Y[i];
                for(int j=0;j<k;j++){
                    x+=cols[cc[j]][i]*xx[j];
                    y+=cols[cc[j]][i]*yy[j];
                }
                if(x||y){ok=false;break;}
            }
            if(!ok)continue;
            any=true;
            for(int j=0;j<k;j++)
                if(sg(xx[j],yy[j]))positive|=1u<<cc[j];
        }
    }
    return any&&positive==((1u<<n)-1);
}
bool rootsOK(const DS& d,const vector<int>& good){
    int grp[16],p[4][2]={},used[4][2]={};
    for(int i=0;i<ne;i++){
        auto z=find(good.begin(),good.end(),d.root(i));
        grp[i]=z==good.end()?3:z-good.begin();
    }
    for(int g=0;g<4;g++){
        int v=0;
        for(int i=0;i<ne;i++)if(grp[i]==g&&wt[i]==2)v++;
        p[g][0]=g==3?3:1;p[g][1]=2-v+(g==3?2:0);
    }
    for(unsigned m=0;m<(1u<<ne);m++){
        bool fine=true;memset(used,0,sizeof used);
        int added[4]={},J[2]={},split[2]={};
        for(int i=0;i<ne;i++){
            int g=grp[i],c=cap[i];
            if(m>>i&1){
                if(++used[g][c]>p[g][c]){fine=false;break;}
                J[c]++;if(wt[i])split[c]++;
            }else if(fl[i])added[g]++;
        }
        if(!fine)continue;
        if(J[0]<2||J[1]<2||8+split[0]>4*J[0]||
           4+split[1]>2*J[1])continue;
        for(int g=0;g<4;g++)
            if(added[g]>p[g][0]+p[g][1]-used[g][0]-used[g][1])
                fine=false;
        if(!fine)continue;
        for(int c=0;c<2;c++){
            vector<int> vs;
            for(int i=0;i<ne;i++)if(cap[i]==c)vs.push_back(i);
            int n=vs.size();
            for(int i=0;i<n;i++)if(m>>vs[i]&1){
                int j=(i+1)%n,count=wt[vs[i]]>0;
                while(!(m>>vs[j]&1)){
                    count+=wt[vs[j]]>0;j=(j+1)%n;
                }
                count+=wt[vs[j]]>0;
                if(count>(c?2:4)){fine=false;break;}
            }
        }
        if(fine)return true;
    }
    return false;
}
void leaf(const DS& d){
    vector<int> good,bad;
    for(int i=0;i<ne;i++)if(d.root(i)==i){
        if(d.w[i]==4&&d.f[i]==1)good.push_back(i);
        else bad.push_back(i);
    }
    if(good.size()!=3||(bad.size()!=2&&bad.size()!=3))return;
    int sumw=0,sumf=0;
    for(int j:bad)sumw+=d.w[j],sumf+=d.f[j];
    if(sumw!=4||sumf!=1)return;
    if(!lengthOK()||!rootsOK(d,good))return;
    int sq=0;
    vector<int> angles;
    vector<array<int,4>> inv;
    for(int b:bad){
        int a=0;array<int,4> u{};
        for(int i=0;i<ne;i++)if(d.root(i)==b){
            if(wt[i]==1){u[0]++;a+=3;}
            else if(wt[i]==2){u[1]++;a-=2;sq++;}
            else if(cap[i]==0){u[2]++;a+=4;}
            else{u[3]++;a-=4;}
        }
        angles.push_back((a%8+8)%8);inv.push_back(u);
    }
    bool safe=bad.size()==2?(angles[0]==0||angles[0]==4):
        all_of(angles.begin(),angles.end(),[](int a){return a%2==0;});
    assert(sq<=2);
    hist[W][bad.size()][sq][!safe]++;
    if(!safe){
        assert(W==4&&bad.size()==2&&sq==1);
        sort(angles.begin(),angles.end());sort(inv.begin(),inv.end());
        assert((angles==vector<int>{3,5}));
        assert((inv==vector<array<int,4>>{{1,0,0,0},{1,1,0,1}}));
        int sp[4]={},cr[4]={},R=0,S=0;
        for(int i=0;i<ne;i++)if(e[i].c==1){
            sp[e[i].s]++;
            if(e[mate[i]].c==0)cr[e[i].s]++;
            else if(i<mate[i]){if(bit[i])R++;else S++;}
        }
        for(int i=0;i<4;i++)assert(sp[i]==2&&cr[i]==1);
        assert(R==2&&S==0);
    }
}
void dfs(unsigned mask,DS d){
    if(!mask){leaf(d);return;}
    int i=__builtin_ctz(mask);mask^=1u<<i;E a=e[i];
    for(unsigned m=mask;m;m&=m-1){
        int j=__builtin_ctz(m);E b=e[j];
        if(a.full&&b.full&&a.c!=b.c)continue;
        if(a.full&&!b.full&&a.c>=b.c)continue;
        if(b.full&&!a.full&&b.c>=a.c)continue;
        for(int z=0;z<2;z++){
            DS dd=d;
            if(!dd.join(a.a,z?b.b:b.a)||
               !dd.join(a.b,z?b.a:b.b))continue;
            mate[i]=j;mate[j]=i;bit[i]=bit[j]=z;
            dfs(mask^(1u<<j),dd);
        }
    }
}
int main(){
    for(W=0;W<=4;W++)
    for(auto o:patterns(8,4-W))for(auto s:patterns(4,W)){
        e.clear();wt.clear();fl.clear();cap.clear();
        for(int c=0;c<=1;c++){
            auto p=c?s:o;int n=p.size(),start=wt.size();
            for(int i=0;i<n;i++){
                int v=wt.size();
                wt.push_back(c?2:1);fl.push_back(0);cap.push_back(c);
                for(int j=0;j<p[i];j++){
                    wt.push_back(0);fl.push_back(1);cap.push_back(c);
                }
                for(int j=0;j<=p[i];j++)
                    e.push_back({v+j,j==p[i]&&i==n-1?start:v+j+1,
                                 c,i,p[i]==0});
            }
        }
        ne=e.size();assert(ne==16);
        dfs((1u<<ne)-1,DS());
    }
    for(int w=0;w<=4;w++)for(int b=2;b<=3;b++)
    for(int v=0;v<=2;v++)
        if(hist[w][b][v][0]||hist[w][b][v][1])
            cout<<w<<" "<<b<<" "<<v<<" "
                <<hist[w][b][v][0]<<" "<<hist[w][b][v][1]<<endl;
    assert(hist[3][3][1][0]==12);
    assert(hist[4][2][1][1]==384);
    assert(hist[4][3][1][0]==320);
    long long all=0;
    for(auto& a:hist)for(auto& b:a)for(auto& v:b)
        for(auto x:v)all+=x;
    assert(all==716);
}
```

### 8.4 更新した (4,8) の多角形化台帳

| W | 負Eulerの状況 | 同数多角形化 |
|---:|---|---|
| 0 | 既存分類はannuliのみ | 全て可 |
| 2 | disconnected唯一残存はdisk+annulus、connectedはO2-RANKでbeta=1 | 全て可 |
| 4 | 負成分無し | 可 |
| 4 | tip-free rank-two | **本追補で全て可** |
| 4 | tip-bearing, b=3 | **本追補で全て可** |
| 4 | tip-bearing, b=2 | §8.2 の位数8の特定残余（離散/有限なら可） |
| 4 | tip-bearing, b=1 | §7.4 の固定外周型、コンパクト無限円弧型のみ未解決 |
| 6 | tip-free rank-two, b=2 | R02で可 |
| 6 | tip-free rank-two, b=1 | §7.4 の1pair対応分割型、コンパクト無限円弧型のみ未解決 |
| 8 | 負成分なし | 全て可 |

ここで b は負補曲面の境界回路数。b=1 の noncompact 型は R02 RANK2-HOL により離散または一方向閉包なので可。b=2 の残余は H_P が有限線形部を持つため、LOCAL-TANGENT-FINITE が適用できる形状なら可だが任意Jordanにその形状を仮定しない。b=1 の compact infinite 型について DISK-WORD の条件が成立する場合も可。

今回の結果は (4,8) の全同値性に向けた追加の完全な部分クラス除去であり、C12の解決数を8/12へ増やすものではない。証明と有限検査の再現コードを残し、未検証の円弧除去を完成した成果として数えない。他のブランチ・Context は変更しない。
