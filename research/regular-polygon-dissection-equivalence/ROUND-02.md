# 正多角形間の最小分割合同 — Round 02：稠密運動群と局所残余の剛性

2026-12-13 JST。Round 01 と同じ閉 Jordan 円板モデル（厳密な閉被覆、内部の対ごとの素性、任意の個別等長変換・鏡映可）。一般 Jordan 境界の面積零・整長性・接線の存在を仮定しない。以下の多角形化は近似被覆ではなく厳密被覆である。

## 0. 主結果

**TH38-POLY, SH47-POLY, SD410-POLY（無制限の4ピース閾値同値性）.** 次の3組について任意の4ピース Jordan 証人は、すべての実際の個別運動を保持した4ピース多角形証人へ置換できる。

    (3,8), (4,7), (4,10).

特に各組で

    d_J <= 4  iff  d_poly <= 4.

(3,8),(4,7) は本稿の新しい負 Euler 補曲面の完全排除による。(4,10) は既存の下界 R03 の位相分類と LOW-POLY の新しい組合せであり、実は任意 j>=1 について

    d_J(4,4j+2) <= j+2  iff  d_poly(4,4j+2) <= j+2     (SQ-LOWER-POLY)

を得る。ここで j+2 は既存の一般下界。等号到達時の任意証人を固定運動で多角形化する。新しい下界値ではない。

**RANK2-HOL（局所階数2の群の分類・多角形化）.** 負 Euler 補曲面のうち chi=-1 の4位相型について、境界ホロノミーの実在固定点と正多角形の有理角度を利用し、局所群が離散・コンパクト・一方向型・全平面並進型のどれに入るかを判定する条件を与える。特に一穴トーラスおよび一穴 Klein 瓶では局所閉包が全平面平行移動を含むことはない。二穴射影平面で一つの境界が半回転なら局所群は離散である。

**TWO-FLAT-R2（正多角形の局所残余多角形化）.** ちょうど2個の refined flat を持つ tip-free の chi=-1 補曲面について、局所閉包は全平面平行移動を含まない。2境界回路なら離散であり、1境界回路ならコンパクトまたは離散・一方向型である。したがって唯一残る固定運動多角形化の障害は、1境界回路・無限コンパクト局所群・非退化円弧を含む実在無限残余である。全体群が平面に稠密でも成立する。この定理を正方形―正八角形の W=4,6 の全 tip-free 負 Euler プロファイルへ適用する。

**LOCAL-TANGENT-FINITE.** 有限線形部による接線方向の剛性を全体群から局所補曲面の群へ拡張する。全体線形群が無限でも、局所線形群が有限で、その各非孤立残余弧成分が正則 C^1 開部分弧を含めば、当該成分の実在同期は有限になる。

**STAB-CENTER-MODULE.** J-ANGLE-STAB の例外を作る実際の回転安定化中心を、相対並進部分群の剰余類として正確に記述する。同じ乗数の異なる二中心はその差の円分整数加群を並進群に強制する。同一向き運動の少数ピース証人では回転中心の係数体次元予算を与える。これは任意 Jordan の定理であり、無条件の ANGLE-ORBIT は仮定しない。

一般の d_J=d_poly、実在反例、および未決着組の正確な最小値は本稿では決めていない。C12 の4ピース閾値について既知の3組に上の3組を加え、未決着候補を6組に減らす。以下は固定資料の紙上定理を前提とする完成した紙上証明であり、Lean 形式化・第三者査読・文献上の優先権確認は未実施。

## 1. 固定入力・前提とする定理

- [本研究 R01](https://github.com/tara-sooo/math/blob/b222708095de65dd7d7ba71ac3fa031bed6dc42b/research/regular-polygon-dissection-equivalence/ROUND-01.md) §§2–6：IRR、REGULAR-NO-CENTER、PROPER-CLOSURE-POLY、J-ANGLE-STAB。
- [一般同値性 R09](https://github.com/tara-sooo/math/blob/0242b1a4beb2e3fe5d7d107d0993198a83c8732d/research/curved-polygonal-dissection-equivalence/ROUND-09.md) §§2,4,6–7：EXTERIOR-RETURN-COUNT、CONVEX-CORE-REDUCTION、BUDGET-WORD。一般凸の外周キャップ構成は元のピース数保持を保証しないので、本稿の4ピース定理の証明には用いない。
- [凸同値性 R03](https://github.com/tara-sooo/math/blob/670fe5bfd8a3c8a513821ae9717bb8a4579a3886/research/convex-polygon-dissection-equivalence/ROUND-03.md) §§0,3–6：CONVEX-16、RATIONAL-6、制限付き増幅。これらの共通中心回転機構は R01 の正多角形排除と両立する。独立偏角強制を正多角形の一様外角へ無条件に移さない。
- [独立 R01–02](https://github.com/tara-sooo/math/tree/76eeb30042e5350bd4fd1e60cf5b92a0e7fc2f1b/research/regular-polygon-dissection-independent)：FLAG、半線形係数体と並進予算。特に R01 §§1–2、R02 §1。
- [一般理論 R01–08](https://github.com/tara-sooo/math/tree/f38a5fa05cf49110997a1d8f084502750e80b929/research/regular-polygon-dissection-theory)：[R03 §2](https://github.com/tara-sooo/math/blob/f38a5fa05cf49110997a1d8f084502750e80b929/research/regular-polygon-dissection-theory/ROUND-03.md) IRR、[R05 §§2–3](https://github.com/tara-sooo/math/blob/f38a5fa05cf49110997a1d8f084502750e80b929/research/regular-polygon-dissection-theory/ROUND-05.md) GAP、LOCAL-ORBIT、LHP、LOW-POLY、[R08 §§6,8](https://github.com/tara-sooo/math/blob/f38a5fa05cf49110997a1d8f084502750e80b929/research/regular-polygon-dissection-theory/ROUND-08.md) C12 と既知の閾値同値性。
- R01 から引き継ぐ [一般下界 R01–09 固定点](https://github.com/tara-sooo/math/tree/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds)（以下 B1–B9）。[B1 §§1–2](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-01.md) の有限外周帰還・owner-cylinder・ANGLE/EULER、[B2 §1,§9](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-02.md) TF/SCV/TFL/SQARC/OCTB、[B3 §1,§3](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-03.md) BETA/CB および正方形対(4j+2)の分類、[B5 §7](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-05.md) CLASS3、[B9 §3.1](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-09.md) CIRANGLE。B7 §9 は正方形―正十角形に対する追加排除であるが、本稿の閾値同値性には不要。
- [一般同値性 R01–08 固定点](https://github.com/tara-sooo/math/tree/1379a5e0b6c501a196ddf05297258a875862c086/research/curved-polygonal-dissection-equivalence)：[有限同期 B,C](https://github.com/tara-sooo/math/blob/1379a5e0b6c501a196ddf05297258a875862c086/research/curved-polygonal-dissection-equivalence/FINITE-SYNCHRONIZATION-AND-TWO-PIECES.md)、R02 §§2.1–2.2 の LINE-LHP/CIRCLE-LHP、R03 §6 の TANGENT-FINITE、R04 §5 と R05 §6 の IET 負対照。R01 で指定された既存4ピース分類も一般理論 R05/R08 経由で使用する。

固定資料の全証明を再査読したという主張ではない。以下の新しい4ピース排除は B1–B3 の正則性を仮定しない有限外周インターフェースを使用し、LOW-POLY で実際の同数構成を得る。大規模なマッチング列挙、実数の数値最適化、全境界の有限同期仮定は使わない。

## 2. 外周・補曲面インターフェースと共通補題

### 2.1 記法

owner-cylinder 閉曲面 X、二つの外周 cap と有限の外周帰還帯の近傍 N、その補曲面 P を B1 の意味で使う。各 P は境界付き連結コンパクト曲面。各境界回路は一つ以上の refined exterior vertex を含む。N は cross return があれば連結、なければ二成分。X は連結。disk complement は境界回路が一つであり、N が二成分なら両 cap にまたがれない。

k ピースに対し R=2(k-1)。親を m,n と順序付け、P に入る親の真の頂点数を t,v、二配置の物理資源を p,q、refined flat の総数を w とする。B1 ANGLE/EULER より

    delta=q-p=2t/m-2v/n in Z,
    2chi(P)=t+v+w-p-q,
    p=(t+v+w-delta)/2-chi(P),
    q=(t+v+w+delta)/2-chi(P),
    sum p=sum q=R.

資源は元の物理多重点で deg-2 を数え、各真の外周 root は少なくとも1を消費する。added cut は真の root と区別する。tip-free P は chi<=0、w は正の偶数（少なくとも2）。tip-bearing P は chi<=1。w=t+v-delta mod2。

W=sum w、g0=tip-bearing P の個数、h=tip-free P の個数、f=W-2h とおくと B3 BETA は

    beta_tot := sum_P (1-chi(P))
              = g0 - (m+n-4(k-1))/2 - f/2.        (BETA)

各 1-chi(P) は非負整数（補曲面の自由階数）。f は tip-bearing P の w の総和と tip-free P の w-2 の総和である。従って f は奇数 w を要する tip-bearing group の個数以上。

beta_tot<=1 なら全 P が disk/annulus/Mobius band。beta_tot<=2 で負 Euler P があれば、唯一の負 P は chi=-1、残りはすべて disk。特にその場合 h<=1（tip-free disk は存在しない）。h=1 なら負 P はその tip-free P で、他は全部 tip-bearing disk。

### 2.2 Cross block と端点所属の補題

短辺を1、長辺を L>1 とする。以下の「例外 flat」は B3 の exceptional flat であって一般 Jordan 境界の非直線点を意味しない。すなわち w=2 の tip-free P の flat を regular として、それ以外を exceptional とする。

B3 CB により、実在 cross 区間を regular flat を通して連結した compressed crossing block は一方の長辺と一方の短辺の中の区間であり、長さは一致して 0<length<=1。両端は真の tip または exceptional flat で、端点の補曲面所属は相手側でも同じ。長辺側の exceptional flat 数を E_L、block 数を C_b とすれば

    C_b <= E_L+floor(E_L/(ceil(L)-1)).              (CB)

regular flat で cross/noncross の切り替えがないことがこの圧縮の根拠である。圧縮した block が一個の運動語に対応するとは仮定しない。長辺全体を覆う block は存在しない（L>1）。従って一つの block の長辺側の二端がともに長辺親の tip になることはない。

以下の三つの端点事実を繰り返し使う。

(A) ある P の全 refined vertices が一方の cap にあれば、その P に属する頂点に cross endpoint は存在しない。帰還による相手端点は同じ境界回路、従って同じ P にあるからである。これは disk に限定しない。

(B) mixed disk P がある cap にただ一つの refined vertex x を持つなら、x の両側の外周区間はともに cross（SCV）。同一 cap への帰還なら相手も x に終端し、x だけの閉じた回路を形成して mixed disk の単一回路に矛盾する。この x が exceptional flat なら、圧縮後も二つの異なる block が x に接する。

(C) 長辺側で block の許される端点がただ二つの distinct exceptional flats のみなら、block は高々1本。同じ full side にあるときだけ、その二点間の区間が唯一の候補。より一般に一点 x に接する block は高々2本で、二本なら x の両側にある。どの block も非退化で同一 full side 内にあるためである。両 cap で共通に使える。

特に長辺側の許容端点が一つの exceptional flat x と長辺親の真の tips だけであり、x が唯一の長辺側 vertex である mixed disk に属するとする。B と、二つの長辺 tip を結ぶ block は不可能という事実から、cross block はちょうど二本で双方 x に接する。その外側端は x の存在する full side の両端 tip であり、長辺側の長さ和は L となる。短辺側で二本が同じ exceptional flat に接し外側端が両側の真の tip なら、長さ和は1となって矛盾する。この **L-vs-1** の適用は後で端点所属から逐一確認する。

B1 の正多角形有限外周インターフェースでは return pair は自由な二元対（同じ区間を自身に写す pair はない）。従って長辺のうち未分割の whole long side は他の whole long side としか対にならず、その個数は偶数。特に正方形の refined flats がちょうど1なら未分割辺3本となって不可能。no-cross なら正方形の全 refined intervals 数 4+W_S が偶数である。

## 3. TH38-POLY — 正三角形・正八角形の完全な4ピース多角形化

### 3.1 角度と根の予算

八角形の辺を1、三角形の辺を L とする。面積公式から

    L^2=8(1+sqrt(2))/sqrt(3)>9,
    D_oct^2=4+2sqrt(2)<7.

例えば sqrt(2)>7/5, sqrt(3)<7/4 より第一の厳密不等式、sqrt(2)<3/2 より第二。従って L>3 かつ L>D_oct。三角形の相異なる2頂点を同一 owner に含めることは不可能（像の直径制約）。三角形の各開辺には少なくとも一つ真の open root が必要。なければ開辺の所有者は一定で閉性により両端 tip を含む。ゆえに

    W_triangle >= B_triangle >= 3.                 (TR3)

k=4、m=3,n=8。ANGLE より

    t in {0,3},   v in {0,4,8}.

これは 2t/3-v/4 が整数であることの直接の帰結。tip unit は三角形1単位、八角形2単位。g0<=3。g0=3 なら純 tip 分割 (3,0),(0,4),(0,4) に限られ、三群とも w 奇数。g0=2 なら (3,0),(0,8) または (3,4),(0,4)、奇数 w の群が一つ。g0=1 なら (3,8) で w 奇数。BETA は

    beta_tot=g0+1/2-f/2 <=2.

負 Euler P が存在すると仮定すれば beta_tot=2。よって次の二ケースのみ：
- g0=2,f=1;
- g0=3,f=3.

その場合 h<=1、W=f+2h。tip-bearing 群の w は上記のパリティ最小値を取り、もし tip-free P があれば w=2,chi=-1。他は disk。h=0 なら一つの tip-bearing P が chi=-1、残りは disk。

### 3.2 g0=2,f=1 の完全排除

TR3 により h=0 (W=1) は不可能。h=1,W=3。全3 flats は三角形にあり、うち二つは tip-free P の regular flats、一つが exceptional。

純 tip 分割 (3,0),(0,8) なら (3,0) 群 w=1 は三角形の flat、八角形群 w=0。三角形群と tip-free P は三角形 cap のみに属し、八角形群は八角形 cap のみに属する。cross がなく（A）、N の二成分を結ぶ P もないため X の連結性に矛盾。

mixed 分割 (3,4),(0,4) なら後者が w=1 の disk、唯一の三角形 flat を持つ mixed disk である。B よりその exceptional flat に二本の cross block が接する。しかし E_L=1、L>3 なので CB より C_b<=1。矛盾。

### 3.3 g0=3,f=3,h=0 の完全排除

三群は純 tip 型 (3,0),(0,4),(0,4)、各 w=1、W=3。全3 flats は三角形にあり、TR3 により各辺にちょうど一つずつ。八角形の二つの tip-bearing P のうち少なくとも一つは disk（負 P は一つだけ）。その disk は唯一の三角形 flat で両隣の区間を cross させる（B）。この full triangle side はただ一つの flat で分割されているので両区間の長さ和は L>3。一方各相手区間は短辺内、長さ<=1、和<=2。矛盾。

### 3.4 g0=3,f=3,h=1 の完全排除

W=5、すべての tip 群は disk、各 w=1。唯一の tip-free P は w=2 であり、この二 flat は regular。三角形 tip disk を T、八角形の二つの tip disk を O1,O2 と呼ぶ。

T の一つの flat が三角形にある場合、T は純 cap disk でその3 tips と flat のすべては cross endpoint になれない（A）。従って長辺側の compressed block の可能な両端は O1,O2 の flat が三角形にあるものだけ。どちらかの flat が三角形にあれば、その O disk は mixed で B により二本必要だが、C から高々一本。どちらも三角形になければ、TR3 により tip-free P の二 flat はともに三角形、すべての P は純 cap で cross もない。X の連結性に矛盾。

T の flat が八角形にある場合、E_L=a は三角形にある O1,O2 の flat の数であり、TR3 から a>=1。a<=2、L>3 なので CB は C_b<=a を与える。a=1 なら mixed O disk が B により二本を要して矛盾。a=2 なら両 O disk が各二本、合計4本分の端点 incidence をその二つの exceptional flat で要する。高々2本の block は双方とも両端がこの二点でなければならない。しかし C により同じ二点を結ぶ distinct block は高々一本。矛盾。

以上すべての負 Euler ケースが消えた。残る任意の4ピース Jordan 証人は全 P が chi>=0。LOW-POLY を適用すれば実際の全個別等長変換を保持した4ピース多角形 Jordan 証人となる。CLASS3 と合わせて (3,8) の4ピース閾値同値性を得る。QED.

この証明は (3,8) の4ピース解が存在しないとは言っていない。既存 C12 からこの組を削除しない。

## 4. SH47-POLY — 正方形・正七角形の完全な4ピース多角形化

### 4.1 共通予算

七角形辺を1、正方形辺を L とする。L²=7 cot(pi/7)/4。U_j の増加より L>1。また cot x<1/x (0<x<pi/2) なので L²<49/(4pi)<4。従って 1<L<2、辺長比2ではない。

m=4,n=7。p は square placement の資源。B2 SQARC により square exterior roots の個数 J_S>=2、split square tips を s_S として

    4+s_S <= 2J_S.

特に square refined flats が零なら全4 tips は split している。全 square tips が unsplit なら少なくとも2 genuine open roots が必要。各 square tip split はその P の p を少なくとも1消費する。

ANGLE より t in {0,2,4}, v in {0,7}。square half-tip unit が二つ、heptagon unit が一つ。g0=3 なら (2,0),(2,0),(0,7) で w は三群とも奇数。g0=2 なら (4,0),(0,7) または (2,7),(2,0) で奇数 w の群が一つ。g0=1 なら w 奇数。BETA は再び

    beta_tot=g0+1/2-f/2 <=2.

負 P があると仮定すると g0=2,f=1 または g0=3,f=3、h<=1。各 w はパリティ最小値、唯一の負 P は chi=-1、残りは disk。h=1 なら負 P は w=2 の tip-free P。

以下、純 square half-tip disk (2,0),w=1 の p=0 であることを使う（delta=1、p=(2+1-1)/2-1）。これはその2 square tips が unsplit で、同 P に真の square root がないことを含意する。flat は square 上なら added cut でしかない。

### 4.2 g0=2,f=1,h=0 (W=1)

square flats はちょうど1ではあり得ない（§2.2 whole long side parity）。従って0、すべての square tips が split。さらに B1 §2.3 により W=1 で L!=2 なら cross は不可能（唯一の split side から cross が出るなら二つの proper intervals が双方 whole short sides で L=2 となるため）。

純 tip 分割 (4,0),(0,7) なら square 群の w=0, delta=2 なので p=1-chi<=2、split square tips 4 に不足。

mixed 分割 (2,7),(2,0) なら mixed 群は no-cross で disk になれない。従ってそれが負 P、他方は w=1 の square half-tip disk で p=0。そこに2 split tips があることに矛盾。

### 4.3 g0=2,f=1,h=1 (W=3)

tip-bearing 群はすべて disk、tip-free P は w=2 で negative。

純 tip 分割なら square 群 (4,0),w=0,delta=2,chi=1 なので p=0、全 square tips は unsplit。heptagon 群は w=1。

heptagon disk の sole flat が square にある場合、唯一の square vertex を持つ mixed disk なので B により二本の cross blocks が必要。一方 square tip 群は純 cap で全 square tips が cross endpoint にならず、長辺側の exceptional flat は heptagon disk の一つだけ。非退化 block の二端を置けない。矛盾。

heptagon disk の flat が heptagon にある場合、E_L=0 なので CB より no-cross。square の真の open roots は square disk (p=0) と heptagon disk (square vertex 無し) には置けないので、少なくとも2 roots は tip-free P の二 flat に一致する。ゆえに tip-free P も square cap のみで全 P が純 cap、X の連結性に矛盾。

mixed tip 分割なら (2,7),w=0 の mixed disk と (2,0),w=1 の disk。後者の flat が heptagon にあるなら E_L=0 で cross 無し、mixed disk があることに矛盾。後者の flat が square にあるなら純 cap disk、その square tips と flat に cross endpoints を置けない。長辺側で許容される端点は (2,7) 群の二つの真の square tips だけ。しかし二つの長辺 tip を結ぶ block は不可能（L>1）。また no-cross になり矛盾。

### 4.4 g0=3,f=3,h=1 (W=5)

二つの square half-tip disk S1,S2 と pure heptagon-tip disk H、各 w=1。唯一の負 P は w=2 の tip-free P。S1,S2 の p=0 なので全 square tips は unsplit。a を S1,S2 の flat が heptagon にある群の個数、b を H の flat が square にあれば1、なければ0とする。

長辺側で cross block の端点になり得るのは、heptagon flat を持つ square 群の真の square tips（2a 個）、および b=1 の場合の H の square flat x のみ。他の exceptional flats と tips は純 cap disk に属し（A）禁止される。tip-free P の二 flat は regular で圧縮後の端点にはならない。

b=0 なら二つの長辺 tip を結ぶ block は不可能なので no-cross。a>0 なら mixed disk があり矛盾。a=0 なら全 square tips が unsplit かつ S1,S2 の p=0、H は square vertex を持たず、必要な2 open roots は tip-free P の2 flat にある。従って tip-free P も純 square で全 P が純 cap、連結性に矛盾。

b=1 なら H は唯一の square vertex x を持つ mixed disk。B により x に二本の blocks が必要。長辺側で他に exceptional flat の許容端点がなく、二つの長辺 tip を結ぶ block もないので cross block はちょうど二本、両方 x に接し、他端は square tips。a>=1 である。

短辺側で x の相手端点は H の真の heptagon tip しかない（H の唯一の flat は square にある）。従って各 short block は一端が heptagon tip、他端が mixed square 群の heptagon flat。a=2 なら二つの mixed square disk が各自 sole heptagon flat で2本を要求する（B）。二本の block はそれぞれ heptagon tip 端を一つ持つので合計2 flat incidences しか供給できず、必要4に不足。

a=1 なら長辺側の2 blocks は x と唯一の mixed square 群の二 tips を結び、同じ square side の全区間を覆う。その長さ和は L。短辺側では二本とも同じ mixed square 群の sole heptagon flat を一端とし、他端は H の heptagon tips。二本はその flat の両側にある同一 full heptagon side の区間であり、真の tips に達するので全区間を覆う。長さ和は1。等長対応により L=1、矛盾（L-vs-1）。

### 4.5 g0=3,f=3,h=0 (W=3)

同じ tip 分割で各 w=1、ただし一つの tip-bearing P が負。H が負なら S1,S2 は p=0 の disk、全 square tips unsplit。square の真の open roots は H の sole flat 以外に置けないため高々1。SQARC に矛盾。

従って負は S1 または S2、H は disk。a,b は前節と同じ（ただし一つの square 群は nondisk）。純 cap に関する A は nondisk にも有効。

b=0：H は純 heptagon cap disk、短辺側で cross endpoint に使えるのは heptagon にある square 群の flat だけ。a<=1 なら非退化区間の二端を置けないので no-cross。a=2 なら E_L=0 なので CB で no-cross。いずれも no-cross である。a=0 なら全 P が純 cap で X が非連結、a=2 なら square 群の一方は mixed disk となり no-cross に矛盾。a=1 なら square flats は1（4+W_S が奇数）なので不可能。

b=1：H は sole square vertex x を持つ mixed disk で2 blocks を要する。a=0 なら長辺側の許容端点は x だけ、矛盾。a=2 なら square flats は x の一つだけ、whole long side parity に矛盾。a=1 なら前節と同じ L-vs-1 が適用できる。詳しくは、長辺側の端点候補は x と sole heptagon flat を持つ square 群の二 tips のみ。二本の block が x の両側から二 tips まで達する。短辺側は H の heptagon tip と当該 square 群の sole flat に端点があるので同じ短辺を完全に覆う。負 P が当該 square 群であっても、端点が同じ P に属するという必要条件だけでこの結論は成立し、その全境界回路を同一視していない。従って L=1 で矛盾。

負 Euler P は全て排除された。任意の4ピース Jordan 証人は LOW-POLY により同数・同運動で多角形化できる。CLASS3 により (4,7) の4ピース閾値同値性。QED.

(3,8) と (4,7) では共通して rank-two の有限位相分類を始点にするが、三角形の各辺 root 制約と正方形の pure half-tip 資源零は異なる決定的入力である。新しい下界値や実在4ピース構成は得ていない。

## 5. SQ-LOWER-POLY — 正方形・正(4j+2)角形の下界到達時

j>=1, n=4j+2, k=j+2。B3 §3 の一般 equality-family の結果を使用する。具体的に n-gon を第一 cap、square を第二 cap として

    t=(2j+1)i, v=2s, sum i=sum s=2,
    p=ji+(3s+w)/2-chi,
    q=(j+1)i+(s+w)/2-chi,
    w=s mod2, sum chi=1+W/2,
    beta_tot=g0-1-f/2 <=2.

この階数2に到達する場合は B3 §§3.1–3.3 が二つの全プロファイルだけに限定している。いずれも no-cross、ちょうど二つの mixed annuli（各々 square flat と n-flat を一つずつ、別々の境界回路に持つ）、他は純 cap disks。W=4 または6。階数2の negative complement は残らない。

この分類が正則性を仮定していないことを B3 の §0–1 と確認した。ここで「beta_tot=2」を「chi=-1 の P が存在する」と取り違えないことが本稿の新しい閾値帰結の鍵である。beta_tot<=1 も当然 LOW-POLY の範囲。従って全ての証人が LOW-POLY の条件を満たす。

すべての個別運動と枚数を保持した多角形化を得る。k=j+2 は B1/B2 の一般下界であり、それ未満の Jordan 証人は存在しない。したがって

    d_J(4,4j+2) <= j+2  iff  d_poly(4,4j+2) <= j+2.

j=2 により (4,10) の4ピース閾値同値性。j=1 は (4,6) の3ピース下界に対応する（CLASS3 で実際には不可）。j=1,k=4 について同じ階数分類を流用することはできない。

これは B3 の分類と一般理論 R05 LOW-POLY の合成による成果であり、B3 の位相分類を新たに発見したとは主張しない。一般にその組の多角形上界が j+3 と別途証明されれば、この閾値同値性だけで最小値同値性も従う（候補が j+2,j+3 の二値だから）。(4,10) についてそのような上界を本稿では得ていない。

## 6. RANK2-HOL — 実在局所階数2の群分類

### 6.1 基本事項

以下は全体 G でなく、一般理論 R05 LOCAL-ORBIT における一つの補曲面 P の based affine holonomy H_P である。境界回路の実在 endpoint walk は元の物理点へ戻るため、その評価等長変換は固定点を持つ。境界の向き保存性から恒等または回転。B9 CIRANGLE により回転角は、P の各境界回路に属する二 cap の内角の差（全体符号を除く）mod 2pi。regular parents では rational multiple of pi、従って有限位数である。これは局所群の全生成元が有限位数という意味ではない。

閉包に関する群分類、有限残余条件は一般同値性 R02 §§2.1–2.2、一般理論 R05 §3 を使う。以下で離散、または有界軌道が有限本の平行線に入ると示せば、その P の実在同期は有限となる。コンパクトで有限線形部なら群自体が有限、同様。コンパクトで無限線形部なら非孤立残余は円弧に限られる。すべての P がこれらの有限同期条件か zero-GAP を満たせば有限同期定理 B で同数・同運動の多角形化が可能。

chi=-1 のコンパクト連結境界付き曲面は以下の四種類。提示式は標準の曲面群表示、境界ループは適切に basepoint へ運んである。向き反転する basing は回転を逆向きにするだけで以下の位数・固定点の議論に影響しない。H_P はこの表示の実在等長変換像なので、自由生成元と境界関係を保つ。

### 6.2 一穴トーラス

向き保存生成元 a,b の境界語は [a,b] の逆（向きの取り方は無関係）。SO(2) の可換性により [a,b] の線形部は恒等。境界評価は固定点を持つので並進部分も零。ゆえに a,b は等長変換として可換。

一方でも非恒等回転なら、それと可換な全等長変換はその一意な固定点を固定する。従って共通中心・コンパクト閉包。両方並進なら二つのベクトルの整数包。独立なら格子、従属なら一方向群であり、全平面並進閉包にはならない。いずれもコンパクト無限回転の場合を除き有限同期。

なお境界語が owner free graph で freely trivial なら GAP の自由消去により当該 P は zero-GAP。単に評価 [a,b]=id だけではこの結論は出ない。

### 6.3 一穴 Klein 瓶

向き反転生成元 a,b に対して境界語は a²b² の逆。a²,b² は並進であるから、境界の固定点条件で

    a²b²=id.

両方真の鏡映なら、軸が平行の場合は離散二面体群、交差の場合は交点を固定するコンパクト群（一致なら有限）。一方が nonzero glide reflection なら a²,b² の非零並進は反対ベクトルであり、両軸は平行、glide の向き付き量は反対。座標を選べば

    a(x,y)=(x+u,-y),    b(x,y)=(x-u,2h-y).

このとき a²=(2u,0) の並進、ab=(0,-2h) の並進。これらの整数包は格子またはその低階数退化で、a,b による共役で不変。商では a²=ab=1 なので高々二元。従って H_P は離散。この議論でも全平面並進閉包は不可能。

### 6.4 Pair of pants（三穴球面）

三つの境界語 a,b,c は abc=id。H_P=<a,b> であり各元 a,b,c は恒等または有限位数回転。線形部の生成群は有限巡回、位数を q とする。

q=1 なら a=b=id。q>1 で少なくとも一つの非恒等回転の中心を原点にし、a(z)=u z、b(z)=v z+t と書く（必要なら生成元を交換）。u,v は q 乗根。任意語の並進部分は t Z[zeta_q] に属する。q in {2,3,4,6} ならこの加群は平面の離散格子または低階数退化（q=2 では Z、q=3,4,6 では二次虚円分体の整数環）。線形部も有限なので H_P は離散。

q がそれ以外なら、共通中心を持つ場合は有限。二つの非恒等回転の中心が異なる場合は非零並進を含む（交換子が恒等なら中心一致）。その共役は位数 q の回転に不変。非結晶学的回転は非零の離散並進格子も一方向連続群も保てない（階数2格子なら回転行列のトレースが整数となり位数は1,2,3,4,6）。従って局所閉包に全平面並進が入る。この場合は有限同期を自動的には結論しない。

よってこの位相型の全平面型は有限だが非結晶学的な可視回転群と異なる中心を必要とする。純回転の有限線形部だけから離散性を推論してはいけない。

### 6.5 二穴射影平面

標準表示を a²bc=id とする。a は向き反転元、b,c は境界回転（または恒等）、H_P=<a,b>。b の回転位数 q は有限。

q=1 なら c=a^(-2) は並進で固定点を持ち恒等、a は真の鏡映、H_P は有限。

q=2 なら b は半回転。a を任意 glide を許す座標表示、b の中心を (p,r) とし

    a(x,y)=(x+u,-y),    b(x,y)=(-x+2p,-y+2r).

a² は (2u,0) の並進、(ab)² は (0,-4r) の並進。これらの整数包 K は離散であり、a,b の線形部で不変なので正規部分群。K を法とすれば a²=b²=(ab)²=1、従って商は可換な二つの involutions で生成され高々4元。H_P は離散。u,r のどちらかが零でも成立。

q>=3 なら b の中心を原点とし、b(z)=u z (u primitive q-th root)、a(z)=S z+t と実線形表記する。S は線形鏡映で S R_u S=R_(u^-1)。実際の並進群 Lambda_P は

    (1-u^-1)t in Lambda_P,
    S((1-u^-1)t)=(1-u)St in Lambda_P,

を含む。第一は a b a^(-1) b の評価、第二は a による共役。さらに b による共役で両ベクトルの Z[u] 包を含む。一方任意語の並進部分は

    K=Z[u]t + Z[u]St

に属する（この加群は R_u,S で不変で、全生成元の並進部を含む）。

t=0 なら共通中心で有限。q in {3,4,6}, t!=0 とする。F=Q(u)。St/t in F なら分母を払って K は t/D Z[u] に含まれる（ある正整数 D）、従って H_P は離散。逆に St/t notin F なら上の二つの実在並進の Z[u] 包は有理線形独立な階数2格子を二つ供給し、全体の整数階数は少なくとも4。平面離散並進群の階数は高々2。q>=3 の回転は一方向連続群の直線方向も保てないため、閉包に全平面並進が入る。これで q=3,4,6 における正確な群判定を得た。

q>=3 が非結晶学的で t!=0 なら最初の実在非零並進と位数 q の回転から同じ格子障害で全平面並進閉包。特に a が真の鏡映で q=3,4,6 の場合は t が S の反固定方向なので St=-t、離散条件を満たす。

この §6.5 は全体群の離散性を必要としない。反転生成元が finite-order linear part を持っても glide の長さと中心のずれの独立性により局所稠密並進を生む場合があることを明示する。

## 7. TWO-FLAT-R2 と正方形・八角形への適用

### 7.1 tip-free w=2 の rank-two complement

chi=-1, w=2, t=v=0 とする。全境界回路は refined exterior vertex を持つから境界回路数は1または2。三穴球面は不可能。

2回路なら二穴射影平面。各回路の唯一の refined vertex は flat なので CIRANGLE は半回転（angle +/-pi）を与える。§6.5 q=2 により H_P は離散。従って finite residual synchronization。

1回路なら一穴トーラスまたは一穴 Klein 瓶。§§6.2–6.3 により H_P は離散・一方向型・コンパクトのいずれか。全平面並進閉包はない。特に局所線形部が有限なら全場合で有限同期。局所線形部が無限ならコンパクトであり、CIRCLE-LHP より実在非孤立残余は有限個の円上の弧（または全円）に限られる。円弧が無い場合も有限同期。

この結論は P の局所固定点を全体固定点と同一視しない。REGULAR-NO-CENTER を局所 H_P へ適用してコンパクト型を排除することはできない。以上が TWO-FLAT-R2。

### 7.2 正方形・正八角形の rank-two 残余

B2 §9 OCTB より k=4 で beta_tot<=2。octagon tip 数 t=2i、square tip 数 v=j、i-j even とし、r=(i+j)/2。sum r=4、w=r mod2、sum chi=W/2。負 P があれば唯一の rank-two P、他はすべて disk。

W=8 は sum chi=4 と g0<=4 で負 P 不可能。W=0 は B2 §9.1 の既知の annuli 型。W=2 の既存の詳細分類は変更しない。

W=6 では rank-two P があるためには総補曲面数5 (beta_tot=2) が必要。g0<=4、h<=1 より g0=4,h=1。四群とも r=1,w=1、唯一の tip-free P は w=2,chi=-1。よって TWO-FLAT-R2 によりこの W=6 の negative-residual 全クラスが、局所線形部有限なら固定運動で多角形化できる。局所線形部無限でも全平面並進型は排除され、唯一残るのは一境界回路のコンパクト円弧型。

W=4 では総補曲面数4。h<=1 より次の二ケースのみ：
- g0=3,h=1、r partition (2,1,1)。tip w は 0,1,1、tip-free w=2,chi=-1。TWO-FLAT-R2 を適用。
- g0=4,h=0、r partition (1,1,1,1)、各 w=1。一つの tip-bearing P が chi=-1。他は disk。この P は §§6.2–6.5 で判定できる。とくに三穴球面で境界回転の生成位数が1,2,4（角度格子 pi/4 なので可能位数は1,2,4,8）なら離散、二穴射影平面の half-turn 境界型も離散。

従って正方形・八角形について新しい多数の固定運動多角形化クラスを得る。ただし W=4 tip-bearing の全位相、コンパクト円弧型の全排除は未完成であり、(4,8) 全体の4ピース閾値同値性も d(4,8)=4/5 の数値判定も主張しない。

### 7.3 LOCAL-TANGENT-FINITE

一般 R03 §6 の TANGENT-FINITE の局所化。局所 H_P の線形部が有限とする。各非孤立残余弧成分について正則 C^1 な開部分弧が存在すればその P の残余は有限である。

証明：有限種のうち両側 secant tangent line が存在する種の方向だけを記録する。実在残余点 y に tangent があるとき、y へ至る合法経路上の最後の種 x を取る。以後は普通の継ぎ目 germ の等長輸送のみである（元マーク外の F 補集合はすべて非マーク、実在多重点接触で F 外に着地すればまた種である）。従って y の tangent は x の tangent の輸送である。

LOCAL-ORBIT の証明で用いる有限個の slot への basing path sigma を取れば、その実際の語の等長変換は eval(sigma) h, h in H_P。これは位置だけでなく実際の語の評価の等式であり、その線形部にも適用される。よって各 slot の到達 tangent 方向は有限集合に入る（有限種、有限 slot、有限局所線形部）。全体線形群の有限性は不要。

正則 C^1 開弧上では tangent が連続で、実在残余は稠密であるから有限集合内の一定値。従ってその開弧は直線となり、R01 の非孤立残余が局所直線弧を持たないという有限ギャップ閉包定理に反する。全非孤立成分がそうした開弧を持つという仮定の下では非孤立成分が存在せず、有限ギャップ閉包定理により残余は有限。QED.

任意 Jordan が C^1 部分弧を持つとは仮定しない。全平面並進型に残る特異 IET 材料の排除は別の問題である。

## 8. STAB-CENTER-MODULE — 実在安定化回転の代数予算

R01 J-ANGLE-STAB の定義を使う。全体相対群を G、並進部分群のベクトル加群を Lambda とする。複素座標で向き保存等長変換を z->u z+b と書く。u!=1 を線形像の実際の回転乗数とする。

### 8.1 中心の剰余類と円分並進

乗数 u の一つの実際の群元の中心を c_u とする。乗数 u を持つ G の全元はこの一元に左から Lambda の並進を合成したものだから、その固定点集合（回転中心全体）は厳密に

    C_u = c_u + (1-u)^(-1) Lambda.                 (CENTER-COSET)

従って x,y が同じ u の中心なら

    (1-u)(y-x) in Lambda.

特に x,y が同じ G 軌道で、x の安定化群が u を含む場合、共役で y の安定化群も u または u^(-1) を含む。逆元を取れば u に揃えられる。従って上式を適用できる。これに回転 u による並進の共役を繰り返せば

    (1-u)(y-x) Z[u] subset Lambda.                 (CENTER-MODULE)

u が位数 q の原始根で x!=y なら Lambda の有理階数は少なくとも phi(q)。q notin {1,2,3,4,6} なら閉包に全平面並進が入る。例えば素数 p>=5 の有限回転が親頂点を中心として実在すれば、REGULAR-NO-CENTER によりその点の軌道は singleton ではないので、同じ軌道の別点との center module から rank_Q Lambda>=p-1 となる。

ここでは実際の G を使用しており、閉包中の仮想回転を群語と見なしていない。

### 8.2 J-ANGLE-STAB からの具体的な素数制約

一方の親が奇素数 p 角形、他方の辺数 n が p の倍数でないとする。一点軌道 X の p 角形側頂点数が 0<N_p(X)<p であれば、R01 の

    2 ell_x (N_p/p-N_n/n) in Z

に p 進分母を比較して p|ell_x を得る。ell_x=q_x/gcd(q_x,2)、p 奇数なので p|q_x。その軌道の全点を中心とする位数 p の回転が実際の G に属する。p>=5 なら §8.1 の円分並進と稠密閉包が強制される。逆に相対線形部に位数 p の回転が無ければ p 角形の全 p tips は単一の点軌道に属する（他方の頂点も同じ軌道かは別問題）。

これは通常の ANGLE-ORBIT の無条件拡張ではない。例外を許したうえでその例外の費用を実際の群の並進・中心に移した定理である。

### 8.3 FLAG の係数体予算との結合

同一向きの個別運動なら正規化後に G は向き保存。F=Q(u_2,...,u_k) を線形乗数の体とし、少なくとも一つの非恒等回転生成元があるならその中心を原点に取る。生成元の一つの並進部分が零になるので

    V=span_F(b_2,...,b_k),    dim_F V <= k-2.

全語の並進部分は V に属する（乗数と逆が F にある）。従って任意の非恒等回転元の中心 b/(1-u) は V に入る。これは independent R02 の CENTER 予算を実際の回転安定化中心の集合へ適用したもの。親の幾何学的中心が原点である必要はない。

p が奇素数で [F(zeta_p):F]=p-1 とする。p 角形の頂点 c+z zeta_p^j (z!=0) は F 上アフィン独立。実際、アフィン関係の係数和は零、zeta_p の関係は最小多項式 1+X+...+X^(p-1) の倍数に限られ、係数和零からその倍数は零。従って非恒等回転の中心になっている p 角形頂点は高々 dim_F V+1 <= k-1 個。

この条件のもと、p 不整除の相手辺数に対し p 角形全頂点が単一の軌道に強制され、p>k-1 ならその軌道の安定化群は非恒等回転を一つも持てない（共役で全 p 頂点が回転中心になると予算を超える）。特に k=4, p>=5。有限相対回転群位数 q で p 不整除 q なら円分体次数が最大となるので適用できる。独立 R01 のより強い FLAG 排除が既に成立する場合もあり、新しい無条件ペア排除とは数えない。

混合符号でも共役不変 F を向き保存線形群から取り、線形鏡映を共役にする座標で V=span_F(b_i,bar(b_i)) を取れば全語の並進部分と非恒等回転中心が V に属する。dim_F V<=2(k-1) の予算および独立 R02 のより細かな正規化予算を使える。ただし同一向きの k-2 を無条件に混合符号に使ってはいけない。

## 9. 反例機構・最小値・次の残余

凸 R03 CONVEX-16 と RATIONAL-6 の機構は全体共通中心であるので R01 により正多角形へ直接移植できない。一般 R09 の予算超過後の運動強制も、多数の独立円周頂点に依存する部分を正多角形へ持ち込む方法は得ていない。本稿の center module は安定化回転のある群語を強制するが、所定の全個別運動を固定するものではない。

局所円弧交換は全体 G が非コンパクトでも残り得る。本稿で同数多角形化できなかった rank-two の主な局所型は、一穴トーラス／一穴 Klein 瓶の無限コンパクト局所群、二穴射影平面または pair of pants の全平面並進閉包型である。後二者では有限可視線形部でも実在無限残余が生じるか否かは別問題。LOCAL-TANGENT-FINITE により正則弧を持つ残余は排除できるが、IET 型の特異 Jordan 弧は残る。固定運動の障害を無制限最小値の下界と混同しない。新しい正多角形反例は構成していない。

C12 の現状（異なる辺数）：

| 組 | 4ピース閾値同値性 | 数値最小値 |
|---|---|---|
| (3,4) | 既知 | 両者4 |
| (3,9),(6,8) | 既知の一般理論 R05/R08 | 4ピース存在は未決着 |
| (3,8),(4,7) | 本稿 §§3–4：全負 Euler P 排除＋LOW-POLY | 4ピース存在は未決着 |
| (4,10) | 本稿 §5：SQ-LOWER-POLY | 4ピース存在は未決着 |
| (3,5),(3,6),(4,5),(4,6),(4,8),(5,6) | 未決着 | 既存範囲を維持 |

同じ辺数なら合同なので両最小値1。C12 外の異なる組では既存下界により4ピース以下は不可。従って厳密な最小値ギャップで d_J=4 の候補は残り6組に限定された。4ピース閾値を決着した組でも d_J>=5 の場合の一般同値性は別問題である。

次の具体的な課題は (4,8) の W=4 tip-bearing rank-two と W=4,6 の一境界回路コンパクト円弧型を、実在 owner 圏の枝と端点語、または円弧交換の所有者変更で取り除くこと。(3,6),(4,6) は既存5ピース多角形上界があるため閾値同値性を得れば両最小値の一般同値性も決まる。これらについて本稿は追加の無条件結論を出していない。

## 10. 検証・保存

新しい (3,8),(4,7) の証明は angle/Euler 資源の少数の整数分割と全負 P ケースの閉鎖による。角度方程式、root 下界、圧縮区間の端点所属、長さ保存だけを使うので曲線境界面積・長さ・微分可能性を仮定しない。q の局所分類は明示的な等長変換の合成と有限生成加群による。数値近似や matching の不成功を非存在証明に使用していない。

(4,10) は既存 B3 の分類を明示的に引用した新しい同数多角形化帰結であり、(3,8),(4,7) の負 Euler 排除と区別する。実際の多角形化手続きは有限残余定理 B と LOW-POLY の既存構成に従う。独立監査、Lean 形式化、すべての固定入力の全面再検証は行っていない。

Round 01 のコミット b222708095de65dd7d7ba71ac3fa031bed6dc42b から既存ブランチを継続し、この ROUND-02.md だけを追加する。他の研究ブランチと Context は変更しない。
