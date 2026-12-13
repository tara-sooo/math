# 正多角形間の最小分割合同 — Round 04：端点グラフの資源と二分岐交換剛性

2026-12-13 JST。正面積等面積の正多角形、閉 Jordan 円板による厳密閉被覆、内部の対ごとの素性、個別の任意平面等長変換（鏡映を含む）。一般境界の整長性、面積零、接線の存在を仮定しない。

## 0. 主結果

**TWO-PORT（一般 Jordan 残余の二分岐剛性）.** 非孤立残余が有限個の proper arcs/全円からなる既存の有限ギャップ定理の設定で、二側 material marked ports が高々2個の局所補曲面について、その局所線形群が有限なら実在同期は有限である。整長性を仮定しない。無限同期がある場合、二分岐の残余帯は theta graph の二区間交換へ還元され、その実際の二つの帰還等長変換の群はコンパクト無限型でなければならない。全体・局所 H_P が平面に稠密でも、実在帰還の小群を用いる。§2。

**ENDPOINT-DEFICIT（局所資源の厳密恒等式）.** 記録済み端点グラフ D の連結成分数 c、総 cycle rank b、記録端点に一度も現れない owner occurrences 数 Delta、D 外の物理分岐資源 R_off に対して

    Delta + R_off = -2 chi(P) + 2c - 2b.

ここで Delta は D 上の物理点ごとの不足数のみ。親の外周の精製頂点も数える。局所境界の実在回転が非恒等ならその D 成分は少なくとも一つの cycle を持つ。§3。

**ANNULAR-COLLAR-DEFICIT.** 外周回路の実在境界回転が非恒等で有限位数、かつその D 成分の cycle rank が1、P が annulus ではない場合、その D 成分は一つの外周回路を持つ annular collar であり、内側の未記録 germ の巡回に少なくとも1個の missing owner occurrence (Delta) を要する。有限位数の非恒等回転が一側 Jordan germ を保存できないことによる。§3.2。

**R2-MULTIBOUNDARY-POLY（任意ピース数）.** 正多角形間の任意の Jordan 証人について、chi=-1 の三穴球面および二穴射影平面の局所補曲面では実在残余が有限。したがって負Euler補曲面がこれらの型だけで、他が LOW-POLY 型なら同数・同運動多角形化できる。有限位数8を含む非結晶学的な境界回転や、局所の全平面稠密並進を排除仮定としない。§4。

特に (4,8) の R03 §8 の384件の残存二穴射影平面型は全て同数・同運動多角形化できる。既存の R03 有限検査の件数に依存せず、三穴球面も同じ一般定理で処理する。W=4,6 の一境界回路型についても、§6 の **R2-KLEIN-POLY**, **TWO-PORT-DIRECT**, **TORUS-DICHOTOMY** により Klein 型を完全処理し、残るトーラス型を二つの向き保存円弧交換と端点所属の二分岐に限定する。§7 **LOCAL-CONE** は複数局所中心を許す明示条件付き同数以下構成。無条件の (4,8) 閾値同値性は未完成。C12 の確定閾値同値性は7/12。

## 1. 固定入力と用語

- [本研究 R03](https://github.com/tara-sooo/math/blob/a9b69ea53f8df30fbd0506c7ae7b44f02c3bad12/research/regular-polygon-dissection-equivalence/ROUND-03.md)：PH56-POLY, DISK-WORD, O4-TWOFLAT-POLY, O4-SINGLE-CIRCUITS, O6-COMPACT-RED, O4-PANTS-POLY。特に §§7–8 の外周プロファイル。
- [本研究 R02](https://github.com/tara-sooo/math/blob/142df0dd300706ca492ffbad31cee9a1778f2ee6/research/regular-polygon-dissection-equivalence/ROUND-02.md) §§6–8：RANK2-HOL, TWO-FLAT-R2, STAB-CENTER-MODULE。
- [本研究 R01](https://github.com/tara-sooo/math/blob/b222708095de65dd7d7ba71ac3fa031bed6dc42b/research/regular-polygon-dissection-equivalence/ROUND-01.md)：REGULAR-NO-CENTER, J-ANGLE-STAB, PROPER-CLOSURE-POLY。
- [一般同値性 R11](https://github.com/tara-sooo/math/blob/3e10d2ab782b77a48ed9adf5b4e7529f766e08f8/research/curved-polygonal-dissection-equivalence/ROUND-11.md)：CONVEX-LOG, TENSOR-DEFECT。一般上界は同数上界ではない。
- [凸同値性 R05](https://github.com/tara-sooo/math/blob/88635807b4628351c6194bca8fe20cb9594346f9/research/convex-polygon-dissection-equivalence/ROUND-05.md)：RATIONAL-36, RATIONAL-STEP, RADIAL-ANGLE, FULL-CIRCLE-TWO-BLOCK。一般凸多角形における無制限の差を正多角形へ移植したわけではない。
- R03 の全固定入力を引き継ぐ。[独立研究 R01–02](https://github.com/tara-sooo/math/tree/76eeb30042e5350bd4fd1e60cf5b92a0e7fc2f1b/research/regular-polygon-dissection-independent)、[一般理論 R01–08](https://github.com/tara-sooo/math/tree/f38a5fa05cf49110997a1d8f084502750e80b929/research/regular-polygon-dissection-theory)、[一般下界 R01–09](https://github.com/tara-sooo/math/tree/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds)、[一般同値性 R01–08](https://github.com/tara-sooo/math/tree/1379a5e0b6c501a196ddf05297258a875862c086/research/curved-polygonal-dissection-equivalence)。
- 具体的な証明インターフェース：[B1 §§1.1–1.4](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-01.md) 有限物理グラフ、有限直線外周帰還、owner-cylinder X, N, P, EULER；[B9 §3.1](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-09.md) CIRANGLE；[一般理論 R05 §§1–3](https://github.com/tara-sooo/math/blob/f38a5fa05cf49110997a1d8f084502750e80b929/research/regular-polygon-dissection-theory/ROUND-05.md) 端点グラフ D、GAP、LOCAL-ORBIT、LOW-POLY；[一般同値性 R01 §2 Prop 2.1](https://github.com/tara-sooo/math/blob/1379a5e0b6c501a196ddf05297258a875862c086/research/curved-polygonal-dissection-equivalence/ROUND-01.md) 有限ギャップ、material ports；[有限同期定理 B](https://github.com/tara-sooo/math/blob/1379a5e0b6c501a196ddf05297258a875862c086/research/curved-polygonal-dissection-equivalence/FINITE-SYNCHRONIZATION-AND-TWO-PIECES.md)；[一般同値性 R02 §2](https://github.com/tara-sooo/math/blob/1379a5e0b6c501a196ddf05297258a875862c086/research/curved-polygonal-dissection-equivalence/ROUND-02.md) LINE-LHP, CIRCLE-LHP；[同 R04 §§3,5](https://github.com/tara-sooo/math/blob/1379a5e0b6c501a196ddf05297258a875862c086/research/curved-polygonal-dissection-equivalence/ROUND-04.md) proper-circle exchange と IET 負対照；[同 R05 §§2–3](https://github.com/tara-sooo/math/blob/1379a5e0b6c501a196ddf05297258a875862c086/research/curved-polygonal-dissection-equivalence/ROUND-05.md) CONE-REMOVE, RADIUS-BUDGET, MATERIAL-IET。

以下はこれらの紙上定理を固定前提として用いる。全 prior proof の独立再監査、Lean 形式化、第三者査読は未実施。外部文献の優先権主張をしない。

owner-cylinder X の exterior band neighborhood N の一補曲面を P とする。固有 owner circle の有限直線骨格 F は全ての外周記録を含む。実在 seed saturation R_P は F 外の P にある original marked occurrences から実際の接触だけで到達するもの。有限ギャップ定理より、その非孤立閉包 material L は各固有円上有限個の proper compact arcs または全円からなる。非退化 material subarc に局所直線開部分弧はない。P を局所化する切断は選択直線 band の内部にあるため、material を途中で切断する新しい二側 marked ports を生じない。material の閉包を P の各 slot で取ることは一般同値性 R02 §2.2 の局所化と同じ。

material port は、ある真の物理マークと owner occurrence と placement の組で、その owner boundary の両側 germ が L に支持されるもの。親外周の局所直線 germ は L に含まれない。有限個の isolated residual points は material から除く。以下の議論は一つの P の R_P に対して行い、他の P における material を混同しない。

## 2. TWO-PORT：非整長な二分岐交換の剛性

### 2.1 有限分岐グラフへの厳密還元

material を、その連結成分の端点と、内部の全 original marked occurrences で分け、有限個の非退化 proper closed arcs（以下 base intervals）にする。全円の場合も、各 owner boundary には少なくとも2 original marks があるので proper arcs に分けられる。端点は円弧の長さではなく固有 Jordan 円の順序によって定義する。

各 placement の ordinary matching は、material frontier を frontier へ、二側 material germ を二側 germ へ写す。一つの base interval の内部が、その color の ordinary matching で別 owner の二側 marked port に当たるときだけ追加 cut が必要になる。その追加 cut は、他方の color でマークされている端点の逆像に対応する。既存 R01 Prop 2.1(c)–(d) の計数を局所 material に適用する：
- 追加 cuts の総数 I は偶数。
- I は二側 marked ports 数 A 以下。
- I=0 なら whole-interval matching の有限系となり、各 arc の帰還 isometry は arc を全体として保存する。両端点を保つか交換するため有限位数（高々4）。非孤立 material は存在できない。

従って A<=2 で無限残余があれば I=A=2。各追加 cut は二つの端点 incidence を持つことを忘れない。

次の有限グラフを作る（実在の同期グラフの圧縮であり、群軌道の追加ではない）。
1. 各 base interval は二つの placement slots を結ぶ一辺を持つ。この辺は元の owner isometry によって全 interval を移す。
2. 各 color での普通接触 match は、対応する slots の間を結ぶ。split slot は一つの大 interval を2つ（または両 cut が同一 slot なら3つ）の小 intervals に分ける一頂点とし、各小 interval には相手の interval を結ぶ match edge を付ける。同一 pair の両側が別々に split された slot の部分区間でもよい。
3. split slot で合法な通常道は大 interval と対応する小 interval の間を通る。小同士の直接移動を許さない。有限個の端点・marked points の通過は別の例外状態とする。

degree-two path を縮約する。各縮約辺に付く interval はその道で全体が等長対応する proper Jordan arc であり、対応の合成は平面等長変換。degree-two closed components は whole-arc の有限同期系であり、非孤立 residual に寄与しない。実際、端点を避けた ordinary orbit は有限周期で、seed に到達できない。端点も有限。

残りは I=2 のため、2つの trivalent vertices または1つの 4-valent vertex を持つ。各 split node には一つの大 interval と、その内部を分ける小 intervals が接続する。

補助事実：非退化 compact Jordan arc J がその真部分弧に等長なら矛盾。等長変換 h で hJ⊊J とすると、J\hJ に非退化部分弧 K を取れ、h^n K は相対内部素で同じ正直径を持つ。円/区間パラメータの一様連続性による径 packing に反する。以下ではこの strict containment を用い、任意 Jordan 弧に有限の arclength があると仮定しない。

4-valent node なら一つの大 edge がいずれかの小 edge と同じ縮約辺に属する。大 interval とその真部分弧が合同となり不可能。

2 trivalent nodes は偶次数則から同一連結成分にあり、縮約グラフは theta（3本の平行辺）または dumbbell（各 node の loop と両者の連結辺）。dumbbell では大 edge が loop なら strict containment 矛盾。従って両方で連結辺が大 interval であり、同一の大 interval J 上に、それぞれ二つの合同な小弧への二分割がある。二つの cut が異なるなら、一方の左半分が他方の左半分の真部分弧、右半分は逆の真部分弧。各分割内で左右半分は合同だから、合成により真部分弧に合同となる。矛盾。従って cuts は同一位置。有限個の全体一致弧の系となる。

theta では、大 edge は両 nodes で同一でなければならない。異なるなら大 A は B の合同な真部分弧を含み、大 B も A の合同な真部分弧を含むので同じ strict containment 矛盾。従って共通の大 interval J に、二つの小 edge をなす二弧への分割が両側に存在する。

二つの分割で小弧の順序が同じなら cuts は一致（左の二弧が合同で真包含なら矛盾）。従ってここでも有限全弧同期。順序が逆なら、J の順序を P0--x--P1 と P0--y--P1 と書き、実在帰還 maps

    f: [P0,x]_J -> [y,P1]_J,
    g: [x,P1]_J -> [P0,y]_J

を得る。ここで interval は弧上の閉区間、両写像は平面等長変換であり、各 interval 上で increasing または decreasing。これが二分岐の実在帰還である。cut endpoints では一方の germ を指定し、未指定の合法移動は finite exceptional states に数える。

**det と弧順序の一致.** 各縮約ループは一方の split node で小 port から出て、他方で小 port から大 port へ移り、同じ base interval の同じ placement に戻る。実際の道は owner congruence（placement 変更）と ordinary seam switch（同じ placement）を交互に辿る。owner congruence の数は偶数（同じ placement に戻る）、ordinary switches の数も同じ偶数。各 physical Jordan disk の反時計回り向きで、congruence は det の符号を与え、ordinary switch は共有境界の反対の内部側により向きを反転する。従って閉帰還 f,g の弧順序の符号は det f, det g に等しい。途中に鏡映があってもこの積の議論は成立する。f,g は基準 slot での局所 H_P の実在語（適切な基点の共役）である。縮約だけで架空の isometry を追加しない。

### 2.2 二弧交換を与える実等長変換の分類

(a) f,g が弧順序 preserving. すると det f=det g=+1。端点対応は

    f(P0)=y, f(x)=P1,
    g(x)=P0, g(P1)=y.

従って fg(x)=gf(x)=y。二つの保存等長変換の交換子は線形部恒等、すなわち並進であり、上の等式より固定点を持つ。従って fg=gf。どちらかが非恒等回転なら両者はその中心を固定しコンパクト。それ以外なら高々二つの並進。独立なら格子、従属なら一方向群。いずれも全平面並進閉包を含まない。

(b) f が reversing、g が preserving（逆の場合は J の順序を逆にして交換する）。det f=-1,det g=+1。端点対応は

    f(P0)=P1, f(x)=y,
    g(x)=P0, g(P1)=y.

よって gfg(x)=g f(P0)=g(P1)=y=f(x)。f^{-1} g f g は x を固定し、その線形部は恒等（反転共役で回転角が逆になる）。従って

    f^{-1} g f = g^{-1}.

g が非恒等回転なら f はその一意中心を固定するのでコンパクト。g が非零並進なら f の線形鏡映はその並進ベクトルを反転する。f² は鏡映軸方向の並進であり、g の並進と直交する。<g,f²> は離散格子または低階数退化、<f,g> に指数高々2。g=id なら巡回群。全平面並進閉包はない。

(c) f,g が共に reversing. 逆順の二弧対応をつなぐと J 全体の decreasing homeomorphism T になる（両枝の cut 像は y）。T² は有限区分等長の increasing homeomorphism。これが恒等でなければ、ある点 z の連続反復間の非退化閉弧 [T^{2n}z,T^{2(n+1)}z] は相対内部素。有限個の区分切断点を内部に含むものを除いた十分先の全弧は次へ一つの isometry で写るので同じ正直径。径 packing に反する。従って T²=id、実在通常同期は有限。長さ測度による通常の IET の仮定を使わない。

### 2.3 非孤立残余への帰結

有限個の frontier endpoints、original marks、追加 cuts、isolated residual states を例外集合 E とする（owner・placement tags を保つ）。全 material R points は seed に到達可能なので、E を除いた通常道の連結成分のうち R に現れるものは、E の有限個の隣接状態から到達するものだけ。通常道は縮約グラフに沿って実在 branch restrictions を通る。theta の場合、全ての小 interval の状態を有限の道で大 interval J に運べる。従って J 上の R は有限個の <f,g> orbit と有限例外集合に含まれる。逆向きの道でも同じ群を使用する。

もし <f,g> が離散なら有界軌道有限。もし一方向連続並進閉包なら有界軌道は有限本の平行線に含まれる（一般同値性 R02 LINE-LHP）。有限 seed の閉包もそうなので、密な R を含む material J に局所直線開弧が生じる。矛盾。compact finite ならもちろん有限。従って真に無限なら <f,g> の閉包は compact infinite。CIRCLE-LHP と同じ carrier 論法により、非孤立 material は有限個の幾何円上にある。特に H_P の線形部が有限なら、この compact subgroup の線形部も有限（中心を固定する群は線形部に忠実）だから無限は不可能。

ここで全体 H_P が compact であるとは結論しない。実在二分岐帰還の小群だけが compact である。よって TWO-PORT は局所群が全平面に稠密な場合にも有限線形部の下で有効。これは R05 MATERIAL-IET の整長性を仮定した two-/three-interval の議論とは異なり、径 packing と実際の二等長変換の端点方程式だけを用いる。QED.

## 3. ENDPOINT-DEFICIT と annular collar

### 3.1 厳密な資源恒等式

一般理論 R05 §1 の D（actual physical endpoint graph）を P に制限する。D の頂点は実際の記録端点の物理座標（placement 別）、辺は distinct intrinsic recorded endpoint owner occurrences の vertical edge。各辺は境界回路によって一度または二度使われる。従って D の各連結成分は少なくとも一つの外周 refined-vertex circuit の像を含む（各辺が回路に使われ、全頂点が記録端点）。一つの外周回路の像は連結。D は有限埋込グラフであり、座標の集積を辺としない。

P に属する二 cap の refined exterior vertices の総数を V とする。全て D 上にある。D 上の物理点 z で、実在 real owner 数を d_R(z)、D degree を d_D(z) とし、

    Delta = sum_{z in D} (d_R(z)-d_D(z)) >= 0.

D degree はその物理点で記録端点となる owner occurrences の数だから、この差は整数。通常 internal degree2 の D site でも式は成立する。物理分岐資源 r_z は interior なら d_R-2、exterior なら d_R-1（exterior disk を加える）。従って D 上の資源和は

    R_D = V + sum_{z in D}(d_D(z)-2) + Delta
        = V + 2b - 2c + Delta.

c=#components(D), b=sum cycle ranks(D components)。D 外の資源 R_off>=0 は内点のみ。B1 EULER は R_D+R_off=V-2chi(P)。差を取って

    Delta+R_off=-2chi(P)+2c-2b.          (DEF)

特に chi=-1 で D の各成分が cycle を含めば Delta+R_off<=2。さらに b>c なら Delta=R_off=0（整数非負）。このとき全 original marked occurrences は F にある。実際全外周マークは D、内点の真の分岐が D 外に無く、D 上の各 owner は少なくとも一つの exterior record の端点を持つので F に属す。従って R_P は空。ここでは全未記録弧が直線と主張しない。

各外周境界回路の actual affine evaluation が非恒等なら、D のその回路は freely trivial でない：D は owner graph Gamma への immersion であり、自由消去は同一実在辺の消去になる。少なくとも cycle を含む。よって全境界回路が非恒等なら b>=c。

### 3.2 cycle rank 1 の D 成分の内側 germ

D の各成分の十分小さい regular neighborhood を、対応する P boundary collar を含めて取る。これを D-collar と呼ぶ。構成を明示する：一般理論 R05 §2.1 の K_P（全 record-end closed rectangles、endpoint vertical edges、cap-gap collars）を D の成分ごとに取り、その有限グラフ vertex neighborhoods を厚くする。K_P の record-end rectangles は長手方向に端点辺へ、cap gaps は端点サイトへ収縮する。頂点で record-end sectors が複数に分かれても、小さい円板 star を足して regular neighborhood にできる。こうして得た D-collar は D へ homotopy retract する。有限個の異なる D 成分の collars は互いに素に取れ、P の外周を全て含む。D-collar の内側境界は D の未使用側（once-used edges）と頂点の gap fan に沿う。ここで実在記録の端点が同じ位置になることと、単に語が同じことを区別する。

cycle rank 1 なら D-collar の chi=0 であり annulus または Mobius band。外周回路の affine evaluation が非恒等な場合 Mobius は不可：その core は D の closed walk で actual physical point を固定する reversing isometry、従って reflection。その平方である境界語は恒等評価となる。従って annulus。P 自体が annulus でない限り、この collar の二つの境界が両方 P の外周ということはない（その場合内部境界が無く、P の連結性から collar=P）。よって対応する外周回路が一つ、内側境界が一つ。内側境界の評価は外周境界の評価の共役逆、特に有限位数非恒等なら同じ。

**ANNULAR-COLLAR-DEFICIT.** 上記 annular D-collar の外周回路の affine evaluation が非恒等有限位数回転なら、その D 成分には少なくとも1個の missing owner occurrence がある。

証明。Delta_D=0 と仮定。各 D vertex で全 real owner occurrence が D にある、すなわち少なくとも一側が記録済み。未記録 physical seam germs を cyclic star（外周なら chain）で見る。二つの隣接未記録 germ の間に owner sector があればその owner は D に無い。従って各未記録 gap fan はただ一つの seam germ からなる。この事実は germs が直線か円かを仮定せず、有限物理グラフの局所 cyclic order による。

D-collar の内側境界を辿る。各 vertical 辺の未記録側はある owner の非退化一側未記録 germ に対応する。同じ owner の上下では元の isometry がその germ を正確に運ぶ。vertex gap fan を渡るときは上記ただ一つの physical seam germ を両 owner が共有するので、物理 germ は同一。内側境界の actual transport word はこうして始めの一点とその一側 germ を自分自身へ運ぶ（十分小さい germ として）。両側記録済みの辺の側は内側境界には現れない。内側境界は外周回路と collar 内で homotopic なので、対応する affine evaluation は有限位数非恒等回転である。

有限位数非恒等回転が一側 Jordan germ を保存することは不可能。有限個の反復全てで共通に保たれる短い初期弧を取ることができ、回転はこの弧の端点を固定する increasing homeomorphism になる。有限位数の increasing homeomorphism は恒等。非退化弧の全点を固定する非恒等平面回転は無い。矛盾。QED.

この論証で D-collar の内側境界は追加の親外周ではない。また、その回路で未記録 germ が有限長であることも使わない。missing occurrence を数えることが必要であり、単に実在境界語が点を固定することだけから円弧・非円弧残余を消したとは主張しない。

## 4. R2-MULTIBOUNDARY-POLY：二穴射影平面と三穴球面の一括処理

正多角形親の P が chi=-1, boundary count B>=2 とする。B=3 の orientable pants または B=2 の twice-punctured projective plane。境界 holonomy は CIRANGLE により有限位数の回転（恒等を含む）。

境界 holonomy の一つが恒等なら、R02 RANK2-HOL により局所群は有限：
- pants の二つの残り境界は逆回転、有限巡回。
- projective plane minus two disks では表示 a²bc=1 の b または c が恒等。a² は並進、残り境界は有限回転か恒等なので恒等、a は genuine reflection。
従って LHP で有限。

以下すべての境界が非恒等。§3.1 から D の各成分は cycle を持つ。b>c の場合 Delta=R_off=0 で有限（実際 R_P は空）。残る b=c の場合、各成分 cycle rank1。§3.2 により各 D-collar は annulus で、P の一つの外周と内側一境界を持つ。従って c=B。各成分が Delta>=1 を消費する。

DEF より Delta+R_off=2 なので B=3 は矛盾。この場合は不可能。よって pants の全場合は有限である。非結晶学的回転を持つ pants を有限検査で個別に処理する必要はない。

B=2 なら Delta=2, R_off=0。全 original marked occurrences のうち F 外のものは D 上の missing owner occurrences のみ（多重点が D 外に存在しない）。従って二側 material marked ports の総数は高々2（同じ物理 owner occurrence を二配置で区別することを Delta の定義が既に含む）。ここで D 上の owner に記録された一側 straight germ があれば F に属し、二側 material port ではない。一般 Jordan 境界の他の部分に角度を割り当ててはいない。

twice-punctured projective plane の局所 H_P の線形部は有限：生成元 a（orientation reversing）,b（有限位数回転）の線形部は dihedral group を生成。a の glide や b と a の中心ずれで並進加群が稠密になり得ても、線形部の有限性は変わらない。TWO-PORT により P の実在残余は有限。

以上任意ピース数、任意の正多角形対について、chi=-1 の全多境界補曲面は有限同期。これらと nonnegative-Euler components だけからなる証人は、各成分ごとの有限同期と既存有限同期定理 B により元の全運動・同数で多角形化できる。R2-MULTIBOUNDARY-POLY. QED.

(4,8) への適用：R02 OCTB は beta_tot<=2。R03 の W=4,b=2 の位数8の残存384件は全てこの定理の B=2 に入る。R03 §8 の数値件数や長さ検査結果に依存しない。同時に b=3 も一般定理で有限。従って前ラウンドの残存三型のうち二穴射影平面型を完全処理した。W=4 tip-bearing と W=6 tip-free の一境界 compact infinite cases はこの定理だけでは閉じない。

## 5. 第1保存点の状態

ブランチ開始点 a9b69ea53f8df30fbd0506c7ae7b44f02c3bad12 と一致確認済み。ROUND-04.md だけを追加する。§§2–4 の証明は前回の未保存の証明の復元ではなく新規の紙上証明。今回の二穴射影平面型処理は既存の有限検査再実行を必要としない（その検査自体の再実行はここでは未実施）。以下の追加研究はこの保存点を前提とする。C12 の確定同値数7/12、(4,8) の最小値同値性未決着。Context と他の研究ブランチは変更しない。


## 6. 二分岐無限円弧の向きと位相

**TWO-PORT-DIRECT.** TWO-PORT の非有限場合の theta 交換では、二つの実在帰還等長変換 f,g はいずれも直接回転でなければならない。大弧 J は一つの幾何円上の proper circular arc。二小弧の正角度長 x,L-x は比が無理数で、帰還は J の角度長 L を法とする通常の無理回転。

**R2-KLEIN-POLY.** 正多角形親、任意ピース数の Jordan 証人で、chi=-1 の一穴 Klein 瓶補曲面の実在残余は常に有限。R2-MULTIBOUNDARY-POLY と合わせ、chi=-1 の四位相型のうち一穴トーラス以外の三型を全て同運動多角形化できる。

**TORUS-DICHOTOMY.** chi=-1、一境界回路、コンパクト局所 H_P の無限残余は、向き保存二弧交換だけに限られる。その D は連結 cycle rank1、Delta+R_off=2。二つの二側 material ports は (i) 両方 D 上、Delta=2,R_off=0、または (ii) 両方 D 外、Delta=0,R_off=2（相異なる内部 trivalent sites）のいずれか。片方だけ D 上の型は不可能。前者では全未記録弧が material の円弧、後者では material は D に接しない。局所中心を全体共通中心と同一視しない。

### 6.1 反転付き二区間円弧交換は有限

§2.3 から真の無限残余では <f,g> の閉包が compact infinite。共通中心 c を取る。大弧 J の実在 R は有限 seed のこの群の軌道（と有限例外）に含まれる。J は連結非退化、R は稠密、軌道閉包は有限個の相異なる同心円および点に含まれる。従って J はただ一つの正半径円上の proper arc（J の二端点は相異なる）。その角度座標を [0,L]、0<L<2pi とする。f,g は等長で共通中心を固定し、角度長を保存する。

§2.2(c) の二反転は既に有限。片反転の場合は J の順序を選び f が第一部分を反転、g が第二部分を保存とする。第一部分の角度長を x (0<x<L) とすれば、f の範囲は [L-x,L]、g の範囲は [0,L-x]。f,g の J 上の制限は必ず

    T(theta)=L-theta   (0<theta<x),
    T(theta)=theta-x   (x<theta<L).

親円の全周ではなく proper J 上の枝に対する式である。順序・端点像から分枝のラジアン lift が一意に定まる。例外端点を避けた任意 theta は第二枝の有限反復で (0,x) に入る。その後 (0,x) への第一帰還は

    theta -> (L-theta) mod x.

これは mod x の involution。従って通常点の軌道は有限。途中で cut endpoints に達する点は、有限例外集合を削除した通常道として有限の区間交換反復で止まる。各例外状態の隣接数が有限であるので、有限例外を戻しても seed から到達する全通常成分は有限。矛盾。

従って無限時は f,g とも保存。角度交換は

    T(theta)=theta+L-x mod L.

x/L が有理なら有限なので無理である。これは既存 R04 SECTOR-EXCHANGE と同じ角度の二分割構造を、任意 Jordan の局所二分岐 material から導出したもの。大弧の中心が親頂点・親内部にあることや、owner が扇形を埋めることは結論しない。QED.

### 6.2 局所中心の配置と物理二側 port 数

H_P が compact なら P の基点で共通中心 c が存在。各水平 slot または残余 level graph の連結成分に c を運ぶには P 内の任意の basing path を取る。二つの basing の差は H_P の loop なので c を固定する。従って運んだ中心は well-defined（物理座標で同一点となる）。特に物理 site に接する全 P 内 owner germs は同じ物理中心を持つ：それらは P の同じ level graph の頂点で接続し、q のこの水平移動は恒等。

このことから一つの物理 site にある compact circular material germs は高々2本。各 germ の半径はその site と運搬中心の距離、正半径なら同じ一幾何円の左右二方向しかない。異なる seam germs が同じ方向の円弧を共有することは有限多重点・ordinary two-owner 性に反する。中心で非退化円弧 germ は無い。物理 site が真の多重点なら、二つの material germs が隣接して一つの owner の両側をなす場合に二側 port はちょうど1個、そうでなければ0個。三 real owners 以上の site で2個の owner が両円弧を共有することも不可能（両側の近傍を占め、第三 owner の interior approach が無くなる）。外周 site でも exterior germ は直線で非 material、同じ結論。

従って D 上では各二側 port が一つの missing owner occurrence を消費し、D 外では各 port が一つ以上の internal resource を消費する：

    A <= Delta + R_off.                         (CIRC-PORT)

一般の非コンパクト H_P にこの site ごとの1-port 評価を適用しない。

P が chi=-1,boundary count1、無限実在残余なら、外周回路の D-walk は owner graph で freely trivial でない（そうなら R05 GAP の自由消去で omega(P)=0）。D は連結（全 D edges は一つの boundary walk に使われる）、cycle rank b>=1。DEF より b>=2 なら Delta=R_off=0 で R_P 空。従って b=1、Delta+R_off=2。compact case の CIRC-PORT と既存 A>=2 から

    A=2, Delta+R_off=2.

全 missing D owner occurrences は material ports、D 外の各 resource unit も一つの port に対応。特に D 外には port 以外の内部多重点が無く、各 port は resource1 の trivalent site。二つの port は同一物理 site ではない（placement-tagged sites）。

### 6.3 material surface の埋込みと向き

二分岐の局所 material の theta graph component から compact subsurface S を作る。これは X の P に埋め込んだ surface であり、物理平面内の circle cluster そのものではない。

構成の詳細。各 base interval の owner cylinder 内の product rectangle を用い、両水平端では material seam interval の actual ordinary matches を貼り合わせる。split slot では大 interval を実際の cut で二分し、小 interval の水平側と貼る。frontier endpoint では縦辺を自由境界とする。真の物理 site で material seam germs が隣接し一つの owner が両側 material を持つ場合、その owner sector の両側に二つの相手側 sector portions が付く。この局所 union は cyclic link の連続した一区間で、topological half-disk（boundary point）。二つの material germs が隣接せず、その間に非material sectors が両側にある場合、局所 union は二つの sector blocks が同じ物理頂点を共有する。ここは頂点の十分小さい disk-star 内で二つの blocks の端を分離して丸める。これにより実在 material bands の連結性・interval matching は保たれ、別々の block の偶発的な点接触を surface の追加の handle として数えない。全円 owner の場合も original marks で proper base intervals に分割して同じ局所操作をする。有限物理グラフと有限 material arc endpoints による有限の操作であり、P boundary の middle strips は直線 F 内にあるから S を P の内側に取れる。親外周に接する material site も P 内部の cap-gap collars によって P の実境界から隔てられている。

この有限 band surface は §2.1 の split/match graph に regular thickening として対応する。各 owner rectangle を一本の interval-band として幅方向へ収縮し、whole-interval match を degree-two connection、split slot で隣接する二小 interval の貼り合わせを trivalent junction とする。頂点の rounded sector blocks はそれぞれ円板近傍、対応する band は長方形なので、この分解から graph への deformation retract が得られる。特に theta component の S は connected compact surface with boundary, chi(S)=-1。別の degree-two cycles は無限 material の component にはなれない（§2.1）。S の境界の q-word は実在 material interval endpoints と物理 site の遷移を辿る。丸めた小 disk-star 内の経路は q が level vertex に収縮する部分なので、実在端点による評価は変わらない。

X の orientation character は q-word の determinant と一致する（固定一般理論 R05 §1）。S の二つの自由ループは theta の二小 edge と共通大 edge を用いた f,g（§2.1）。TWO-PORT-DIRECT より双方 det=+1、従って S は orientable。chi=-1 から S は pants または once-holed torus。

pants は不可能。各 boundary word は material frontier の actual endpoint を固定する。theta component の全 material points は、各 slot で運搬された局所共通中心の同じ正半径円上にある（§6.1 の J と各 full-edge isometry）。従ってその boundary start は中心ではない。境界 word は向き保存で共通中心を固定し、同時に中心以外の実在 endpoint を固定するので identity。pants の群は境界語により生成されるから、H_S=<f,g> が恒等群となる。無理角度交換と矛盾。

よって S は orientable once-holed torus、ただ一つの boundary circuit。その boundary 上に二つの二側 marked ports が現れる：split node の大 owner は両側連続、二つの小側 endpoints の間には非material fan があるため、その vertex block の端が境界経路に当たる。

### 6.4 一穴 Klein 瓶を閉じる

chi(P)=-1,boundary count1 の Klein bottle minus a disk とする。RANK2-HOL により、局所群は離散、または compact。compact finite も有限なので残り compact infinite。もし無限実在残余があれば §§6.2–6.3 の S（orientable once-holed torus）が P 内部に埋め込まれる。

P minus int(S) は connected compact surface：S の境界は一つの円であり、その外側 collar は連結。各 complement component は P の連結性より S の境界に接続するから、その collar に属す一成分しかない。境界数2（P boundary と S boundary）、chi=chi(P)-chi(S)=0。従って annulus、orientable。S と annulus を一つの境界に沿って貼った P は orientable となる（annulus の向きを必要なら反転して貼る）。Klein 型に反する。

従って R2-KLEIN-POLY. QED.

R2-MULTIBOUNDARY-POLY と合わせ、正多角形の chi=-1 局所補曲面は、唯一の未処理位相である once-holed torus を除いて有限同期する。これは任意 k に成立する。局所 H_P が compact な場合についても、非向き保存の二弧交換を単に排除仮定にしていない。

### 6.5 TORUS-DICHOTOMY の端点所属

残る once-holed torus, compact infinite, actual infinite R の場合。§6.2 で D は連結 cycle rank1、Delta+R_off=2。D-collar は annulus（P が orientable）、一つの P boundary と一つの inner boundary。outer holonomy は identity、inner も identity。この collar に入る record-end sectors は全記録済み弧を含む K_P のもの。境界の各未使用側は一つの owner の unrecorded gap germ に対応する。

Delta+R_off=2 の飽和条件から、D vertex の gap fans は次の二種しかない。
- 1 unrecorded seam germ: 二つの端の D owner occurrences が同じ germ を共有。
- 2 consecutive unrecorded seam germs: 中間の owner がただ一つの missing occurrence であり、必ず二側 material port。従って二 germs は共に material。長い fan や material でない missing owner は飽和に反する。

別の gap fan が同じ物理 site に存在しても、境界追跡では fan を区別する。

もし D の任意の unused side に非退化 material germ が隣接すれば、D-collar の inner boundary を一周する間、上の二種の fan それぞれで material germ が次へ保存される。owner vertical edges でも actual isometry が material を運ぶ。D owner の反対側は記録済み straight germ であり、従ってその material germ は owner の material frontier。こうして inner boundary の point-and-side walk が material surface S の boundary walk に一致する。二つの round-off を物理頂点で同一視するのではなく、同じ endpoint-side と gap-fan に沿って追跡する。S の境界も一回路だから、この一致はその全境界を尽くす。実際 S の boundary walk の各次の step は当該 fan/owner-side により一意、inner walk を一周して初めの同じ側に戻るので、他の未訪問 S boundary sides は別回路を作るしかない。特に二つの ports は双方 D にある。

逆に一つでも二側 port が D 上なら、その2-germ fan の両端は記録済み owner sides に隣接するため、上の追跡が開始できる。従って D 上の ports が1個だけの型は不可能。

両方 D 上なら Delta=2,R_off=0。S boundary が D-collar inner boundary を尽くすので、K_P と material-band set の union は P 全体を覆う。局所確認：全 once-used D edge の欠けた側は material、twice-used edge は既に両 sides 記録。D vertices では全 gap fans がこの material により埋まる。D 外の material vertices で非material に面する frontier sides は S boundary に属し、既に D にあるため存在しない。普通の band interior は開近傍を持つ。従って union は P で relatively open かつ closed（有限 compact records と finite compact material arcs）、非空かつ P 連結より P。これにより全 unrecorded owner arcs が円 material となる。直線記録を全方向同時同期できるとは主張しない。

両方 D 外なら Delta=0,R_off=2。D に material が接すれば、その unused side に非退化 germ が存在（record interior は直線で material でない。D owner の片側は記録済み、D 上の material frontier は一側 germ）。上の追跡は両 ports が D 上という矛盾を生む。従って material は D から離れている。D 外の2 multi-sites は互いに異なる resource1 trivalent ports に限られる。非material gaps の一般形状は残る。

TORUS-DICHOTOMY. QED.

### 6.6 二つの港の物理円弧側符号

各 material carrier に interior が disk 側なら +1、外側なら -1 を付ける。owner congruence で符号保存、ordinary seam switch で反転。theta の共通大 edge の二端における large-owner sign を比較する。大 edge path は両端で owner congruence に接続するため、owner transitions の数を l とすると ordinary switches は l-1。両端の port が同じ placement なら l 偶数、従って signs は反対。異なる placement なら l 奇数、signs は一致。

凸親の外周 site に二側 circular material port があるとする。真の polygon tip では内角<pi だから、同一円の相反 tangent directions の両 germ を含めず不可能。open-side flat では円は supporting line に接し、その中心は内側法線上（外側なら円弧が親外）。両円弧 germs を持つ large owner は disk-side：両 germ 間の sector のうち exterior を含まないものが円板内側であり、外側の二つの狭い sector は外周に接する別 owner に属す。従って外周二側 ports の符号は共に +1。

ゆえに **EXTERIOR-PORT-PAIR:** compact two-port infinite residual の二側 ports がともに親外周にあるなら、両者は open-side flats で別々の placement にある。同じ cap の二外周 ports は不可能。これは局所 transport の符号のみから従い、中心の全体一致を仮定しない。

W=6 tip-free rank-two では p=q=2, refined flats は2個なので、同一capの二 flats が両 ports となる型を排除する。ただし port が内部にある型は残り、この結果で W=6 全体の円弧型が閉じたとはしない。

## 7. LOCAL-CONE：複数の局所中心での同数以下手術

固定全体中心を要求した一般同値性 R05 CONE-REMOVE を、次の明示的条件付きで拡張する。円弧 material があるだけで条件成立とは推論しない。

### 7.1 条件

二配置 X=S,T のそれぞれに有限個の正半径閉円板 D_(X,j) を選ぶ。各配置内でこれらの閉円板は対ごとに素（正距離）。二配置間で個数・中心・半径が同じ必要はない。各円板内の親との共通部分は、その円周上の親断面の閉 radial cone（必要なら全円板、または頂点・辺の sector）とする。円板が親と空である場合は捨てる。

各 owner と各円板の関係は次のいずれか。
- owner は円板と disjoint。
- owner はその円板の int に wholly contained。
- crossing: owner boundary と円周の交点はちょうど2相異なる点、その間の片方の境界弧は円板内部（端点除く）、他方は円板外部（端点除く）。owner と円周の交わりは非退化 proper closed circular arc J で、その内点は owner interior。

一つの owner が複数の円板を crossing してよい（inside arcs は互いに素）。全ての surviving owner の元の f_i は、その owner が crossing する source 円板を target の対応する crossing 円板へ集合として写し、その対応は当該 owner の crossing 円板集合間で全単射。wholly contained owner はその像も target のいずれかの円板 int に wholly contained であり、逆も成り立つ。従って削除される owner labels は両配置で同じ。円板の対応は owner ごとでよく、単一の global center や全体に作用する円板集合の permutation は要求しない。

各親が円板内で非退化断面を持つとき、その円周上に crossing owners の arcs が全体を被覆する（上の条件と exact cover から自動的：wholly inside owners は円周に触れず、disjoint owners も同様）。外側で残す部分は非空。元の実在 R のうち、source/target の対応円板の閉和集合の外にあるものは有限とする。例えば全ての無限非孤立 material が適切な円板内にあり、外側の R が有限であると既に確認されている場合。

### 7.2 構成と厳密性

各 wholly contained owner を削除。surviving owner では各 crossing disk の内部を削除し、外側境界弧に接続する円周断面 J の radial sector（J の各点への中心からの閉線分の和）に置き換える。複数円板があっても各内部境界弧は intrinsic circle 上互いに素であり、端点も異なる。各旧 inside arc を、その円板の中心を経由する二本の radial segments で置換する。円板は配置内で正距離、旧外側 arc は該当円板に端点以外接しないから、各新円は simple Jordan curve。円周 arc J が proper なので二 radial rays は同一 ray にならない。反時計回り winding orientation を保つことは、外側に残した interior witness と、円板内の置換に対する相対 homotopy から従う。等価に、円板外の owner を元の境界弧で切った外側 Jordan region へ radial sector を各 J に沿って貼る。この説明で owner が複数円板を横切る場合も、各切断で一つの boundary arc を別 arc に置き換えるだけであり、disconnect/pinch を生じない。

各親円板内は conical hypothesis と crossing arcs の正確な円周被覆から sectors により厳密に覆われる。arcs の angular interiors は pairwise disjoint（各 J 内点は owner interior）。外側は旧被覆と同じ。円周上でも閉被覆が一致し、内部の overlap はない。各 crossing owner の f_i は対応する円板と J を写すため radial sectors を写す（鏡映可）。wholly inside の labels は同じ集合を削除した。よって新しい厳密 Jordan witness は surviving owners と元の motions を用い、数は k 以下。

新 witness の F,R を再計算する。円板内の新 physical branches は radial network の頂点や円周 endpoints、元の親 tips であり、各 incident real owner に非零 straight germ が存在する。親の conical part でも同様。円周の crossing endpoints は radial germs を持つ。したがって円板内・円周上の新 residual seeds は無い。

surviving owner の actual isometry は、その crossing circle/disk membership を保存する。円板外の owner 点が相手配置で選択円板の内側へ写ることは無い：該当 owner がその target 円板を crossing するなら逆対応 source 円板があり、disjoint なら入らず、wholly contained label は既に削除。ordinary seam switches は同一物理座標なので配置内円板 membership を保存する。従って外側の新 legal residual paths が円板内へ入ることも、円板内 seed が外側へ運ばれることも無い。円板外の境界 germs・原物理 multi-sites・親 vertices は旧 witness と一致し、新しい R paths は旧 F を通らない（新選択骨格外の通常残余道は straight one-sided germ を持つことがない、固定有限同期補題）。よって外側 R は元の有限外側 R の部分集合。有限同期定理 B により厳密な同数以下多角形 witness へ置換できる。QED.

### 7.3 射程

LOCAL-CONE は複数の transported local centers を同時処理できる。ある owner が円板を複数回横切り、一円板上に二つ以上の disjoint crossing arcs を持つ場合は、この証明を適用しない（中心で pinched boundary を作り得る）。円板が親からはみ出し conical でない場合や、異なる局所円板の重なり、actual owner transport の円板対応が成立しない場合も未処理。特に正八角形の once-holed torus material について、二弧交換の存在だけでこの cutoff 条件を得たわけではない。

既存一般・凸の無制限反例と矛盾しない：共通中心を持つ既存反例の円弧領域は親・owner crossing 条件を全て満たすとは限らない。条件付き構成は非整長な全体境界にも有効だが、無条件の円弧消去定理ではない。

## 8. 正方形―正八角形への帰結と残余

R02 OCTB で beta_tot<=2、負成分はあっても唯一の rank-two (chi=-1)、他は disks。R03 の W=0,2,8、W=4 tip-free の処理を使用する。今回の R2-MULTIBOUNDARY-POLY は R03 §8 の有限検査を使わず、多境界の rank-two 全型を処理。R2-KLEIN-POLY により一境界の非向き保存位相型も全て閉じる。

| W / profile | Round 04 の結果 |
|---|---|
| 0,2,8 | 既存で全て多角形化 |
| 4 tip-free | R03 で全て多角形化 |
| 4 tip-bearing, b=3 | 今回一般定理で全て多角形化（R03 の再証明を含む） |
| 4 tip-bearing, b=2（位数8） | **今回全て同数・同運動多角形化** |
| 4 tip-bearing, b=1 Klein | **今回全て多角形化** |
| 4 tip-bearing, b=1 torus | 離散・一方向・compact finite は既存で可。compact infinite actual residual は TWO-PORT-DIRECT/TORUS-DICHOTOMY に限定 |
| 6 tip-free, b=2 | R02 および今回一般定理で可 |
| 6 tip-free, b=1 Klein | **今回全て多角形化** |
| 6 tip-free, b=1 torus | compact infinite actual residual のみ、同じ新二分岐構造に限定 |

残る二型について、R03 O4-SINGLE-CIRCUITS と O6-COMPACT-RED の fixed exterior data は維持する。圧縮外周を実在一運動語にする仮定は置かない。新しい残余は両方とも **orientable once-holed torus, two-interval irrational direct circular exchange**。各型で D は連結 cycle rank1、二側 port は両方 D または両方 D 外（後者は2個の resource1 internal sites）。前者は全未記録弧が円弧、後者は非material gaps を残し material は D に接しない。外周二側 ports が両方同じ cap の場合は EXTERIOR-PORT-PAIR で不可。LOCAL-CONE の実在条件が成立する場合は同数以下置換できる。

しかし固定 outer profile が必ず LOCAL-CONE 条件を満たす証明、および残るトーラスの全型についての不存在・同数多角形化は得ていない。従って (4,8) の無条件の d_J=d_poly は未完成。既存5ピース上界と4下界による [4,5] を維持する。C12 の閾値同値性7/12。五角形二組、三角形―六角形、正方形―六角形の無条件閾値に今回新しい決着はない。

## 9. 検証

新規結果は厳密な有限物理グラフと局所群、径 packing、二弧等長変換の端点等式、コンパクト曲面の分類からなる紙上証明。数値計算・整長性・有限全方向同期を仮定しない。R03 §8 の既存C++検査は今回再実行していない：新しい R2-MULTIBOUNDARY-POLY はその有限列挙結果や件数を必要としない。外部の第三者査読、Lean 形式化、過去全定理の全面監査は未実施。

本稿の第1保存点（§§1–4）をコミット 63c1319f5b2d8ebf66d2cd7c1aa97fe0832b651b に保存、リモート全文一致を確認した。その後本追補を同じ ROUND-04.md に保存する。他研究ブランチ・Context・過去 Round ファイルは変更しない。
