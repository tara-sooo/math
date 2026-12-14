# 正多角形の独立直接証明・証明経路短縮 — Round 02

2026-12-14 JST。Round 01 の問題設定を維持する。等面積正多角形、非退化閉 Jordan 円板、厳密閉被覆、内部の対ごとの素性、個別平面等長変換（鏡映可）。整長性、境界面積零、接線、有限回転角、全内部同期は仮定しない。

## 0. 成果と限界

本ラウンドはトーラスの中を解析する代わりに、その周囲の円板端点木における角度の一意性と、複数の実在直線継ぎ目の横断障害を用いる。

新規の完成結果（対象となる部分クラスを明記）：

1. **TREE-ANGLE-LATTICE**：任意の円板補曲面の全実在 owner sector 角は、端点木の辺を切った片側の交代和で決まる。純三角形 tip 円板、純正方形 tip 円板の各 tip は unsplit。元の任意 Jordan モデルに適用する。
2. **FLAT-ROOT-RAY / THREE-COLOR**：余剰2の (g,2g) primitive disk において長辺側の base flat が真の根なら、短辺側の flat-partner tip の角がそこに到着し、内向き直線継ぎ目を保証する。長辺親の内向き角は π/g、実在長は短辺 same-cap 区間長。正方形では円板の長辺側内部に分岐が無いことを使い、通常端点での三種類の長さ・曲がり角の対応を確定する。
3. **O-SQUARE-CROSS**：正方形側の隣接 base roots からの二本の直線を二段階追うことで、強制された residual 継ぎ目同士が横断する。この障害から W=6 tip-free torus、四つの base flats がすべて真の根、(a) split pair が square residual であり対をなす二辺が隣接、(b) split pair が cross であり端点円板ラベルが同一又は隣接、又は長辺 tip 側の短辺 partner が真の根、を完全排除。W=4 にも一部分適用。
4. **O-CHAIN**：W=6 四つの base flats がすべて真の根で、residual pair が分割され、短辺 noncross pair と長辺 residual pair の円板ラベル上の完全マッチングが同じ場合を完全排除。反復同期を仮定せず、五本の強制直線と最後の一歩の矛盾だけを用いる。
5. **TP-PURE-4**： (3,5) の4ピースで唯一の一穴トーラスがあり他は非負 Euler、両親 tips が異なる補曲面に属する型では W=4 は全て不存在。cross と no-cross、鏡映の混在をともに許す。
6. **PENT-FOUR / TP-PURE-6**：単位辺正五角形の連続4頂点は等面積正三角形に収まらない。pure-tip torus の W=6 では追加の annulus/Möbius は存在せず、二 pure-tip disks と tip-free torus のみ。torus が2 flats の場合、圧縮後の三角形は二本の full sides と一本の3-flat side、五角形は一本の1-flat side に限られる。唯一の五角形 flat は真の根で、少なくとも一つの五角形 tip は split。その他の長さ・端点対応を明記する。

新しい対単位の最小値・閾値同値性の決着は得ていない。(4,8) の残存 W=4,6 を全て処理したとは主張しない。4-piece polygonal witness も未構成。C12 の既存7/12、(4,8),(3,6),(4,6) の範囲 [4,5] を維持する。以下は完成した部分定理と残余命題を分離した原稿である。

## 1. 固定入力

- R1: [本研究 Round 01](https://github.com/tara-sooo/math/blob/d49fe61b34cfb46b974032cde0c154b66a22e9d5/research/regular-polygon-dissection-direct-shortening/ROUND-01.md) (blob 5ec96c24b8a531a45680c6fbf5a25b4f8b3c3c38)。§2 DISK-TREE / PATH-ANGLE、§3 PRIMITIVE-DISK-ANGLE / ADJACENT-SHORT-RAY、§4 O6-BASE-ROOT、§5 TP-MIXED-RED。
- I1/I2: [統合 R01](https://github.com/tara-sooo/math/blob/464c4b7c51f8331cefb03d6ff60ead976fb212fe/research/regular-polygon-dissection-method-integration/ROUND-01.md)、[統合 R02](https://github.com/tara-sooo/math/blob/40b63e60e783561baaaf989e479ccf9580f3d761/research/regular-polygon-dissection-method-integration/ROUND-02.md) §2 DEF+, §3 LOW2-TORUS, §7 LOW2-GCD-PROFILE, §12.1 ODD-STRICT-LOW4。
- Q3/Q4: [同値性 R03](https://github.com/tara-sooo/math/blob/5ac498213e53b94b27ab53289c4eb70764532325/research/regular-polygon-dissection-equivalence/ROUND-03.md) §7.2,7.4 TWO-FLAT-COMPRESS, O4-SINGLE-CIRCUITS, O6-COMPACT-RED、[同値性 R04](https://github.com/tara-sooo/math/blob/5ac498213e53b94b27ab53289c4eb70764532325/research/regular-polygon-dissection-equivalence/ROUND-04.md) §3.1 ENDPOINT-DEFICIT。
- B: [一般下界 R01–09 固定点](https://github.com/tara-sooo/math/tree/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds)、B1 §§1.1–1.4 finite physical graph / ANGLE / EULER / finite exterior return、B2 SQARC、B6 §1 UP8、§5 OCTARC。
- その他の固定入力・負対照は R1 §1 を引き継ぐ。既存定理は固定された紙上証明として用いる。今回の新規幾何排除に Q4 TORUS-DICHOTOMY、LOCAL-CONE、全運動語の長さ上界を用いない。

記号：g=gcd(m,n), H=max(g,gcd(m−2,4)+gcd(n−2,4)), B=m+n+6−H, s=4k−B。p,q は両配置の物理資源（外周 root では real owner 数−1、内部では real owner 数−2）。W は refined flats の総数。tip、flat、真の root と追加分点を R1 と同じ意味で区別する。D は補曲面の実在 endpoint graph。N は二 cap と有限外周帰還帯の近傍。補曲面の topology と D の graph topology を混同しない。

## 2. 円板端点木の一意角度公式

### 2.1 TREE-ANGLE-LATTICE

定理：円板補曲面 P の実在 endpoint graph D に対し、各 vertical owner edge e の sector angle θ_e は D の組合せ構造と各外周頂点の親角から一意に決まる。

証明。R1 DISK-TREE により D は木、Δ=R_off=0、全 real owner occurrences は記録され、各 occurrence の両側境界 germ は実在直線である。従って各 sector angle は (0,2π) の値を持つ。同じ owner edge の両配置で角は等しい（鏡映も大きさを保つ）。各頂点 z では

    Σ_(e incident z) θ_e = A_z,

A_z は内部点なら2π、外周 flat ならπ、外周 tip ならその親の内角。二 placement に符号 ε_z=±1 を割り当てると各 D edge の両端符号は逆。e を切って得る一方の木 C_e の上で交代和を取れば内部 edges は全て相殺され、

    θ_e = ε_(e の C_e 側の端点) Σ_(z∈C_e) ε_z A_z.

これが必要な唯一の解。degree-two chains を縮めなくても成立する。正の角しか許さないので、公式により角0、2π、又は親角以上の分割 sector が強制されれば実在配置は不可能。□

特に角は親の該当 tips の内角と π の Z 加群に属する。補曲面に一方の親の tips しかない場合には反対側親の tip 角は加群に入らない。

- 純正三角形 tip disk：角は π/3 の正整数倍。三角形 tip 角 π/3 に複数 sector は入らない。
- 純正方形 tip disk：角は π/2 の正整数倍。正方形 tip は unsplit。
- 純正五角形 tip disk：角は π/5 の正整数倍。tip が2-owner root なら角は π/5 と2π/5。3-owner root なら三つともπ/5。

これらは円板外の任意 Jordan seam に直線性を課さない。例えば (4,5) の純正方形 disk が2 tips を持つとき、ANGLE/EULER より square resource は (w−1)/2（w odd）。w=1 なら square root は存在せず、w=3 でも高々一つの open root。4 tips を持つ pure disk なら square resource=w/2（w even）。全 square tips が純 tip disks に属する型では全て unsplit となり、等面積五角形への対角距離障害から少なくとも二つの square open roots が必要になる。これは (4,5) の全ケースを排除する命題ではない。

### 2.2 FLAT-ROOT-RAY

g even ≥4, (g,2g) の s=2,H=g の未処理 primitive profile を考える。短辺親の辺長1、長辺親の辺長 L、r=L−1, α=π/g。L²=2(1+sec α)>4。長辺 tip 角 A=π−2α、短辺 tip 角 C=π−α。

一 primitive disk の外周頂点を A_0（長辺 tip）、F（長辺 base flat）、B_0（A_0 の cross partner である短辺 tip）、C_0（F の cross partner である短辺 tip）と記す。境界 circuit の順序は

    A_0 — B_0 — C_0 — F — A_0.

四つの endpoint links の色を順に X_A, O, X_F, R とする。X_A,X_F は cross、O は short same-cap、R は long residual same-cap。圧縮 profile の長さは 1,1,1,r。W=g+2 で対応分割があるとき、実在長は各 original endpoint に隣接する subinterval の長さを使う。四つの base vertices の circuit は圧縮前にも保存される。

各 disk の物理資源は p=q=1。R1 PRIMITIVE-DISK-ANGLE から A_0 は unsplit。短辺 tip が root なら B_0 のみである。

**定理.** F が真の根なら、C_0 からの通常端点輸送は他の真の分岐を通らず F に最初に到達し、到着 sector は C。F の cross 側にこの sector が接し、残余 sector は α。従って F から long residual 区間の向きに対して内向き角 α の直線継ぎ目が発生し、その実在長は F に対応する O 区間の長さである。

証明。F が長辺側の資源1を全て消費するので、D の長辺側には内部三叉が無い。短辺側について二場合。

(i) B_0 が root。D は道で、葉は A_0,C_0。R1 の輸送から A_0 は B_0 に先に到着。F と B_0 の二根を通る順序は A_0−B_0−F−C_0。C_0 から F への通常道により到着角 C。

(ii) 短辺側に内部三叉 K が一つ。葉は A_0,B_0,C_0、F は degree2 の外周 root、K は degree3。F が A_0 の枝上なら B_0,C_0 の二葉の K への到着角は同一 placement による 2π−C,2π−C で和が2πより大、矛盾。F が B_0 の枝上なら、B_0 の二つの記録 germ を同時輸送して F に最初に着く。二 owner の真の外周根では到着 sector が必ずどちらかの外周 ray に接するため、一方の外周帰還が F で終わらねばならない。しかし B_0 の二 endpoint links の相手は A_0,C_0 であり F ではない。矛盾。従って F は C_0 の枝上。

両場合、C_0 の cross germ は F の外周に着き、O germ は内部へ残る。PATH-ANGLE と有限外周帰還の長さ保存により C sector、π−C=α sector、実在 O 長が同時に保証される。□

この証明は g 任意の上記 primitive profile に適用する。短辺側の全 root 配置を R1 の B_0 型に制約するだけでなく、長辺 base root の内向き ray まで決定した。

## 3. 正方形内の三色直線と隣接根横断

以下 g=4, a=L=sqrt(2+2sqrt2), c=1/sqrt2, r=a−1。正方形を [0,a]² に置く。反転・巡回ラベル変更により、全 base cross 区間を各辺の正巡回順の最初（長さ1）に置ける。底辺の base flat は F_0=(1,0)。Q3/I2 の外周 profile を使うが、圧縮後の架空分割を使わない。

### 3.1 THREE-COLOR：通常端点での選択肢

F が真の根である primitive disk において、長辺 placement の任意の内部 recorded endpoint は degree2 である（p=1 は F に尽きる、DISK-TREE）。そこで継ぎ目に沿って入る記録直線と出る記録直線の色・方向の関係は次の表に限られる。X は X_A 又は X_F をまとめた記号。

| 二色 | 到着・出発 ray の小角 | 進行方向の曲がり角の絶対値 |
|---|---|---|
| O,X | C=135° | 45° |
| O,R | π−C=45° | 135° |
| R,X | A=90° | 90° |

証明。§2.2 の二つの木の形を使う。D 上の各 endpoint link は有限外周帰還による実在歩道であり、通常切替で別 owner edge に移るので即時の逆辺消去を持たない。木では相手外周端点への一意の道である。従って普通の degree2 点では、その二側の flag に対応する二本の直線は次の枝の二色になる。

- B_0 root の場合：A_0−B_0 は X_A,R（angle A 又は補角）、B_0−F は O,R（angle α 又は補角）、F−C_0 は X_F,O（angle C 又は補角）。
- 短辺三叉 K の場合：A_0−K は X_A,R、B_0−K は X_A,O、F−K は O,R、C_0−F は X_F,O。F の K 側 sector は α、葉 sector は A,C,C。PATH-ANGLE により各枝で補角以外の変化なし。

両側 germ が記録済みであるため、通常の seam vertex で二本の recorded rays 以外に枝が生じない。角は θ 又は 2π−θ、進行方向の曲がりは π−min(θ,2π−θ) の符号付き値。表が従う。□

**重要な長さ例外。** O→X の X は、B_0 が root なら必ず X_F。B_0 が非根で短辺側に三叉 K がある場合には X_A も可能。したがって split cross pair の A_0 側を無条件に無視しない。

### 3.2 隣接する二本の根 ray の強制直線

F_0 の O ray の実在長が1なら、FLAT-ROOT-RAY によりその内端は

    P_1=(1+c,c).

この O 区間のもう一方の endpoint link が属する disk の square flat が真の根であれば、P_1 は正方形内の degree2 点。O 区間が分割されていないことにより、端点が別の torus に移らない。P_1 からの次の ray は THREE-COLOR により X（東又は北）か R（西又は南）。

次の辺の base flat F_1=(a,1) も真の根で、その O ray が長さ1であるとする。その ray は (a,1) から (a−c,1+c) へ向かう。

- X が全長1なら東は正方形を出る (a−1−c<1)。北は F_1 の O ray の開部分を横断する。横断点 (1+c,a−c) までの距離 a−2c は (0,1)。F_1 からの横断点までの距離は sqrt2(a−1−c)∈(0,1)。
- R が全長 r なら南は正方形を出る (c<r)。

従って双方が全長の候補しか無いとき、次の継ぎ目は必ず西向きの R segment

    H_0=[(1+c,c),(1+c−r,c)].

これは「R を選んだら」という仮定ではなく、通常点での全選択肢を消去した結果である。次の根の O ray が短縮されている場合、北向き X を排除するには、その実在長が sqrt2(a−1−c) を超えることを別に要求する。

### 3.3 O-SQUARE-CROSS

F_0,F_1 の両方について上の強制直線が成立すれば、H_1 は H_0 の90°回転（正方形中心の周り）。その x 座標は a−c、y 範囲は (1+c−r,1+c)。H_0 と H_1 の横断点は (a−c,c)。

    1+c−r < a−c < 1+c,
    1+c−r < c < 1+c.

第一の下側不等式は a>1+c、上側は a<1+2c、第二の下側は r>1 から従う。よって両 recorded intervals の相対内部での直角横断。有限外周帰還の開区間に物理分岐がないことに反する。□

以下、円板 label i をその square base flat F_i の辺番号で表す（i mod4）。R matching は square residual pairs が定める四 labels 上の完全マッチングである。各 residual pair の二 endpoint links は異なる二円板 label に属する（同じ label の一つの R link を二度使わない）。O matching も short noncross pairs の二 endpoint links が定める完全マッチング。W=4 tip-bearing torus では torus の一 tip group もこの label 集合に含め、W=6 では四 labels は全て disks。

四頂点上の任意完全マッチングは三つの fixed-point-free involutions の一つ。いずれも cyclic square の隣接/対向関係を保存する。次の適用では「O の相手 label」を経て直線の内端をどの disk が担うかを特定する。

**適用 W=6, cross split.** 四つの base F が全て真の根、追加分点が一つの cross pair の対応分割にあるとする。全 O rays は長さ1、R intervals は全長 r。split cross の square side i の二 endpoint disk labels を j_A,j_F (j_F=i) とする。短縮 X が P_1 型内端で選択可能なのは j_F 又は j_A の disk のみ。j_A の B_0 が真の根なら §3.1 より j_A の X_A 側は O→X 候補に現れない（j_A=j_F のときも例外 label は一個）。

従って少なくとも次のいずれかなら、四つの base roots のうち二つの隣接根に H が強制され矛盾：

- j_A=j_F（例外 label は一個）。
- j_A,j_F が隣接（例外 roots は O^-1(j_A),O^-1(j_F)、その補集合の二根も隣接）。
- j_A の B_0 が真の根（例外 roots は高々一つ）。

特に四つの短辺 B_0 が全て真の根である W=6 cross split は、短い subinterval の比を問わず不存在。残る all-four-base-root cross split は j_A,j_F が対向し、j_A の B_0 が非根でなければならない。OCTARC で八角形 open roots がない場合はこの非根以外の三つの B_0 が全て真の根となる。後者は構造縮約であって不存在証明ではない。

**適用 W=6, residual split.** 四 base F が真の根、追加分点が square residual pair にある。全 O rays は長さ1、X は全長1。短縮 R に触れ得る内端 disk labels は分割 residual pair の二 labels のみ。したがって影響外の二 roots は H が強制される。分割 residual pair が隣接二辺なら O matching は隣接関係を保存するので影響外二 roots も隣接、矛盾。よって all-four-base-root residual split は対辺 residual pair だけが残る。

**適用 W=4.** tip-bearing torus label を t とする。三つの disk base flats が全て真の根で、正巡回順で三つの disk labels を i,i+1,i+2 とする（t=i+3）。O(t)=i+2 なら、F_i,F_(i+1) の O 内端はともに disk 内部普通点、次の根の O rays も実在全長1。X,R は全長なので両 H が強制され矛盾。torus label の base root が真か否かには依存しない。この一部分以外の W=4 は未処理。

**split O の注意.** O pair 自体の分割では二 root rays の長さが変わる。影響外の二根が隣接であっても、その次の根の短い O ray が北向き X を塞がない場合がある。そのため無条件に上の residual-split 論証を流用しない。影響外二根が隣接し、両者の次の O rays が sqrt2(a−1−c) より長ければ同じ横断矛盾。この条件は分割位置を含めて検査すべきものである。

## 4. O-CHAIN：一つの根から五本の有限直線

### 4.1 定理

W=6 tip-free torus 型、四 base F が全て真の根、split pair が square residual、円板 label 上 O matching と R matching が一致するとする。この型は全て不存在。

証明。R pair の分割を受けない二円板 labels は O と R の共通 pair をなす。そこに属する一方の根を F_0 に選ぶ。全 base roots の O rays は全長1（split は R に限られる）。全 X は1。出発から O,R を交互に追う限り、その二円板 label の間を往復するだけなので、R は常に全長 r、各内端は torus でなく円板普通点である。従って以下の有限追跡に未記録 germ は入らない。分割 R のある他二円板に属する任意内部弧を調べる必要はない。

P_0=F_0=(1,0) とし、§3.2 から P_1=(1+c,c), P_2=(1+c−r,c)。残りの全選択肢を明示する。普通点では入射 O なら次は X（進行方向±45°）又は R（±135°）、入射 R なら X（±90°）又は O（±135°）。

- P_2（R が西向きに到着）：X の南は外へ出る。北は top root ray（直線 y=x+1, x∈[r−c,r]）を横断。O の南東は底辺の非根 (1+2c−r,0) に着く。ここは元の F_0 の辺であって split residual pair の辺ではなく、追加分点も真の根もない。内部 seam の終端にはなれない。従って O の北東だけ。
- P_3=(1+2c−r,2c)（O が北東に到着）：X の東と北はともに外へ出る。R の南は既に実在する P_1P_2 の開部分を横断。従って R の西だけ。
- P_4=(1+2c−2r,2c)（R が西に到着）：X の北は外へ出る。南は left root ray（直線 x+y=r, x∈[0,c]）を横断。O の南東は既に実在する P_1P_2 の開部分に非collinear に突き当たる。これは通常の直線帰還の開部分に分岐を作るため不可。従って O の北東だけ。
- P_5=(1+3c−2r,3c)（O が北東に到着）：X の北は外へ出る。東は top root ray を横断。R の西は外へ出る。南は top root ray を横断。全選択肢が消滅。

全 P_1,...,P_5 は厳密に square 内部であり、従って途中で root に着いたと解釈できない。P_2,P_4 の ordinary vertex が同じ物理点に再来したという抜け道もない（座標が異なる）。記録直線同士の非collinear な交差や既記録開部分への突き当たりはいずれも物理分岐を生む。有限外周帰還の開部分に分岐がないことに反する。□

### 4.2 厳密な不等式証明の再現

上の全比較は a,c に関する有理係数一次不等式。以下の厳密有理区間で比較できる。

    2.19736 < a < 2.19738,
    0.70710 < c < 0.70711.

a²=2+2sqrt2 と 1.4142135<sqrt2<1.4142136、c²=1/2 を平方比較すれば得られる。下記は全使用比較の証明を再現する短い Python 3 コード。一次式の extrema は長方形の四隅で達成されるため、四隅の厳密有理数比較は単なる浮動小数サンプリングではない。

```python
from fractions import Fraction as F
A = [F("2.19736"), F("2.19738")]
C = [F("0.70710"), F("0.70711")]
lo, hi = F("1.4142135"), F("1.4142136")
assert lo**2 < 2 < hi**2
assert A[0]**2 < 2+2*lo < 2+2*hi < A[1]**2
assert C[0]**2 < F(1,2) < C[1]**2
for a in A:
    for c in C:
        r = a-1
        P1 = (1+c,c)
        P2 = (1+c-r,c)
        P3 = (1+2*c-r,2*c)
        P4 = (1+2*c-2*r,2*c)
        P5 = (1+3*c-2*r,3*c)
        assert all(0<x<a and 0<y<a for x,y in
                   (P1,P2,P3,P4,P5))
        assert c<r and 0<a-P1[0]<1
        assert 0<a-2*c<1 and 0<a-1-c<c
        assert P2[0]<a-c<P1[0] and P2[0]<c<P1[0]
        # P2 north intersection, SE reaches a non-root
        assert r-c<P2[0]<r and c<P2[0]+1<c+1
        assert 1<P3[0]<a
        # P3 E/N outside, S intersects P1P2
        assert P3[0]+1>a and 2*c+1>a
        assert 2*c-r<c<2*c and P2[0]<P3[0]<P1[0]
        # P4 N outside, S intersects left ray, SE hits P1P2
        assert P4[0]<c and 2*c-1<r-P4[0]<2*c
        assert P2[0]<P4[0]+c<P1[0]
        # P5 N outside, E intersects top ray, W outside,
        # S intersects top ray
        assert 3*c+1>a
        assert P5[0]<3*c-1<P5[0]+1 and a-c<3*c<a
        assert P5[0]<r
        assert 3*c-r<P5[0]+1<3*c and r-c<P5[0]<r
print("exact rational-box certificate OK")
```

この比較を実行し成功。線分端点の計算と向きの分類は §3–4 の紙上証明による。数値的な dissection feasibility を仮定しない。

### 4.3 W=6 の現在の残余（四 base roots の場合）

- cross split: §3.3 の三排除を適用。端点 labels が対向し、A_0 側 disk の B_0 が非根である型のみ残る。
- residual split: split pair は対辺、かつ O と R は異なる matchings でなければならない。従って R は対向 matching、O は隣接 matching。
- short noncross split: O ray の短縮のため別の検査を要する。§3.3 の条件付き隣接排除を保持。

四 base roots が全て真の根ではない W=6、および §3.3 の部分型以外の W=4 は未処理。既存 R1 O6-BASE-ROOT と包含条件を維持する。O-CHAIN は同一方向の連続輸送が無限であるかどうかを判定しない。わずか五本と最後の一歩で矛盾を得た。

## 5. 正三角形―正五角形：pure-tip 型の直接処理

### 5.1 資源と四頂点包含障害

(3,5), k=4 では g=1,H=2,B=12,s=4。I2 ODD-STRICT-LOW4 により未処理負 Euler は唯一の orientable one-holed torus、他は χ≥0。ANGLE の整数条件から三角形3 tips は一群、五角形5 tips は一群。R1 TP-MIXED-RED の mixed 型とは別に、以下は二群が異なる補曲面に属する pure-tip 型を扱う。各 tip group の w は奇数、tip-free nondisk の w は正の偶数。tip-free disk は存在しない。

T は disks 数、pure disks は全て odd w なので I2 の u=T,t=0,F2=2。DEF+ から

    6=(2−T)+2+(W−T),  W=2+2T,  T≤2.

五角形辺長1、等面積三角形辺長 L。L²=5 cot36°/sqrt3、L⁴=(25+10sqrt5)/3。1<L<2、しかも L>φ（五角形直径、R1 §5.1）。従って三角形の各辺開部分には少なくとも一つの真の root、W_triangle≥3。よって T=0 は不可能。T=1,W=4 又は T=2,W=6。

**PENT-FOUR.** 五角形の連続4頂点は等面積三角形に収まらない。

証明。五角形の外接円半径 R_5=1/(2sin36°)、四点の偏角を 0°,72°,144°,216° とする。その凸包 K の支持関数 h。単位外向き法線 n_j(θ) (j=0,1,2, 相互に120°) を持つ正三角形に K が入るためには、並進を消去して

    L ≥ (2/sqrt3) Σ_j h(n_j(θ))

が必要。なぜなら三角形の内接円半径は L sqrt3/6、三法線の和は0である。角 θ を変化させ、どの頂点が支持点かが変わらない区間では三支持関数の和 S(θ) は sin/cos の線形結合で S''=−S（ラジアン）。S>0 は非退化 K の内部点を原点に取れば直ちに従い、和は並進不変。従って各区間の最小値は端点で達成される。端点は三法線のどれかが K の外向き辺法線になる場合のみ。

法線の順列で角 θ を取り直すと四種類。K の辺法線角は 36°,108°,180°,288°。直接 cos の最大値を取ると S/R_5 は順に

    cos36°+cos12°+1/2,
    cos36°+2cos12°,
    cos36°+cos12°+1/2,
    cos72°+2cos24°.

全て >2.12。例えば cos36°>0.8, cos12°>0.97, cos72°>0.30, cos24°>0.91（後二者は半角式と cos x≥1−x²/2, π<22/7）。sin36°<3/5 より R_5>5/6、sqrt3<7/4。従って必要な L は (20/21)*2.12>2 となる。実際は L<2、矛盾。□

帰結：五角形の連続真の根間の閉外周弧は高々3 tips。五角形の split tips 数を t_P、open roots 数を f_P とすれば

    5+t_P ≤ 3(t_P+f_P).

とくに open roots が無いなら t_P≥3。四頂点包含障害は一つの owner の点集合について成り立ち、ピースの凸性・外周同期を仮定しない。

### 5.2 TP-PURE-4 の証明

T=1,W=4 を仮定。triangle flats は3又は4。

(a) no-cross の可能性。W_triangle=4, W_pent=0 は五角形の5 intervals を同一 cap 内で pair できない。W_triangle=3, W_pent=1 のみ検討すればよい。N は二 cap components であり X が連結だから、少なくとも一つの多境界補曲面が両 cap を接続しなければならない。χ≥0 の接続成分は annulus しかない。

- torus が tip-bearing なら二 tip groups は torus と disk、各一境界で自 cap に属し、それぞれ odd w≥1。接続 annulus は tip-free、最低2 flats（各 cap に少なくとも1）。総 W=4 から五角形 tip group の flat と annulus の flat が五角形側に必要、W_pent≥2 に矛盾。
- torus が tip-free なら w(torus)=2、二 tip groups は disk と χ=0 成分、それぞれ w=1。torus の二 flats は同一 cap に属し、W_pent=1 なので triangle 側。唯一の接続 annulus は χ=0 の tip-bearing group であり、反対 cap に sole flat を持つ。pent tip group が annulus なら W_pent=0、triangle tip group が annulus なら pent disk の flat と annulus flat により W_pent≥2。矛盾。

(b) cross がある、W_triangle=3,W_pent=1。三角形は各辺ちょうど一 flat。三角形 tips と五角形 tips は別補曲面なので、cross は必ず五角形の唯一の split side の proper interval に着く（whole pent side の二端は pent tips、triangle proper interval は一端が triangle tip）。一つ cross なら split side の他方も cross しなければならない（残りは同じ cap 内で長さ<1 の相手がない）。二 cross の長さ x,1−x。triangle の同じ side の両区間が cross なら L=1、不可。従って異なる二辺に cross 一つずつ。

五角形 flat は triangle tip group に属し、二つの triangle flats は pent tip group に属する。その group の w は odd なので≥3。総 W=4 を使い切るため残りの triangle flat も pent group、tip-free 成分はなく、二 tip groups は disk と tip-bearing torus（いずれも一境界）。

二 residual 長 L−x,L−(1−x) がそれぞれ第三辺の interval に pair するなら 2L−1=L、不可。従って residual 同士が pair、第三辺の二 intervals は同一辺 self pair。endpoint matching は tip-tip,flat-flat に限られ、第三辺の flat が singleton circuit となる。これは五角形全 tips を同一一境界成分に持つ pent group に反する。

(c) cross がある、W_triangle=4,W_pent=0。triangle の各辺は split、一辺のみ二 flats、残り二辺は一 flat。唯一の inner interval (flat-flat) だけが whole pent side と cross 可能。従って cross は一つ、長さ1、二端 flats は pent tip group。odd w により第三の triangle flat も pent group、残る一 flat は triangle group。tip-free 成分は無く両 groups は一境界。

二-flat side の inner cross を除く外側二 intervals の長さ x,y は x+y=L−1。pent group の第三 flat のある single-flat side の二 intervals の長さ u,v は u+v=L。これら四 intervals は一端 triangle group・他端 pent group。他の single-flat side の二 intervals は両端 triangle group なので相手にならない。x,y が u,v と pair すると L−1=L。従って x,y は互いに pair、u,v も互いに pair。第三 flat が singleton circuit、(b) と同じ矛盾。

以上、pure-tip 型の W=4 は全て不存在。□

### 5.3 TP-PURE-6：追加の零 Euler 成分を消去

T=2,W=6。二 tip groups は共に disks、torus は tip-free。仮にさらに nondisk があれば w≥2、両 pure disks 各 w≥1、torus w≥2 なのでちょうど一つ、w(disk)=1,1,w(torus)=2,w(other)=2。

I2 DEF+ の F3=W−t−u=4。二つの tip-free nondisk への R'≥2+2 で全てを使い尽くす。従って X_c=0,Y=u=2,I=Σ=0。I=0 かつ X_c=0 から linked row component はなく、no-cross。N の二成分を接続するには other nondisk は mixed annulus でなければならない。各 cap に最低一 flat、総2なので各一つ。pure disks は各自 cap、sole flat もそこ。torus は一境界なので2 flats は同じ cap。従って各 cap の flats 総数は偶数 (1+1 又は1+1+2)。両 cap の辺数は奇数であるから no-cross parity に反する。

よって追加 nondisk は不存在。二 pure disks と tip-free torus のみ、N 連結（全補曲面一境界）。torus の w は2又は4。w=4 なら二 disks は w=1ずつ、w=2 なら w(disk) は1,3。

### 5.4 2-flat torus の完全外周縮約（pure-tip の場合）

w(torus)=2 とする。Q3 TWO-FLAT-COMPRESS により torus の二 flats のみを忘れ、二 pure disks の endpoint circuits は保存。圧縮後 W'=4、cross は保存。両親に実在する圧縮 dissection を仮定しない。

三角形の未分割 full side は同じ triangle full side としか pair できない (L>1)。従ってその本数は0又は2。0 なら §5.2(b),(c) の有限外周排除がそのまま適用される（ここで必要なのは W'=4, cross, 各 pure group odd w と一境界だけ）。矛盾。従って2本の full sides、残り一本の split side のみ。元の実在 triangle 各辺には true open root が必要なので、torus の二 flats は必ずこの二 full sides の対応分割として復元され、両方とも真の根。五角形側に extra flat はない。

三角形の二 full sides を A_0B_0,B_0C_0、split side を C_0A_0 とする。full pair は同順 matching が必須（逆順だと共通 tip B_0 が singleton circuit）。従って A_0,B_0,C_0 は triangle group の path をなす。実在する full pair の二 subpair の root は同じ cyclic fraction t/L (0<t<L) である。

圧縮後の triangle flats を j=1,2,3,4 とする。

**j=1.** split side の二 intervals が共に cross（同 cap pair だけなら cross が無い、一本だけなら他方の相手が無い）。合計 L>1、従って pent partners は異なる full sides の proper intervals。pent whole side とは triangle tip の所属が異なるため cross 不可。pent flats は3、少なくとも2 sides split。2 sides なら残る whole sides 3本は同 cap pair 不可。従って3 sides 各一 flat。二 cross は tip-flat matching で triangle sole flat は pent group、二 pent flats は triangle group。pure w odd により第三 pent flat も triangle group。二 cross の長さ和 L、pent の二 residual の長さ和 2−L<1。これらが第三 split side の二 intervals と pair すれば長さ和1に矛盾。従って残余同士 pair、第三 split side self pair。第三 pent flat は triangle group、両端 tips は pent group なので singleton circuit が強制され、triangle disk に矛盾。

**j=2.** pent flats は2。split triangle side の三 intervals の cross 数は1又は3。

- 3 cross：pent の whole-side cross は triangle の inner interval の高々一本。pent の split sides が1本なら whole sides4本ゆえ whole cross は0、その1本の split side の全3 proper intervals と triangle split side 全体が対応し L=1、不可。split sides が2本なら whole sides3本ゆえ whole cross が一本必要。その cross は inner interval、両端 triangle flats は pent group。二つの outer intervals の cross は pent の proper interval に着き、両 pent flats は triangle group。すると各 group の flat 数2が even、矛盾。
- 1 cross：triangle split side を T_0−F−G−T_1 とする。cross が outer interval T_0F（他方も対称）なら残り FG,GT_1 を pair。逆順 matching は G singleton、同順 matching は F,G とも triangle group を強制。後者では cross T_0F の両端が triangle group のため pent の二 flats とも triangle group。全4 flats が triangle group、odd w に反する。cross が inner FG なら outer pair T_0F,GT_1。同順 matching は F,G とも triangle group、再び全4 flats triangle group。逆順 matching は T_0T_1 link を作るため、full-side links と合わせ全3 triangle tips だけの閉回路となり triangle disk の odd flats が別回路になる。矛盾。

**j=4.** pent flats は0（元の実在でも0）。pure pent disk の pent resource は (1+w_P)/2≤2 (w_P=1又は3)。従って pent split tip≤2。PENT-FOUR による必要条件 t_P≥3 に矛盾。

従って **j=3 が唯一の残り**。pent sole flat がある一 split side、triangle の split side は4 intervals。cross 数は2又は4。whole pent side に cross できる triangle intervals は二つの inner intervals のみ。cross 数4なら whole pent cross が少なくとも2本となりその長さ和だけで2>L。cross 数2の場合も whole pent cross は偶数（whole pent sides4本）なので0。従って二 cross は pent split side の proper intervals であり、長さ x,1−x, 0<x<1。triangle の他二 intervals は same-side pair、各長さ (L−1)/2。

pent sole flat が pent group に属すと、両 cross の両端が pent group となるため triangle の二 inner intervals が cross、triangle 3 flats も全て pent group になり w_P=4 even、矛盾。よって pent sole flat は triangle group。

- w_P=1 の場合、triangle の一 flat のみ pent group、両 cross はその flat に接する二 intervals。残り2 triangle flats と pent flat は triangle group。
- w_P=3 の場合、triangle の3 flats はすべて pent group、両 cross は split side の両 outer intervals。中央二 intervals の self pair は同順 matching（逆順は中央 flat singleton）。

pent resource は q_P=(w_P+1)/2≤2。PENT-FOUR により pent sole flat が added flat で真の根でなければ t_P≥3 と矛盾。従ってこの flat は真の root。さらに 5+t_P≤3(1+t_P) から t_P≥1。w_P=1 なら t_P=1 であり、pent sole open root のある辺と反対側の頂点が split（両閉根間弧の tip 数がそれぞれ3）。w_P=3 なら t_P=1又は2。

TREE-ANGLE-LATTICE により全 triangle tips は unsplit（pure triangle disk）。torus の二 true roots が二 full sides の対応分割に存在すること、残り split side にも少なくとも一つ true root が必要であることを保持する。

以上は pure-tip, w(torus)=2 の有限外周 inventory の縮約である。j=3 の二種類を実現不可能とする最後の幾何証明はまだ無い。w(torus)=4 の型は §5.3 の二 pure disks（各w=1）と torus、PENT-FOUR（少なくとも一つ pent open root、pent tip split は高々一つ）を保持する。PENT-FOUR から t_P≤1 なら f_P≥1、t_P=0 なら f_P≥2。w=4 を2-flat と同様に圧縮することはしない。

## 6. 他の優先問題と直接法の残余

- (4,8)：既存厳密5-piece 上界は B6 §1、R1 §4.1。上界を改変していない。新規の W=6 all-four-base-root の cross/residual split の部分不存在と W=4 の一部分不存在を得たが、全 W=4,6 は未決。特に真の base root が2又は3の型、split O の短い区間を含む型を無条件に除く必要がある。既存の多角形化可能型に4-piece polygonal witness が存在しないことも別に証明する必要がある。4≤d_J≤d_poly≤5。
- (3,5)：R1 mixed-tip torus の縮約を維持。残る mixed determinant の mixed disk +2-flat torus は今回は排除できなかった。pure-tip は §5 で W=4 全排除、W=6 の付加零 Euler 排除、2-flat torus の j=3 縮約。w(torus)=4 と j=3 の二種類が残る。閾値同値性は未解決。
- (4,5)：TREE-ANGLE-LATTICE の pure square tip unsplit と resource の系を得たが、mixed disk や tip-bearing torus 全体の排除はしていない。
- (3,6),(4,6)：既存の構成 R01 §§2,3 の厳密5-piece 上界と下界4を維持。今回の局所角度・直線同時輸送から両対の無制限4-piece 不存在は導けなかった。新しい構成も無し。
- (g,2g) の s=2：FLAT-ROOT-RAY と角度公式は全 even g≥4。正方形に特有の §3.2–4 の横断座標を他の g へそのまま流用しない（例えば g=6 では隣の根 ray との北向き類似交差までの長さが1を超え得る）。一般 s≤2 の残り両偶数辺 H=g の全閾値同値性は未完成。

## 7. 取り除いた証明義務、検証、次の有限課題

本稿で直接排除した証人族には、トーラスの D-on/off 分類、無限円弧交換の位相指数や torsion、円弧中心の輸送、全実在運動語の長さ上界、LOCAL-CONE の無条件化を必要としない。円板端点木の両側の記録済み直線だけを追って矛盾に到達した。§4 の五本追跡は無限同期の有限化ではなく、特定の初期状態からの有限幾何的不存在証明。§5 は純有限外周 pairing と親包含での排除。

正方形の次の直接課題は、base roots が全て真でない場合の disk 内部三叉の両側の実在腕を組み合わせること、および split pair が存在するときの二つの短い subinterval を同時に課金して §3 の横断法を拡張すること。残りの問題を「全 torus の固定運動多角形化」に戻さず、具体的配置の不存在又は同数別証人構成を終端にする。

§4.2 の exact rational-box certificate を実行した。他の新結果は上記紙上証明。外周 pairing の探索と浮動小数による支持幅・直線位置の試算も行ったが、それを完全分類や実在証人の証明に用いていない。Lean 形式化、独立査読、新規4-piece polygonal witness の完全探索は行っていない。Round 01 の固定入力と成果を変更しない。本稿の追加だけを既存の独立研究ブランチにコミットする。
