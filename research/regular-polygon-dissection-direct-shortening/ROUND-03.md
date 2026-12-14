# 正多角形の独立直接証明・証明経路短縮 — Round 03

2026-12-14 JST。等面積正多角形、非退化閉 Jordan 円板による厳密な閉被覆、内部の対ごとの素性、個別平面等長変換（鏡映可）を維持する。整長性、境界面積零、全回転角の存在、全内部境界の有限同期を仮定しない。

## 0. 結果と限界

本ラウンドの完成結果：

1. **NONROOT-TREE / BAR-AXIS**：余剰2の (g,2g) primitive disk で長辺 base flat が非根である場合の全局所端点木を分類する。短辺 tip も非根なら二種類、短辺 tip が根なら一種類。正方形側の三叉における二種類の実在直線配置を決定した。記録済み二腕が同一直線上にあり長さの和が正方形辺長 a であるとき、その方向が水平・垂直であり、両腕の遠端が円板 endpoint classes に属する型は不存在。根に連なる有限直線追跡に直接適用可能。
2. **NONROOT-H**：従来の H 強制を、到着する円板の base flat が根でない場合にも拡張した。三叉の二種類を共通に排除する。W=6 の三つの連続した base roots を持ち、当該追跡に関わる区間が未短縮の全配置を排除できる。短縮された隣の O ray を含めた適用条件も示す。
3. **COMPLEMENTARY-SPLIT**：W=6、四つの base flats が真の根の場合の cross/residual/O split に対する補完的長さ障害。対向残余 pair の場合は両短縮 R rays が必ず外側方向（根の元の辺へ向かう方向）に伸び、短縮長を厳密区間に制限する。cross split でも補長による範囲を得る。これらは区間外の実在証人を完全排除する部分定理であり、区間内の実現を主張しない。
4. **TP-PURE-4FLAT**（本ラウンドの主要な完全排除）：正三角形―正五角形の4-piece pure-tip 型で、唯一の tip-free 一穴トーラスが4 refined flats を持つ場合はすべて不存在。端点所属だけで五角形 whole-side cross を排除し、三角形側 flats 数3,4,5 の全てを長さ和又は singleton endpoint circuit の矛盾で閉じる。鏡映混在可。円弧交換を調べない。さらに独立な有限検査を実行し、区間長を正にできる候補が零であることを確認した。
5. **TP-GLIDE**：残る pure-tip 2-flat torus の二種類でも、圧縮後の三角形の同一辺 residual pair は同順 endpoint matching が必須。実在 return は滑り反射。mixed-tip 型と合わせて (3,5) の未処理 torus 全体で全 owner motions 同一 determinant を排除する（なお純多角形分割全般の同一 determinant 排除ではない）。

最終目標の対単位の閾値同値性は未決。(4,8) の W=4,6 は未処理部分を残し、(3,5) では mixed-tip 2-flat torus と pure-tip 2-flat torus の二種類（いずれも mixed determinant）が残る。新しい4-piece polygonal witness は得ていない。既存の C12 の閾値同値性7/12、(4,8) の 4≤d_J≤d_poly≤5 を維持する。以下は新規の厳密な部分定理と未証明の終端命題を区別したものである。

## 1. 固定入力と記号

- R2: [本研究 Round 02](https://github.com/tara-sooo/math/blob/cb5b14095203499755a289a625605f1600b0cdab/research/regular-polygon-dissection-direct-shortening/ROUND-02.md), blob 4f2b3121d19946b03ad75cf4623da1fd2d896ae5。§2 TREE-ANGLE-LATTICE, FLAT-ROOT-RAY、§3 THREE-COLOR, O-SQUARE-CROSS、§4 O-CHAIN、§5 TP-PURE-4, TP-PURE-6。
- R1: [本研究 Round 01](https://github.com/tara-sooo/math/blob/d49fe61b34cfb46b974032cde0c154b66a22e9d5/research/regular-polygon-dissection-direct-shortening/ROUND-01.md), §2 DISK-TREE, PATH-ANGLE、§3 PRIMITIVE-DISK-ANGLE、§4 O6-BASE-ROOT、§5 TP-MIXED-RED。
- I2: [統合 R02](https://github.com/tara-sooo/math/blob/40b63e60e783561baaaf989e479ccf9580f3d761/research/regular-polygon-dissection-method-integration/ROUND-02.md), §§2–4,7 LOW2-GCD-PROFILE, §12 ODD-STRICT-LOW4。I1: [統合 R01](https://github.com/tara-sooo/math/blob/464c4b7c51f8331cefb03d6ff60ead976fb212fe/research/regular-polygon-dissection-method-integration/ROUND-01.md), DEF, J-ROW。
- Q3: [正多角形同値性 R03](https://github.com/tara-sooo/math/blob/5ac498213e53b94b27ab53289c4eb70764532325/research/regular-polygon-dissection-equivalence/ROUND-03.md), §7 TWO-FLAT-COMPRESS, O4-SINGLE-CIRCUITS, O6-COMPACT-RED。Q4: [同値性 R04](https://github.com/tara-sooo/math/blob/5ac498213e53b94b27ab53289c4eb70764532325/research/regular-polygon-dissection-equivalence/ROUND-04.md), ENDPOINT-DEFICIT。
- [一般下界固定点](https://github.com/tara-sooo/math/tree/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds), B1 finite physical graph, EULER, ANGLE, B6 §1 既存5-piece上界, §5 OCTARC。その他 R1/R2 の固定入力、構成、負対照を保持。

Round 02 の branch readback と固定 commit の内容が一致することを確認した。新しい直接排除に Q4 の円弧交換の完全分類を用いない。

s=4k−(m+n+6−H)、H=max(gcd(m,n),gcd(m−2,4)+gcd(n−2,4))。D は実在 endpoint graph。真の外周 root と追加 flat を区別する。以下の記録区間は実在有限外周帰還の全開区間であり、開区間内部に真の物理分岐はない。圧縮で消した点を越えて一つの記録区間を架空に延長しない。

## 2. 非根円板の全三叉型

### 2.1 NONROOT-TREE（全偶数 g≥4）

(g,2g) の s=2 の未処理 profile の primitive disk。R2 §2.2 の記号を使う。短辺長1、長辺長 L、r=L−1、α=π/g、A=π−2α、C=π−α。四つの外周 vertices は巡回順

    A_0 — B_0 — C_0 — F — A_0

で、A_0 は長辺 tip、F は長辺 base flat、B_0,C_0 は短辺 tips。対応 endpoint links は X_A,O,X_F,R、圧縮前の長さは必要なら正の subinterval 長。両 placement の資源は1ずつ。R1 PRIMITIVE-DISK-ANGLE により A_0 は非根、短辺 tip root があるなら B_0 のみ。

**定理.** F が非根なら長辺側にちょうど一つの内点三叉 K_S がある。次の型以外はない：

(i) B_0 が真の根：A_0→B_0→K_S, C_0→K_S, F→K_S の三枝（中間普通点を省略）。K_S の三 sector angles は α,C,π。R と X_F の二腕は反対方向の一直線、O は R と角 α、X_F と角 C。

(ii) B_0 が非根：短辺側の三叉 K_O も一つある。次の二つの木だけ。
- Type I: K_O に A_0,B_0 の葉枝、K_S に C_0,F の葉枝、K_S と K_O を中間枝で結ぶ。K_S の sector angles は α,C,π で (i) と同じ二腕。
- Type II: K_O に A_0,F の葉枝、K_S に B_0,C_0 の葉枝。K_S の sector angles は 2α,C,C。X_A,X_F の二腕は角 2α をなし、O は双方と角 C。K_O には R,X_F の一直線の二腕、第三の X_A 腕がある。

証明。DISK-TREE で D は木、全 sector の両側 germ が記録済み、各 placement の資源1は真の根一つ又は内点三叉一つに尽きる。

(i) B_0 が真の根なので短辺側に三叉は無い。R1 の A_0 の葉からの道は B_0 に最初に到達し、到着角 A。F の葉の角πは B_0 の親角 C<π に収まらず、B_0 の手前に接続できない。残る D は B_0 の残余 sector α の枝、C_0 の枝、F の枝が K_S に到達する三叉木。PATH-ANGLE で sector は α,C,π。境界歩道の各 link は木の一意の道を通るので、F と C_0 の間の ray は X_F、F と A_0 側の間は R、C_0 と B_0 側の間は O。従って記載した実在腕。

(ii) 両 placement に一つずつ三叉、全4 exterior vertices は葉。degree2 の内部点を縮約すると二つの三叉を一辺で結ぶ木であり、各三叉に二葉枝。A_0 が K_S に付くと、その到着角は 2π−A=π+2α。もう一つの葉枝は F ならπ、B_0 又は C_0 なら C=π−α。どの場合も和>2π。よって A_0 は K_O に付く。もう一葉は B_0 又は F に限られる。実際、A_0,C_0 と B_0,F の交互 partition なら中央の tree edge を境界巡回 A_0,B_0,C_0,F が4回横切るが、各 D edge の使用は2回（DISK-TREE）なので矛盾。

A_0,B_0 が K_O のとき、到着角 A,2π−C の和は2π−α。K_S には C,π が到着して残余 α。A_0,F が K_O のとき、到着角 A,π の和は2π−2α。K_S には C,C が到着して残余2α。実在 endpoint links は木の各枝間の contour 順から表記通り。どちらも各記録区間の実在長全体を枝の ray として輸送する。□

注意：F 非根であっても square triple が常に平行 bar 型であるわけではない。Type II の 2α の三叉を除外せず扱うことが必要である。この分類は負補曲面内部には適用しない。

### 2.2 正方形での有限追跡の遷移表

g=4, α=45°。通常 degree2 内点での二色は、それが乗る縮約前の tree edge の両側 endpoint links で決まる。同じ sector 又はその補角を持つので、小さい ray angle を取れば進行方向の絶対 turn が決まる。

| 円板の縮約枝 | 二色 | turn |
|---|---|---:|
| A_0 の葉枝 | X_A,R | 90° |
| C_0 の葉枝 | X_F,O | 45° |
| B_0 が葉の枝 | X_A,O | 45° |
| Type I の中央枝、又は F 真根の場合の残余枝 | O,R | 135° |
| F 非根の葉枝 | X_F,R | 0° |
| Type II の中央枝 | X_A,X_F | 90° |

F,B_0 両根の場合と F 根・B_0 非根の場合の残余枝は R2 THREE-COLOR を保持する。表は可能な遷移の上集合であり、各円板では実際の木型に限定する。Type II では O→R を許さなくてもよい。普通点で色が変わる方向の正負は自由に過大評価してよい。

K_S の三叉は (i), Type I では X_F,R が反対向きの bar、O stem は R と45°。Type II では X_A,X_F が直角、O ray はそれぞれと135°。これは通常点に新しい turn を追加するだけではなく、三叉で二本の追加 ray を同時に要求する。

**GRID-SEED.** 正方形の真の disk base root F から開始する O ray の方向は対角（π/4+π/2 Z）。そこから disk ordinary points と disk triples のみを辿る既知部分では O は対角、X_A,X_F,R は水平又は垂直である。

証明：R2 FLAT-ROOT-RAY を初期条件として表の全行と二種類の三叉を確認。鏡映を含め turn の符号を両方許しても成立。初期 ray と連結しない記録直線の方向を格子に固定する主張ではない。torus endpoint に入った後も格子が保存されるとは仮定しない。□

### 2.3 BAR-AXIS と PERP-BAR

**BAR-AXIS.** square level の (i) 又は Type I の三叉、及び F 非根の葉枝上の square ordinary point で、X_F,R の両腕が未短縮、両腕の遠端 labels が disks であるとする。この二腕の支持線が水平又は垂直であれば不存在。

証明。二腕は反対向きに全長1,r を持ち、一直線の長さ a=1+r の segment をなす。内点を通る水平・垂直な長さ a の segment は square の対辺に達する。内部 seam が外周に達するなら真の root（単一 owner が外周近傍を占める非根には内部 seam は達しない）。しかし disk に属する square tip は unsplit、disk の真の base flat root の内向き ray は O のみ（R2 FLAT-ROOT-RAY）。X_F や R はそこに内側から達することができない。両端が disk labels であるから torus root に達する可能性も無い。矛盾。□

特に W=6 で X_F,R の双方が split pair でない bar について、GRID-SEED と組み合わせると、任意の root-seeded finite trace の途中にその bar が現れることは不可能。ordinary straight X_F↔R も同時に排除する。W=4 では遠端 labels が disk であることを確認して適用する。

**PERP-BAR.** square 内の interior seam からなる全長 a の二つの bar（各 bar は2本の実在記録区間からなる）が互いに直交することは不可能。非格子方向も許す。

幾何証明：square の辺を軸とし、方向 u=(cos θ,sin θ), v=(-sin θ,cos θ) を対称性で 0≤θ≤π/4 としてよい。二 segment の中点 p,q の座標差は各軸で高々 a(2−cos θ−sin θ)/2。従って |(p−q)·u|, |(p−q)·v| は高々 a (cos θ+sin θ)(2−cos θ−sin θ)/2≤a/2。θ>0 なら厳密不等号（t=cos θ+sin θ>1 で t(2−t)<1）。二支持線の交点は両 segment の相対内部にある。θ=0 でも各 segment が square の内部を通るので横断点は両者内部。交点が一方の記録区間の開内部ならそこに物理分岐を作る。交点が両 bar の中心の通常点・三叉なら四本以上の distinct germs が必要で普通点・三叉の degree に反する。□

これは内部全体の方向が格子であるとの仮定を要しない。互いに非直交の未知方向の bar を一括排除する結果ではない。

## 3. NONROOT-H：非根三叉を含む直接横断

a=sqrt(2+2sqrt2), c=1/sqrt2, r=a−1。square は [0,a]^2、F_0=(1,0)、F_1=(a,1)、F_2=(r,a)、F_3=(0,r)。正巡回方向を選び、F_i の添字は mod4。F_i の label はその primitive group。O matching, R matching の意味は R2 §3.3。

記号

    δ=a−1−c, e=1+2c−a, n=a−2c=1−e,
    λ=δ/c.

0<e<δ<1/2<c<n<1、r−c=δ、0<λ<1。特に r>c。

### 3.1 局所強制

F_i が真の disk root、その O ray が実在全長1、遠端が disk group に属し、遠端の全 X_A,X_F,R 候補が未短縮とする。さらに次の F_(i+1) が真の disk root で、その O ray の実在長が λ 以上とする。

**定理.** F_i の O ray の内端から、R2 §3.2 と同一の H_i、すなわち長さ r の水平/垂直 ray が一意に強制される。到着 group の F が真の根であることを要求しない。

証明。回転して i=0。O ray の内端 P=(1+c,c)。ordinary point なら表より次は X の東又は北、R の西又は南。

東 X は a−(1+c)=δ<1 で収まらない。北 X は F_1 の O ray と (1+c,a−c) で横断。距離 n<1、F_1 からの距離 λ≤その O 長。等号でも非collinear な枝が X の開内部へ着くので不可能。南 R は c<r で収まらない。

到着点が square triple なら NONROOT-TREE の二種類。Type I（(i) を含む）では X_F,R の一直線の bar が水平又は垂直（GRID-SEED）。水平なら東側の余裕δ<min(1,r)、垂直なら南側の余裕 c<min(1,r)。従って両腕を同時に収容できない（ここでは遠端 label の仮定すら不要）。Type II では O ray の来る方向が南西なので、X_A,X_F の二腕は東と北。東の全長1が収まらない。従って三叉でもない。

残る西 R のみ、H_0=[(1+c,c),(1+c−r,c)]。□

### 3.2 隣接二根への帰結

F_i,F_(i+1) が §3.1 の全条件を満たすなら、両 H_i,H_(i+1) は相対内部で横断し不存在。交点は i=0 で (a−c,c)。R2 O-SQUARE-CROSS の座標不等式をそのまま用いる。

**新しい3-root family の完全排除.** W=6 で F_i,F_(i+1),F_(i+2) の三つが真の根、残る一つが非根であってもよい。最初の二つの O rays が全長1、F_(i+2) の O ray が λ 以上、O(i),O(i+1) の disk labels に短縮 X/R 候補が存在しないなら全て不存在。特に split が cross 又は residual であり、影響を受ける二 labels が {O(i),O(i+1)} と互いに素なら排除できる。短縮 O が第三根にある場合も同じ長さ条件で排除できる。

到着側非根に起因する内部三叉を列挙して別の長い追跡を行う必要はなくなった。第四根が非根のすべての W=6 を排除したとは言わない。

## 4. COMPLEMENTARY-SPLIT：相補長を用いた直接排除

W=6 tip-free torus 残存型で四つの base F が真の根とする。Q3/I2 により追加二分点はただ一つの paired interval の対応分割。その二つの subinterval の長さは元の pair 長に和が等しい。元の pair の affine map が共通であっても、実在 word の一致は仮定しない。

### 4.1 residual split

R pair の影響 labels は二つ。R2 により隣接 pair は既に不存在。従って対向 labels（R matching は対向）、O matching=R matching も R2 O-CHAIN により不存在。以下 O matching は隣接。

影響を受ける根は二 labels の O 逆像で対向し、影響を受けない二根は H を全長 r まで強制される（全 O rays は1、到着側 X/R が全長）。影響を受ける各根からの O ray の内端を回転して P=(1+c,c) とする。次の根には全長の H が存在する。X は全長で東/北とも §3.1 と同じ矛盾。四根は真なので square ordinary point である。R の選択は短縮長 d>0 の西又は南。

- 西：次の根の全長 H と、距離 e=1+2c−a で横断（d≥e でも記録 H の開部分への突き当たりなので不可）。
- 南：square への包含から d≤c が必要。

e<c ゆえどちらも d≤c を必要とする。二短縮長 d,d' は d+d'=r、従って双方 d,d'≥r−c=δ>e。ゆえに両者とも西は不可能、必ず南（元の根のある辺への向き）に伸びる。

さらに O matching が隣接なので、影響を受ける根のある二辺は split residual pair の二辺の補集合である。南の d=c の場合はその非分割辺の座標1+c の flat で終わるが、そこは唯一の base flat F の座標1でも tip でも extra flat でもなく、真の root ではない。従って d<c,d'<c。

**結論.**

    r−c < d < c,   r−c < d' < c,
    d+d'=r.

この開区間外の内分比はすべて不存在。両短縮 ray の遠端は square の内部 torus sites であり、その後は円板のみの追跡で決まらない。これを勝手に通常三色 trace に復帰させない。数値目安：0.49026<d<0.70711、d/r は約0.40945～0.59055。元の全長 r からの割合であり角度ではない。

### 4.2 cross split

影響を受ける disk labels が同一又は隣接なら R2 の排除を保持。対向 labels が残る。影響を受けない二根は対向し、それぞれ全長 H が強制。影響を受ける二根の O 内端では、全長 R の西は隣の H を横断、南は外に出る。従って短縮された X を使わなければならない（到着 group でその X_A/X_F 遷移が許されなければその時点で不存在）。

X の東は d≤δ、北は d<n が必要（d=n でも隣の O ray の開内部に接続するため不可）。δ<n。短縮長 d,d' は和1なので

    e=1−n < d < n,   e < d' < n.

また 2δ<1 から少なくとも一方は d>δ、必ず北向き。従って両方が短い東向き枝に逃げる配置は不存在。短縮 X_A 側の B_0 が真の根なら R2 THREE-COLOR により O→X_A を選べず、既存 R2 排除も成立。残るのは対向 labels、必要な B_0 非根、上記の補長区間の型。追加分点で停止した後の実在経路の矛盾は未完成。

### 4.3 O split

split O pair の二 labels が隣接なら、非影響の二根を F_i,F_(i+1) と取る。次の短縮根 F_(i+2) の O 長が λ 以上なら §3 により両 H が強制され不存在。従ってその短縮長 d<λ、他方 d'=1−d>1−λ。非根の三叉を含めても §3 の適用条件下で同じ排除。

対向 O split や残る短い ray を持つ配置は今回全排除していない。三種類の split に共通する要点は、短い区間を独立に任意長として扱わず、両端の相補長と同じ実在 H を同時使用することである。

### 4.4 厳密比較

以下の Fraction 比較を実行し成功した。各比較は a,c の affine inequality（λ<1 は δ<c に変換できる）、矩形四隅での厳密確認で十分。

```python
from fractions import Fraction as F
A=(F('2.19736'),F('2.19738'))
C=(F('0.70710'),F('0.70711'))
lo,hi=F('1.4142135'),F('1.4142136')
assert lo**2<2<hi**2
assert A[0]**2<2+2*lo<2+2*hi<A[1]**2
assert C[0]**2<F(1,2)<C[1]**2
for a in A:
    for c in C:
        r=a-1; delta=a-1-c; e=1+2*c-a; n=a-2*c
        assert 0<e<delta<c<r<a
        assert 0<delta<F(1,2)<c<n<1
        assert 0<r-c<c and r>2*e and e<r-c
        assert a-c<1+c and 1+c-r<c<a
        assert 1+c-r<a-c and 0<n<1
        assert 1+c<a and c+1<a and a-1-c<1
        assert 0<delta/c<1
```

これにより全座標比較を正確に保持。浮動小数の内分比探索は上記の不存在証明に用いない。

## 5. TP-PURE-4FLAT：正三角形―正五角形の4-flat torus 完全排除

### 5.1 共通の端点所属原理

外周 paired intervals の endpoint links は各補曲面内に留まる。各 exterior vertex にその所属 complement の label を付ける。同じ pair の二 intervals は unordered endpoint label multiset が一致しなければならない。真の root/added cut の区別とは独立である。

一境界補曲面ではその全 exterior vertices が一つの endpoint circuit に属する。ある頂点の両 endpoint flags が互いに match して singleton circuit を作れば、他の exterior vertices と同じ一境界成分には属せない。

特に三角形の一辺が唯一の flat U で分けられ、両 tips が T label、U が T 以外、二 proper intervals が同一辺で pair するとき、label-preserving matching は tip-tip と U-U を結ぶ逆順のみ。U が singleton circuit となる。これはどちらかの側が真の根かどうかを問わない。

### 5.2 設定

R2 TP-PURE-4, TP-PURE-6 を固定前提とする。pure-tip の唯一の未処理負Euler成分が orientable one-holed torus の場合、W=6、二 pure-tip disks と tip-free torus のみ。ここで torus が4 flats を持つと仮定。T=三角形3 tips を含む disk、P=五角形5 tips を含む disk、Q=tip-free torus。全6 refined flats の label inventory は

    T : 1 flat, P : 1 flat, Q : 4 flats.

三成分は全て一境界、N connected、少なくとも1 cross pair が存在。

五角形辺長1、三角形辺長 L。L^4=(25+10sqrt5)/3、φ<L<2（R1 §5.1）。従って三角形の各辺の開部分に真の root が必要。triangle flats 数 j≥3。P disk の pent level resource は1（ANGLE/EULER、w_P=1）。全 pent tips は P disk にあるため split tips は高々1。一親を複数非退化 Jordan 円板で覆うなら外周には少なくとも二つの真の roots が必要（R1 §3.4）。従って五角形に少なくとも一 open root、j≤5。

**NO-WHOLE-CROSS.** 五角形の whole side は P,P endpoint labels を持つ。しかし三角形の P-labelled vertex は全体で高々一つの flat であり、P,P の interval はない。よって五角形の全 whole sides は必ず五角形内で相互 pairing。鏡映の有無を問わない。

以下 j=3,4,5 の三場合だけを処理する。全 cross は非全長の pent intervals。区間長の正値性と正確な親の full-side sums を使う。

### 5.3 j=3（各 triangle side が一度だけ split）

全 triangle intervals は一端に T tip を持つ。cross がある以上 pent 側に T flat が必要で、唯一の T flat は pent 側にある。その二つの incident intervals のうち少なくとも一つが cross。もう一つも cross でなければならない（同じ pent 内で T endpoint を持つ相手は既使用の区間だけ）。従って cross はちょうど二つ、長さ x,y>0、x+y≤1。

この二 cross が同じ triangle side なら L=x+y≤1 となり矛盾。異なる二辺から1本ずつとする。残りの四 triangle intervals は長さ L−x,L−y と、第三辺の二 intervals（和 L）。もし前二者がそれぞれ第三辺の interval と pair すれば 2L−(x+y)=L、L≤1 に矛盾。従って前二者は互いに pair、第三辺の二 intervals は互いに pair。

第三辺 flat は T ではない（唯一の T flat は pent）。§5.1 の singleton circuit が強制される。P は5 tips を持ち、Q は4 flats を持ち、どちらも一境界なので矛盾。□

### 5.4 j=4

triangle flat 配分は2,1,1。pent は二 flats。二つの pent sides をそれぞれ split していれば whole sides は3本、NO-WHOLE-CROSS により奇数本を内部 pairing できない。従って一辺に二 flats、proper intervals 三本、他の whole sides 四本。cross は奇数、1又は3。

**3 cross.** pent split side の両 outer intervals は P tip を含み、triangle の唯一の P flat は triangle 側になければならない。従って二つの outer cross の triangle partners はその P flat の両隣の intervals。pent の二 flats の labels は T,Q 又は Q,Q（T flat は全体で1）。

Q,Q の場合、triangle の P flat の両隣が Q flats である必要があるから一辺に3 flats が必要。2,1,1 に矛盾。

T,Q の場合、唯一の T flat は pent、triangle の残り三 flats は Q。triangle の P flat は2-flat side 上で T tip と Q flat の間にある。pent inner cross の labels は T,Q。これが同じ triangle side の残り outer interval に着けば3 cross の長さ和 L=1、不可。別の single-flat side に着くとする。pent inner interval 長 z とすると、二 outer cross 長の和は1−z。triangle に残る四 T-Q intervals は、2-flat side 残り L−1+z、cross を含む single-flat side 残り L−z、第三辺二 intervals（和 L）。前二者が第三辺の二 intervals に pair すると 2L−1=L、不可。従って前二者は互いに pair、第三辺は self-pair。第三辺 Q flat が singleton、矛盾。

**1 cross.** まず P flat は triangle 側。もし P flat が pent 側なら triangle に P endpoint がなく、pent split side の二 outer intervals も、P flat に接する inner interval も cross 不可となる。従って pent flats は T 又は Q である。cross が outer interval だと pent に残る inner と他の outer の endpoint labels が一致しない（outer だけが P を持つ）。従って cross は inner interval、outer 二つは互いに pair。そのため両 pent flats の label が一致し、両方 Q（T は1つのみ）。cross の triangle partner は Q-Q であり、2-flat side の唯一の inner interval に限る。triangle の残り二 single-flat sides の flat labels は T と P。

残る triangle intervals は T-Q 二つ、T-T 二つ、T-P 二つ。label ごとに pair するしかない。P flat のある single-flat side は self-pair、P singleton circuit に矛盾。□

### 5.5 j=5

pent sole flat の side に proper intervals 二つ、whole sides 四つ。NO-WHOLE-CROSS より二 proper intervals はともに cross（cross が存在し、一つだけなら残りの相手がない）。triangle の P flat が必須で、両 cross はその両側。

pent sole flat が P なら cross labels P-P が triangle に存在しない。T なら triangle に他の T flat がないので、両 cross の他端は T tips、すなわち triangle side の全長 L がその二 cross により覆われ L=1、不可。

残る pent flat は Q。両 cross は P-Q。triangle の P flat の両隣に Q flats があり、同じ一辺に少なくとも3 flats。残り2辺にも真の根を要するから配分3,1,1。この3-flat side の二 inner intervals は cross で長さ和1、二 outer intervals は T-Q、長さ和 L−1。残り二 single-flat sides は T flat と Q flat を一つずつ持つ。T-T は独立 pair。四 T-Q intervals のうち3-flat side の二 outer を Q-flat side の二 intervals と pair すれば L−1=L、不可。従って former 同士 pair、Q-flat side は self-pair。Q singleton circuit、矛盾。□

以上 j の全場合を尽くし **TP-PURE-4FLAT**。これは必要条件を残すだけの表ではなく、当該 torus 型の実在 Jordan witness 全体の不存在。T,P,Q の内側の曲線の形状、等長運動の群、位相指数は未使用。

### 5.6 独立の厳密有限検査

紙上証明を検査するため、14 exterior intervals、T/P/Q の3 labels、三角形各辺少なくとも1 flat、五角形少なくとも1 flat、各 label につき単一 endpoint circuit、少なくとも1 cross、正の lengths、という過大集合を独立に列挙した。幾何証明を代替するためではないが、下記の検査単独でも TP-PURE-4FLAT の必要条件矛盾を再現できる。

- flat allocation は各 cap の巡回 relabeling のみで重複を除く。鏡映符号は除かない。
- 唯一の T flat と P flat の全位置を割り当てる。
- label-preserving pair と二 endpoint bits を全列挙。DSU で各 label が一つの回路であることを確認。
- 区間長変数を pair ごとに置く。side rows の係数は0,1,2、右辺は三角形 L、五角形1。非負 feasible polytope は有界。独立 support columns の Cramer/RREF 解を全て検査し、全列がいずれかの非負解で正である場合と、同時に全列が正である場合は同値（有限平均）。L は無理数なので zero equation の 1,L 係数を別々に検査。符号は L^4=(25+10sqrt5)/3 から rational fourth-power comparisons。

実行結果（巡回 allocation representatives 上のラベル付き pair/bit 数）：

| j | endpoint / cross 条件通過 | 正の side-length system 通過 |
|---|---:|---:|
| 3 | 0 | 0 |
| 4 | 80 | 0 |
| 5 | 70 | 0 |

全数は実在幾何配置数ではない。最後の列が零であることを確認した。再現コード（Python 3, standard library のみ）：

```python
from collections import Counter
from itertools import combinations
from fractions import Fraction as F
from functools import lru_cache

def comp(n,k,mi=0):
    if k==1:
        if n>=mi: yield (n,)
    else:
        for x in range(mi,n-mi*(k-1)+1):
            for v in comp(n-x,k-1,mi):
                yield (x,)+v

def setup(ts,ps):
    labels=[]; edges=[]; flat=[]
    for cap,counts in enumerate((ts,ps)):
        start=len(labels)
        for i,c in enumerate(counts):
            v=len(labels); labels.append(cap)
            for j in range(c):
                flat.append(len(labels)); labels.append(-1)
            row=i if cap==0 else 3+i
            for j in range(c+1):
                edges.append((v+j,v+j+1,row,c==0))
        a,b,row,full=edges[-1]
        edges[-1]=(a,start,row,full)
    return labels,edges,flat

def pairgen(edges,lab):
    n=len(edges); pairs=[]
    def rec(rem):
        if not rem:
            p=list(range(n))
            def find(a):
                while p[a]!=a: a=p[a]
                return a
            def join(a,b): p[find(a)]=find(b)
            cross=0
            for i,j,rev in pairs:
                a,b,r,_=edges[i]; c,d,s,_=edges[j]
                if rev: c,d=d,c
                join(a,c); join(b,d)
                cross+=(r<3)!=(s<3)
            if not cross: return
            if any(len({find(i) for i,z in enumerate(lab)
                        if z==k})!=1 for k in range(3)):
                return
            yield tuple(pairs); return
        i=rem[0]; a,b,r,full=edges[i]
        for j in rem[1:]:
            c,d,s,f2=edges[j]
            if full and f2 and ((r<3)!=(s<3)): continue
            for rev in (0,1):
                u,v=(d,c) if rev else (c,d)
                if lab[a]==lab[u] and lab[b]==lab[v]:
                    pairs.append((i,j,rev))
                    yield from rec(tuple(k for k in rem
                                         if k not in (i,j)))
                    pairs.pop()
    yield from rec(tuple(range(n)))

# sign(x+y L), L^4=(25+10sqrt5)/3, L>0
def sg(x,y):
    if not y: return (x>0)-(x<0)
    if not x: return (y>0)-(y<0)
    if (x>0)==(y>0): return 1 if x>0 else -1
    z=abs(x/y); q=3*z**4-25
    t=-1 if q<=0 else (q*q>500)-(q*q<500)
    return t if x>0 else -t

@lru_cache(None)
def feas(rows):
    n=len(rows); m=8; positive=set()
    for k in range(1,n+1):
        for S in combinations(range(n),k):
            A=[[F(rows[j].count(i)) for j in S]
               +[F(i>=3),F(i<3)] for i in range(m)]
            p=0; ok=True
            for j in range(k):
                t=next((t for t in range(p,m)
                        if A[t][j]),None)
                if t is None: ok=False; break
                A[t],A[p]=A[p],A[t]
                v=A[p][j]; A[p]=[u/v for u in A[p]]
                for i in range(m):
                    if i!=p and A[i][j]:
                        v=A[i][j]
                        A[i]=[x-v*y for x,y in zip(A[i],A[p])]
                p+=1
            if not ok or any(any(A[i][-2:])
                             for i in range(p,m)): continue
            signs=[sg(*A[i][-2:]) for i in range(k)]
            if min(signs)<0: continue
            positive.update(j for j,s in zip(S,signs) if s>0)
            if len(positive)==n: return True
    return False

for j in (3,4,5):
    counts=Counter()
    for ts in comp(j,3,1):
        for ps in comp(6-j,5):
            if ts!=min(ts[i:]+ts[:i] for i in range(3)): continue
            if ps!=min(ps[i:]+ps[:i] for i in range(5)): continue
            lab,e,fl=setup(ts,ps)
            for a in fl:
                for b in fl:
                    if a==b: continue
                    for x in fl: lab[x]=2
                    lab[a]=0; lab[b]=1
                    for pairs in pairgen(e,lab):
                        counts['pairings']+=1
                        rows=tuple(sorted(tuple(sorted(
                             (e[i][2],e[k][2])))
                             for i,k,_ in pairs))
                        if feas(rows): counts['feasible']+=1
    print(j,counts['pairings'],counts['feasible'])
    assert counts['feasible']==0
```

## 6. 残る2-flat torus：TP-GLIDE

R2 §5.4 の pure-tip 二種類を保持する。圧縮後の triangle side inventory は二 whole sides AB,BC と四 intervals の split side CA。pent は唯一の split side。元の torus の二 flats は AB,BC の同じ巡回比の対応分割であり、双方 true roots。pent sole flat は T disk。w_P=1 又は3（ここでは P disk の flats 数）。

w_P=3 の場合、CA の三 flats は P labels、外側二 intervals が cross、中央二 intervals の pair は逆順なら中央 singleton なので同順（R2）。w_P=1 の場合、唯一の P flat の両隣の intervals が cross、残り二 intervals が同じ CA 上の residual pair、長さは (L−1)/2。残り二 intervals が隣接するとき、逆順なら共有 T flat singleton。離れているときは CA の両外側 intervals、逆順なら C,A を直接結ぶ tip-tip link が生じ、既存 AB,BC の二 links と三 tips のみの回路を閉じる。T disk は3 flats も持つので矛盾。よって残る二種類とも同順。

同一 cap 同一辺の互いに異なる区間への同順 actual return は接線を保存して inward side を outward side へ送り、非零平行成分を伴う滑り反射（R1 §5.3 の parity）。この residual pair は torus 圧縮で変更されないから actual return の存在が保証される。全 owner maps の determinant が同じなら同一 cap return は偶数 owner steps の積で +1、矛盾。

従って TP-PURE-4FLAT, TP-GLIDE と R1 TP-MIXED-RED を合わせ、(3,5) の残る非多角形化 torus 型はいずれも2 flats、かつ混合 determinant に限定される。mixed-tip 型の最終排除、pure-tip 二種類の混合 determinant 最終排除は今回得ていない。glide reflection を持つ relative group から全局所 holonomy が非compact と結論することはできない（visible group と torus の subgroup は異なる）。

## 7. 結果台帳、不要な証明義務と次の直接終端

| 問題 | R03 の確定差分 | 残り |
|---|---|---|
| (4,8), W=4 | NONROOT-TREE, BAR-AXIS, NONROOT-H の適用可能部分 | tip-bearing torus を含む全残り配置 |
| (4,8), W=6 | 非根の三叉を許した新しい3-root 排除、四根 split 長範囲外の排除 | 2～3根の残り型、四根の対向 short split の許容区間、O split |
| (3,5), pure-tip | W=6 4-flat torus 全排除、2-flat の同一 determinant 全排除 | 2-flat の二種類、混合 determinant |
| (3,5), mixed-tip | R1/R2 の縮約を保持 | 2-flat, 混合 determinant |
| 一般 (g,2g) | 非根端点木の二型は全偶数 g≥4 | g≥6 への親包含終端、一般 s≤2 の閾値 |
| (4,5),(3,6),(4,6) | 既存の定理・上界を保持 | 対単位の新規決着なし |

除去した義務：TP-PURE-4FLAT ではトーラスの固定運動多角形化を一切考える必要がなく、外周端点 labels と side-length sums だけで矛盾した。NONROOT-H は三叉を含む円板で追加の運動語や局所無限交換を求めず、同じ二根横断を適用できる。COMPLEMENTARY-SPLIT の区間外では短い直線を無限に追う必要がない。PERP-BAR は未知の方向の一部を二本の有限 segment だけで排除する。

残る W=6 の問題に対し、root-seeded traces の終端を torus label として停止させる有限追跡の試算を行った。独立の根からの追跡だけでは、相互に整合しない可能性のある複数の経路が残るため、全配置不存在の証明として採用しなかった。対向 residual split の補長区間では二短縮枝の終端はともに内部 torus sites となる。この後の曲線形状の全分類ではなく、全根の有限追跡と両終端の同時包含・物理資源を結び付ける必要がある。残る pure-tip (3,5) の二種類も正の side lengths を持ち得るので、今回の外周 label contradiction の形式をそのまま再使用してはならない。

全4-piece Jordan witness の不存在には、既存の同数多角形化可能クラスに多角形4-piece witness が存在しないことも別途示す必要がある。残る非多角形化型を排除するだけなら閾値同値性に十分であるが、その排除も今回未完成。新規最小値を主張しない。

§4.4 の厳密有理区間比較、§5.6 の独立厳密有限検査を実行した。新結果は上記の紙上証明と検査による。Lean形式化、新規4-piece構成の完全探索、独立査読は行っていない。本ファイルだけを既存独立研究ブランチに追加する。他の研究ブランチ、形式化ブランチ、Context は変更しない。
