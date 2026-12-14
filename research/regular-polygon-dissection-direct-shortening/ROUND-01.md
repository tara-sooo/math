# 正多角形の最小分割合同 — 独立直接証明・証明経路短縮 Round 01

2026-12-14 JST。等面積正多角形、非退化閉 Jordan 円板による厳密閉被覆、内部の対ごとの素性、個別の平面等長変換（鏡映可）。Jordan 境界の整長性、面積零、接線、有限回転角、全境界の有限同期を仮定しない。

## 0. 結果と射程

本ラウンドの新経路は、未解決の負 Euler 補曲面を直線化する代わりに、**その外側の円板補曲面の実在端点木から、親への包含と実在直線帰還の交差矛盾を導く**ことである。

完成した部分定理：

- **PRIMITIVE-DISK-ANGLE**：一つの長辺親 tip、二つの短辺親 tips、一つの長辺親 flat を持つ円板補曲面（角度 π−2π/g, π−π/g の親）では、長辺親 tip は絶対に真の分岐根になれない。短辺親 tip が真の根なら、長辺親 tip の二本の記録直線 germ は、他の分岐を経ずにその短辺親 tip に到達する。その根の内向き継ぎ目角と保証される直線長を決定できる。
- **ADJACENT-SHORT-RAY**：余剰2の (g,2g) 族の primitive disk に属する二つの短辺親分岐 tip が一つの非 cross 短辺の両端にあり、対応する二つの長辺親 residual 区間が一定長を超える場合、実在の継ぎ目が横断するため不存在。全 g 偶数 ≥4 に適用する。未記録弧の形状・運動・面積には依存しない。
- **O6-BASE-ROOT**：(4,8) の W=6 tip-free torus 残存型では、圧縮 W=4 型から引き継ぐ四つの正方形 flat の少なくとも一つが真の根でなければならない。追加した二分点だけで正方形の全分岐根を担う型は、正方形外周弧の直径だけから完全排除。W=4 tip-bearing torus 型でも少なくとも二つの正方形 base flat が真の根。
- **TP-MIXED-RED**：(3,5) の4ピース証人が一穴トーラスを持ち、両親 tips が同一補曲面に属する場合、torus が tip-bearing の型、および tip-free torus が4 flats を持つ型は不存在。残るのは mixed disk 一つと tip-free 2-flat torus 一つ。圧縮後の長辺親 profile と同順端点対応を決定し、同一 determinant の全個別運動も直接排除する。鏡映混在の残りは未解決。

いずれも特定の実在 Jordan 証人族に対する不存在証明またはその厳密な構造定理であり、架空の有限データの候補を実在証人とみなしていない。一方、(4,8) の全4ピース不存在、新しい4ピース構成、s≤2 一般閾値同値性、C12 の対単位の新規決着は未達。C12 の既存閾値同値性 7/12 と (4,8),(3,6),(4,6) の [4,5] は変わらない。必要条件だけから対の不存在を宣言しない。

## 1. 固定入力と証明境界

以下の紙上定理を前提として利用する（全先行証明の独立再監査ではない）。

- I1/I2: [統合 R01](https://github.com/tara-sooo/math/blob/464c4b7c51f8331cefb03d6ff60ead976fb212fe/research/regular-polygon-dissection-method-integration/ROUND-01.md)、[統合 R02](https://github.com/tara-sooo/math/blob/40b63e60e783561baaaf989e479ccf9580f3d761/research/regular-polygon-dissection-method-integration/ROUND-02.md) §§2–4,7,10,12。DEF+、LOW2-GCD-PROFILE、ODD-STRICT-LOW4。
- Q3/Q4: [同値性 R03](https://github.com/tara-sooo/math/blob/5ac498213e53b94b27ab53289c4eb70764532325/research/regular-polygon-dissection-equivalence/ROUND-03.md) §7.2,7.4 TWO-FLAT-COMPRESS, O4-SINGLE-CIRCUITS, O6-COMPACT-RED、[同値性 R04](https://github.com/tara-sooo/math/blob/5ac498213e53b94b27ab53289c4eb70764532325/research/regular-polygon-dissection-equivalence/ROUND-04.md) §3.1 ENDPOINT-DEFICIT。Q4 の TORUS-DICHOTOMY や LOCAL-CONE を新しい直接矛盾の証明には使用しない。
- B1–9: [一般下界固定点](https://github.com/tara-sooo/math/tree/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds)。B1 §§1.1–1.4 の有限物理グラフ、外周帰還、ANGLE/EULER、B2 §1 SQARC、B6 §1 五ピース上界、§5 OCTARC。
- T5: [一般理論 R05](https://github.com/tara-sooo/math/blob/f38a5fa05cf49110997a1d8f084502750e80b929/research/regular-polygon-dissection-theory/ROUND-05.md) の実在 endpoint graph / GAP / LOW-POLY。C4: [既存4ピース分類証明](https://github.com/tara-sooo/math/blob/dd41af06f2272c5a594d47b7d56f4ff2092e84be/research/regular-polygon-four-piece-classification/PROOF.md) §3 の D immersion と境界回路の端点使用回数。
- [構成 R01](https://github.com/tara-sooo/math/blob/2f7c7e546cf7ef506cc49b1693ab7b5e91772cb3/research/regular-polygon-dissection-constructions/ROUND-01.md) §§2,3,5、[構成 R03](https://github.com/tara-sooo/math/blob/2f7c7e546cf7ef506cc49b1693ab7b5e91772cb3/research/regular-polygon-dissection-constructions/ROUND-03.md)。5ピース上界確認、有限運動候補の部分排除と無制限不存在の区別。
- [デュードニー直接短縮 R01–04](https://github.com/tara-sooo/math/tree/9b6065aff58854e13cf928b84afca556cf1d1ceb/research/dudeney-curved/direct-shortening)、[COMPRESSED-PROOF](https://github.com/tara-sooo/math/blob/6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f/research/dudeney-curved/enumeration-free-independent/COMPRESSED-PROOF.md)。有限外周帰還と全同期を分離する方針、有限外周 Hermitian 形式との比較。
- 負対照：[一般同値性 R07](https://github.com/tara-sooo/math/blob/1255db9df8f8c5f0f6aede086ed75a6dce41b1ea/research/curved-polygonal-dissection-equivalence/ROUND-07.md)、[凸同値性 R06](https://github.com/tara-sooo/math/blob/a77a58144f6c51177118a4e696cad74f1e85d120/research/convex-polygon-dissection-equivalence/ROUND-06.md)。

他の指定固定点、外部 E の既存取り込みは I1/I2 を介して参照する。全 round の再精読や外部文献の追加網羅調査は行っていない。

記号：g=gcd(m,n), A(j)=gcd(j−2,4), H=max(g,A(m)+A(n)), B=m+n+6−H, s=4k−B。tip は親の真の頂点、flat は refined 外周区間端点のうち真の頂点でない点。root は物理的に二個以上の real owners が接する外周点であり、added flat（単一 owner の外周上に追加された切断点）と区別する。N は外周帯近傍、P はその補曲面。r,v,w は P の両親 tip 数と refined flat 数、p,q は両 placement の物理資源。cross は異なる親間の実在帰還、same-cap は同一親に帰還する pair。

## 2. 円板補曲面の局所輸送：トーラスを問わない有限木原理

### 2.1 DISK-TREE

P が円板で、少なくとも一つの外周 endpoint circuit を持つとする。以下は Q4 §3.1 と C4 §3 の直接系だが、新規の角度証明に必要なインターフェースを明記する。

D は実在外周帰還端点の物理グラフ。頂点は placement と物理点、辺は固有 owner の端点 occurrence の合同移動。D の各辺が一回または二回境界回路に現れ、各連結成分が少なくとも一つの境界回路を含む。P は一境界なので D は連結。ENDPOINT-DEFICIT は

    Δ+R_off = −2χ(P)+2c_D−2b_D = −2b_D.

三つの量は非負だから b_D=Δ=R_off=0。D は木、各 D 頂点の real owner occurrences は全て D に存在し、内部の真の物理分岐は D 上に尽くされる。さらに唯一の境界閉歩道は木の各辺を偶数回使用しなければならず、高々二回という incidence 上界から各辺ちょうど二回。従って各 recorded occurrence は owner 円周上の両側 germ とも記録されている。D 上の各 real owner の両側境界 germ は局所的に実在直線である。他の補曲面の未記録弧については何も結論しない。

ここから D 頂点の degree は real owner 数そのもの。外周の degree 1 は非根、degree 2 は二 owner の根。内点の degree 2 は通常切替、degree 3 は三叉。各 owner wedge の角はこの局所直線 germ のみから定義され、内点では角の和が 2π、外周では親角（flat なら π）。鏡映も角の大きさを保存する。

### 2.2 PATH-ANGLE（実在端点木の角度輸送）

D の道が、端点を除いて通常の degree 2 内点のみを通るとする。開始時 owner の局所角を θ とすれば、終端の到着 owner の角は

    θ                 (開始・終端が異 placement),
    2π−θ              (開始・終端が同 placement).

理由：各 D 辺は実在等長変換なので角を保存し、各通常内点切替は角 θ を 2π−θ に換える。D は二 placement の二部グラフだから、辺数が奇数/偶数なら切替回数は偶数/奇数。内部の分岐や外周根に出会ったところでこの公式を一旦止める。

開始時の二本の外周 recorded germs は、この道が通常内点を通る限り二本とも同時に輸送できる。実在帰還区間の開部分は特異点を通らないため、各区間長全体の直線が各中間 placement に存在する。終端が根なら、到着 owner の二 germ のうち外周 germ はそこで実在帰還を終え、他方が内部継ぎ目 germ となる。途中の二本の長さを足したり、別の帰還語にまとめたりしない。特に圧縮で消した分点を越える長さを無条件に輸送することはしない。

## 3. 余剰2の (g,2g) 全族：円板側からの角度矛盾

### 3.1 設定

g 偶数 ≥4、m=g,n=2g,k=g/2+2。H=g,B=2g+6,s=2。短辺親 P_(2g) の辺を1とすると長辺親 P_g の辺長 L は

    L² = 2 cot(π/(2g))/cot(π/g) = 2(1+sec(π/g)) > 4.

親 tip 角を A=π−2π/g, C=π−π/g とする。この節の A は角であり §1 の算術 A(j) と別。0<A<C<π、C−A=π/g。

I2 LOW2-GCD-PROFILE により、閾値同値性が残る型には唯一の orientable one-holed torus とそれ以外の disks があり、各 tip-bearing complement は (1 long tip,2 short tips,1 long flat)。tip-bearing torus なら W=g、tip-free torus なら W=g+2（2追加 flats は torus のみ）。基礎 profile は全 g 本の長辺が長さ1の cross と L−1 の same-cap residual に分かれ、各 residual は別の長辺の residual と tip-flat / flat-tip matching。短辺側の cross は whole sides。

各 tip-bearing disk は V=4,χ=1,balanced tip fractions。ANGLE より p=q、EULER より p+q=2。すなわち各 placement の物理資源はちょうど1。その1は外周の二 owner 根一つ、または内点の三叉一つに尽きる。以下は torus の角度・局所群・非孤立 material を一切使わない。

基礎 profile の長辺 flat は一つの cross endpoint flag と一つの same-cap flag を持つ。各 primitive circuit にはちょうど二つの cross endpoint links があり、長辺 tip と flat が同じ circuit の長辺側二頂点であるから、長辺 tip にも cross flag が一つずつ存在する。短辺側の二つの tips もそれぞれ cross flag を一つずつ持つ（両 flag が一頂点にあれば残り一頂点が別回路に分離する）。従って長辺側では各辺の単位区間が全て同じ巡回順、短辺側では cross/noncross whole sides が交互となる。W=g+2 ではこの記述は圧縮後のもの。実在 tip に接する区間の方向・cross flag は対応分割前後で同じだが、長さは短縮され得る。

### 3.2 PRIMITIVE-DISK-ANGLE

**定理.** 上記 primitive disk の長辺 tip は真の根ではない。また短辺 tip の一方が真の根なら、長辺 tip からの D の道は、最初の根または内点分岐として必ずその短辺 tip に到達し、到着角は A。

証明。まず長辺 tip が真の根と仮定する。この placement の資源1を使い切るため、長辺 flat は added flat（degree 1）、長辺側の内点分岐はない。

短辺側の資源が外周根なら、それは短辺 tip の一つ。D は内点分岐のない一本の道である。長辺 flat の葉から最初の根まで進むと、最初の根がどちらの親にあっても PATH-ANGLE の到着角は π。根の親角は A または C であり、π より小さい。矛盾。

短辺側の資源が内点三叉なら、二つの短辺 tips は葉。D は三叉木で、三つの葉は長辺 flat（π）と短辺 tips（C,C）。長辺 tip 根は三本の枝のいずれかに位置する。

- 根が長辺 flat の枝にある：短辺の二葉から三叉への到着角がともに 2π−C>π、角の総和が2πを超える。
- 根が短辺 tip の一方の枝にある：他方の短辺 tip から三叉への到着角は2π−C>π、長辺 flat の葉からはπ。やはり2πを超える。

よって長辺 tip は根でない。

次に短辺 tip 一つが根であるとする。短辺側資源1は使い切る。長辺側に残る選択は長辺 flat 根か、長辺 placement の内点三叉。

長辺 flat が根なら D は道で、葉は長辺 tip と他方の短辺 tip。長辺 tip から最初に長辺 flat 根に着くなら到着角2π−A>πとなり不可能。従って短辺 tip 根に先に着き、到着角は A。

長辺側に三叉があるなら D は三叉木で、葉は長辺 tip A、長辺 flat π、非根の短辺 tip C。短辺根が flat の枝にあるとすると、他の二枝から三叉への角の和が (2π−A)+C>2π。短辺根が非根短辺 tip の枝にあると、他の二枝から (2π−A)+π>2π。いずれも不可能。従って短辺根は長辺 tip の枝にあり、長辺 tip から最初にそこへ着き、到着角 A。以上。□

**直線長の帰結.** その短辺根は長辺 tip の cross endpoint partner である。長辺 tip の二 germ の一方は cross（短辺外周で終了）、他方は same-cap residual（その根では内向き継ぎ目）。PATH-ANGLE により後者の実在区間長 d 全体がその短辺根からの直線として存在する。到着 sector が A、残り sector が C−A=π/g。従って内向き継ぎ目は短辺根の非 cross 側の辺と内側で π/g をなす。

W=g なら d=L−1。W=g+2 でも対応分割がこの residual 区間を切っていなければ d=L−1。切ったときは根に対応する実在 subinterval の長さ d だけを保証する。

### 3.3 ADJACENT-SHORT-RAY

**定理.** 一つの非 cross 短辺（基礎 profile の長さ1の辺）の両端が、primitive disk に属する真の根であるとする。両端の §3.2 で得た実在 residual 長を d_1,d_2 とする。

    min(d_1,d_2) > 1/(2 cos(π/g))

ならこの Jordan 証人は不存在。

証明。短辺を座標 (0,0) から (1,0)、親の内側を y>0 と取る。二つの根から内側へ出る直線 germ の方向は (cos(π/g),sin(π/g)) と (−cos(π/g),sin(π/g))。両直線はそれぞれ根から距離 1/(2cos(π/g)) の点で横断する。仮定から両点は実在 recorded seam の開区間の内部である。互いに異なる方向の二継ぎ目がそこで横断するなら物理分岐が存在する。しかし実在外周帰還の開区間は物理分岐を含まない。二つの owner 間の同一継ぎ目である場合も局所直線同士の横断は同一 germ ではない。矛盾。□

特に g≥4 では L−1>1、1/(2cos(π/g))≤1/√2<1。従って W=g ではこの根配置を一律排除し、W=g+2 では二本とも無分割 residual の場合を一律排除する。短辺側の extra flat の存在だけではこの交差障害を避けられない。証明は短辺全体の一回の合同輸送を要求しない。

### 3.4 根の予算

tip-free torus なら全長辺 tips が disks に属し、すべて unsplit。tip-bearing torus なら長辺 tip の split は torus の一個に限定される。どちらの場合も長辺側には真の根が少なくとも二つ必要。そうでなければ親の外周円から高々一つの根を除いた連結な開弧全体を一 owner が占める。閉性からその owner は親外周全体を含む。親に含まれる Jordan 円板が親外周全体を含むなら親に等しい（その補集合の連結性と親外周による分離）。他の非退化 pieces と矛盾。

従って少なくとも一つの長辺 open root が必須。W=g のすべての open root は base flats。W=g+2 の場合は追加 flats と区別する。これは最小性の仮定を要しない。

## 4. 正方形―正八角形

### 4.1 既存上界の確認

B6 §1 の厳密構成を確認。a=sqrt(2(1+sqrt2)), b=1+sqrt2 と置く。正方形 S=[−a/2,a/2]²、C=(−a/2,a/2), T=(1/2,a/2), R=90°回転、L_0=RT, v=(1,a)/b, q=v/√2, q'=Rq。中央正方形 Q=conv(q,q',−q,−q') と P=polygon(C,T,q,q',L_0) および R P,R² P,R³ P を用いる。Q は辺長1。外側四片の合同移動は J(z)=−z+(1/2−a/2,1/2+a/2) と R による共役、Q の運動は (1,1)/√2 を v に送る回転の逆。B6 の座標による両配置の閉被覆・内部素性・合同の確認を上界として利用する。従って 4≤d_J≤d_poly≤5。新しい5ピース構成とは数えない。

### 4.2 O6-BASE-ROOT：追加二分点だけで親を切ることはできない

短辺親 O の外接円直径は D_O=sqrt(4+2sqrt2)、D_O²−a²=2。SQARC：正方形の連続二根間の閉外周弧には高々二 tips。理由は三つの正方形頂点を含めば対角距離 a√2>D_O となるため。この弧を含む owner の像は O に入れない。根数を j、split tips 数を t_S、真の open roots 数を f_S とすると、各根を両隣の弧で数えて

    4+t_S ≤ 2j = 2(t_S+f_S).

W=4 tip-bearing torus では t_S≤1 (§3.2) なので f_S≥2。全 flats は base flats。W=6 tip-free torus では t_S=0 なので f_S≥2。

ここで一般の二根弧に対する次の包含補題を使う。正方形にちょうど二根、両方が辺の開部分にあり、split tips が無ければ、SQARC から根は対辺上でなければならない（各閉弧がちょうど二 tips）。正方形を [0,a]² とし根を (x,0),(y,a) とする。左右二つの弧をそれぞれ一 owner が含む。これらは長さ a の縦辺と水平の部分辺を持つ。その水平腕の長さは x,y,a−x,a−y。各腕の外側端から反対の縦辺端までの距離は sqrt(a²+arm²)。O の直径以下でなければならないから

    x,y,a−x,a−y ≤ √2,
    |x−y| ≤ 2√2−a < 1.                    (OPPOSITE-ROOT-OFFSET)

後者は max(x,y)+max(a−x,a−y)=a+|x−y| から従う。

**定理.** W=6 tip-free torus 残存型では、W=4 圧縮後の四つの正方形 flats の少なくとも一つが実在の真の根。

証明。四つとも added flats と仮定。§3.2 により正方形 tips は全て unsplit。f_S≥2 だから追加した二つの flats が両方正方形上にあり、両方が真の根で、他の根はない。追加二分点のある pair は正方形同士の residual pair（基礎 profile の他の square-square pair は存在しない）。二根は対辺上。Q3 O4-SINGLE-CIRCUITS の巡回順と reverse matching により、単位 cross 区間を各辺の巡回方向の最初に置ける（必要なら全巡回方向を反転）。下辺を左から右、上辺を右から左に巡回する。下辺の根 x と上辺の巡回座標 u はともに (1,a) 内であり、対応分割なので x+u=1+a。従って上辺根の物理横座標 y=a−u=x−1。ゆえに |x−y|=1。OPPOSITE-ROOT-OFFSET に反する。□

この証明は torus に存在する material ports の場所や core の affine holonomy に依存しない。W=6 の圧縮はここで outer lengths と端点対応だけに使用し、真の根を実際に除去した証人の存在を仮定しない。

さらに任意の (4,8) で正方形根が上記二根型なら offset の大きい全配置が直接不可能。W=6 の extra flat が正方形側に一つ以下なら f_S≥2 から少なくとも一つの base root、両方が八角形側なら少なくとも二つの base roots。

### 4.3 八角形側の直接帰結

B6 OCTARC では閉 root-to-root 弧に高々4 tips。八角形 split tips を t_O、open roots を f_O とすれば 8+t_O≤4(t_O+f_O)。W=4 では f_O=0 なので t_O≥3、W=6 でも extra flat が正方形側だけなら同じ。W=4 torus 自身の二 tips だけではこの三根を担えず、少なくとも一つの八角形 split tip は §3.2 の disk に属する。W=6 tip-free なら全八角形 tips は disks に属し、各 disk に高々一つの split tip。f_O=0,1,2 のとき t_O の下限はそれぞれ3,2,0。

従って W=4/W=6 の全根配置から、disk に属する短辺根二つが同じ noncross octagon side の両端にあり、§3.3 の長さ条件を満たすものを一括削除できる。W=4 では例外となる短い residual はない。W=6 では residual pair に追加分点を置いた場合に限って長さを実在 subinterval に戻す。この排除は符号混在を許す。

しかしこれらの root/angle 条件だけで全配置が尽くされる証明はない。とくに W=4 で torus tip roots が残る型、W=6 で base roots が存在し短辺根同士が隣り合わない型や residual の短い型を一律排除したとは言えない。

## 5. 正三角形―正五角形：混合 tips の余剰4を直接縮約

### 5.1 資源と長辺 root の下限

(3,5), k=4, g=1,H=2,B=12,s=4。I2 ODD-STRICT-LOW4 により閾値同値性の未処理型は唯一の orientable one-holed torus（χ=−1）を持ち、他は非負 Euler。ANGLE の 2r/3−2v/5∈Z より、三角形 tips は全て一補曲面、五角形 tips も全て一補曲面に属する。以下、両方が同じ補曲面に属する mixed case のみを扱う。

T を disks 数、t,u を I2 の mixed disks 数、odd pure disks 数とする。F2=2 なので DEF+ を足し合わせると

    6=(2−2T+t+u)+2+(W−t−u),
    W=2+2T.

五角形辺長1に対し三角形辺長 L_T は

    L_T²=5 cot(π/5)/√3,
    L_T⁴=(25+10√5)/3<16.

また五角形直径 φ=(1+√5)/2 に対し L_T>φ>1。例えば cot(π/5)>1, √3<7/4, √5<7/3 から L_T²>20/7>8/3>φ²。よって三角形の full side を一 owner が含むことは不可能。各三角形辺の開部分に少なくとも一つの真の root が存在し、W_T≥3。頂点根だけでは full side の単一 owner 所属を避けられない。

tip-free disk はない。mixed tip-bearing complement が torus または他の nondisk なら T=0,W=2 となり矛盾。従って mixed disk が唯一の tip-bearing complement、T=1,t=1,u=0,W=4,F3=3。tip-free nondisk 一つにつき I2 §2.1 の R' 資源が少なくとも2必要。既に torus が一つあるため、他の tip-free nondisk は存在できない。従って補曲面は mixed disk と tip-free torus の二つだけ、各一境界なので X の連結性から N も連結（cross pair が存在）。torus の flats 数は正の偶数で2または4。

### 5.2 4-flat torus の直接排除

w(torus)=4 と仮定。全 tips は disk、全 flats は torus。

五角形 flats が零なら三角形各辺は少なくとも一度分割され、どの三角形区間も両端を tips とするものはない。五角形 whole side へ cross すれば三角形 flat が五角形 tip に endpoint matching され、異なる補曲面を同一視する矛盾。cross が存在するから五角形 flat は一つ、三角形は各辺ちょうど一 flat。

この場合 cross 可能なのは五角形の唯一の split side の二 proper intervals のみ。どちらか一方が cross なら他方も必ず cross（長さ<1 であり、相手の proper interval は既使用、whole sides とも一致しない）。その二長さを x,1−x とする。三角形の同じ辺の二つの proper intervals が cross なら L_T=1 となり不可能。従って異なる二辺に cross が一つずつあり、残余長は L_T−x と L_T−(1−x)。第三辺の二 interval と合わせて four same-cap occurrences。

残余二つが各々第三辺の interval と pair すると 2L_T−1=L_T となる。従って残余同士が pair、第三辺の二 interval は自己の辺で pair するしかない。その endpoint matching は tip-to-tip,flat-to-flat でなければならない（両者は別 complement）。従って第三辺の flat に singleton endpoint circuit が生じる。四つの flats を一つの境界回路に含む torus という仮定に反する。□

### 5.3 2-flat torus の有限外周縮約

w(torus)=2 が残る。この二分点を Q3 TWO-FLAT-COMPRESS で消すと、disk の全 tips と二つの flats の circuit は保存され、W'=2、N の cross も保存される。あくまで pair データの圧縮であって、圧縮した実在 dissection を主張しない。

圧縮後の triangle flats が0なら全 triangle sides は長さ L_T>1 なので cross 不能。1なら五角形側にも1 flat、唯一の split long side の両 proper intervals が cross しなければならない（whole long sides は相互 pair のみ、split long side で cross 一つの残りは相手がない）。両方が whole short sides なら L_T=2、proper short interval を使えばもう一方の proper short interval も使わざるを得ず L_T=1。いずれも不可能。従って W'_T=2,W'_P=0。

2 flats が異なる triangle sides 上なら残りの一 full side の相手がない。よって同じ辺に二つの分点、他の二 full sides は相互 pair。split side の三つの proper intervals は cross の個数が奇数（残りが same-cap pair）。3 cross なら L_T=3、従って cross は一つ、長さ1。残り二つは同じ full side 内の same-cap pair、各長さ (L_T−1)/2。

元の実在三角形の各辺には真の open root が必要である。圧縮後に分割されていない二 full sides に追加した二つの flats を戻さねばならないから、torus の二分点は必ずこの full-side pair の内部にあり、両方とも真の roots。cross および split side の residual pair は圧縮で変更されていない。

さらに endpoint circuit 条件から両 same-cap pairs の順序が決まる。三角形 tips を A_0,B_0,C_0 とし full sides を A_0B_0,B_0C_0、split side を C_0A_0（中間 flats F,G）とする。full sides が逆順 matching なら共有 tip B_0 が singleton circuit となり、全 tips を含む一 disk circuit に矛盾。従って同順 matching（A_0↔B_0, B_0↔C_0 の links）。

split side の cross unit 区間が中央 F G の場合、残り二 interval の逆順 matching は C_0↔A_0 と F↔G の links を生む。A_0,B_0,C_0 は独立閉回路となり disk の circuit から分離。cross 区間が先頭または末尾なら残り二 interval は隣接し、逆順 matching は共有 flat の singleton circuit を生む。ゆえに残余 pair も同順 matching。

**直接帰結.** 実在 split side residual pair の same-cap affine return は方向を保存する線上の非零移動であり、親の inward side を outward side へ写す。従って determinant −1 の滑り反射である（I2 §12.2 の cap parity。same-cap return は偶数 owner steps）。全 owner motions の determinant が同一なら任意の same-cap return の determinant は +1 なので矛盾。

以上、(3,5) の mixed-tip torus case は、混合 determinant かつ §5.3 の固定外周 profile に限られる。これは torus の有限同期を証明した結果ではなく、指定 subfamilies の直接不存在。pure-tip 二補曲面に分かれる型も、(4,5) の全未処理型も、本節では排除していない。

## 6. 最小値同値性の証明義務と今回の差分

### 6.1 閾値同値性と不存在

K=ceil(B/4)。d_poly≤K の一つの構成、または d_J>K の直接証明があれば K での閾値同値性は成立する。どちらも元の Jordan witness を直線化する定理を必要としない。(4,8) では K=4、上界5が厳密に既知なので、4-piece polygonal witness の構成一つ、または全4-piece Jordan witnesses の排除により d_J=d_poly の決着となる。

今回、残存 torus の存在を許したまま §3.2,3.3,4.2,5.2 の矛盾を得た。これらの証人族では、従来必要だった D-on/off の個別検討、円弧交換の位相指数、torsion、円弧中心の可搬性、全内周の多角形化はすべて証明義務から取り除ける。これは単に torus の別の必要条件を計算したのではなく、局所の直線・親包含だけで実在証人を排除するもの。有限外周帰還と盤面の有限物理分岐資源は引き続き必要。

同時に、I2 の既に多角形化できる部分に対して4-piece polygonal witness 自体の不存在はまだ別問題である。今回の証明はそれを全て解いたわけではない。残存 torus 型だけを排除できても、得るのは閾値同値性であり、4-piece polygonal nonexistence まで示して初めて5が確定する。

### 6.2 直接法の残余命題

- 余剰2 (g,2g) 族：LOW2-GCD-PROFILE に加え、全 primitive disks の長辺 tip は unsplit、短辺 split tip は所定の長辺 tip の最初の到着根、ADJACENT-SHORT-RAY を満たし、長辺親に最低二真根を持つ配置について、実在 Jordan 証人の不存在、または別の同数 polygonal witness の構成を示す。torus の全同期は残余命題に含めない。一般の s=2, H=g の primitive 比が (1,2) 以外の場合には §3 の二資源円板木がそのまま成り立たない。
- (4,8)：上に加え W=4 で base square roots≥2、W=6 で base square roots≥1、W=6 の二根型では OPPOSITE-ROOT-OFFSET を課す。残る W=4/W=6 の実在配置と4-piece polygonal witness の存在性が未決。外周形式の成立だけでは幾何実現を主張しない。
- (3,5)：pure-tip 二群型、または §5.3 の mixed determinant profile を持つ mixed disk + 2-flat torus の不存在/別証人構成。両型以外に負 Euler torus の全境界を同期する義務は新たに設けない。
- (3,6),(4,6)：構成 R01 の5-piece 上界を確認した。I1 §6 の既存外部証明移植は第四 owner のため止まる。新しい全4-piece Jordan 排除または4-piece構成は得ていない。(4,5) も今回対単位の進展なし。

### 6.3 別の全体経路と負対照

一般単純多角形では一般同値性 R07 に3対4の無制限最小値反例があり、凸多角形でも凸同値性 R06 の5対6の厳密反例がある。従って「最小証人なら全ての曲線切断を連結性を保って簡約できる」「凸親なら運動を変えた同数再構成が可能」という形の無条件原理を採用しない。固定運動での不可能性と無制限 minimum gap を混同しない。

正多角形に特有の役割は §3 の tip 角の厳密な差 C−A=π/g、等面積による residual length L−1>1、外周資源飽和による disk の p=q=1 の同時成立にある。凸性単独からは導けない。§4 の直径差 D_O²−a²=2 も正方形・正八角形の特定関係。

既存の finite exterior Hermitian 面積形式についても、B6 §5.5 の W=2 での小次元・共役符号障害を W=4/6 にそのまま拡張できる根拠は得られなかった。負 Euler 成分がある場合の kernel radical の追加仮定を置いて矛盾とすることはしない。固定運動を保存しない再構成、正多角形固有の反例、全 k の極小性原理についても完成定理なし。

## 7. 確定状態・検証

| 対 | 既存範囲/状態 | 本ラウンドの証明済み差分 |
|---|---|---|
| (4,8) | 4≤d_J≤d_poly≤5 | disk 長辺 tip unsplit、短辺根の直線輸送・交差不存在、W=6 全 base flat 非根型の不存在 |
| (3,5) | 4-piece 閾値未解決 | mixed tip-bearing torus、mixed disk+4-flat torus、mixed tip 群かつ同一 determinant の torus を直接排除 |
| (3,6),(4,6) | 4≤d_J≤d_poly≤5 | 上界の既存厳密構成を確認。新規数値結果なし |
| (4,5) | 4-piece 閾値未解決 | 変更なし |
| 他の C12 | 閾値同値性の既存7対 | 変更なし |

本稿の新証明は有限物理 D 木、角度加法、実在外周帰還の直線長、親直径、DEF+ および有限 endpoint circuit の論理だけで記した。任意 Jordan 弧の面積・周長・接線を使わず、torus 内部の境界の有限同期は新規定理の前提でない。数値探索や未実行の列挙を不存在証明としていない。第三者査読、Lean 形式化、全既存証明の再検証、新しい4-piece polygonal witness の計算探索は実施していない。今回の直接部分定理の成立と、未達の最終目標を明確に分離する。

独立ブランチは main の固定 commit 10c4e7ac86a561cc9d2b330f5eb8f54b86959979 から作成する。既存研究ブランチ・形式化ブランチ・外部 repository・Context の内容は変更しない。
