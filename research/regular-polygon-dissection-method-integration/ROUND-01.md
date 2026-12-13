# 正多角形の最小分割合同 — 外部証明手法との統合研究 Round 01

2026-12-14 JST。紙上数学研究。Jordan 円板・厳密閉被覆・内部素・個別等長変換（鏡映可）を一貫して使用する。境界の整長性・面積零・有限回転角を仮定しない。以下の新定理は固定入力の有限物理グラフ・外周帰還・角度 Euler ledger を前提とする。Lean による新定理の形式検証、第三者査読、全既存ラウンドの再監査は行っていない。

## 0. 本ラウンドの結論

**J-ROW / J-BOUND / J-EQUALITY.** 外部論文 Thm. 1.2 の一般下界と厳密 gcd 分枝の等号剛性を、すべての内部境界を有限線分化することなく任意 Jordan 円板モデルへ拡張する。具体的に A(j)=gcd(j−2,4), H=max(gcd(m,n), A(m)+A(n)) とおくと、

    4 d_J(P_m,P_n) ≥ m+n+6−H  (m≠n).

H>gcd(m,n) で等号なら、両親の tip を含む補曲面は存在せず、両 cap 間の外周帰還も存在しない。物理的境界 owner-change 数 C_m,C_n は

    2 C_m ≤ m−A(m),   2 C_n ≤ n−A(n).

この場合の局所欠損は整数で、全補曲面を通じてちょうど一つの単位欠損となる。外部論文の vertex graph 自体を Jordan 境界に持ち込むのではなく、有限外周 row graph と owner-cylinder 補曲面を組み合わせるのが鍵である。

**J-STRICT-GCD / J-LOW-SLACK (§8).** H>g なら J-BOUND の等号自体が不可能で、4d_J≥m+n+7−H。任意の H で 4k−m−n−4+H≤3 の Jordan 証人は負 Euler 補曲面を持たず、LOW-POLY により同数・同運動で多角形化できる。

**ANCHOR-AREA.** すべての局所補曲面の affine holonomy がそれぞれ固定点を持つなら、辺長比は全実在 owner motion の線形部と親の辺方向が生成する実係数体に属す。曲線弧には面積や接線を付与せず、局所中心を用いた端点差の線形評価を使う。この条件は正方形―正八角形の残存コンパクトトーラス型で成立する。B R02 DFA_ext の common-fixed-point 分枝の別証明であり、新定理とは数えない。§9 の PHASE-RANK-ONE は鏡映を含め無理回転の位相の有理階数がちょうど一、正方形―正八角形では生成位相が代数的・非根の unity でなければならないことを示す。

新しい一般定理は得られたが、トーラス二型の完全排除、LOCAL-CONE の無条件化、C12 の4ピース存在判定は未完。§6 の連立資源条件は今後の有限候補削減に使える。外部論文の3ピース排除そのものの一般 Jordan 化はここでは主張しない。

## 1. 固定入力・用語

外部 E = [kanicoro0/regular-polygon-dissection, db791691dcbcafdbe956aa5180030a7655a14638](https://github.com/kanicoro0/regular-polygon-dissection/tree/db791691dcbcafdbe956aa5180030a7655a14638/research/regular-polygons/paper)。参照した原稿は graphs.tex, rows.tex, area.tex, bound.tex, triangle-hexagon.tex, directions.tex, square-hexagon.tex, triangle-square.tex, boundaries.tex, Statements.lean, correspondence.md。以下の E の番号は correspondence.md の対応に従う。Lean の宣言名はその対応表の索引であり、新たな Lean 証明を実行したという意味ではない。E Thm.1.1 (three), Thm.1.2 (many), Eq.1.2 (square) のモデルは SimplePolygon、Thm.1.1 の拡張は InteriorConnectedPolygon、Thm.1.3 は SegmentCover を仮定する。任意 Jordan はその射程外。

内部固定入力：
- [B: bounds R01–09, cc67fc2ec9411ba628c603bdaa72fcf87f6041da](https://github.com/tara-sooo/math/tree/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds)、特に R01 §§1–7（有限物理グラフ、有限外周帰還、角度 Euler ledger、GEN/DIAM/SQUARE、DFA）、R09 の CIRANGLE。
- [T: theory R01–08, f38a5fa05cf49110997a1d8f084502750e80b929](https://github.com/tara-sooo/math/tree/f38a5fa05cf49110997a1d8f084502750e80b929/research/regular-polygon-dissection-theory)、特に R05 GAP、MACRO。
- [Q: regular equivalence R04, 5ac498213e53b94b27ab53289c4eb70764532325](https://github.com/tara-sooo/math/blob/5ac498213e53b94b27ab53289c4eb70764532325/research/regular-polygon-dissection-equivalence/ROUND-04.md)、TWO-PORT, ENDPOINT-DEFICIT, TORUS-DICHOTOMY, EXTERIOR-PORT-PAIR, LOCAL-CONE。
- [Q R01–03, a9b69ea53f8df30fbd0506c7ae7b44f02c3bad12](https://github.com/tara-sooo/math/tree/a9b69ea53f8df30fbd0506c7ae7b44f02c3bad12/research/regular-polygon-dissection-equivalence)、特に R02 OCTB, R03 §7–8。
- [独立分類 R01–02, 76eeb30042e5350bd4fd1e60cf5b92a0e7fc2f1b](https://github.com/tara-sooo/math/tree/76eeb30042e5350bd4fd1e60cf5b92a0e7fc2f1b/research/regular-polygon-dissection-independent)、[既存4ピース証明, dd41af06f2272c5a594d47b7d56f4ff2092e84be](https://github.com/tara-sooo/math/tree/dd41af06f2272c5a594d47b7d56f4ff2092e84be/research/regular-polygon-four-piece-classification)。
- [一般同値性 R01–12, 1255db9df8f8c5f0f6aede086ed75a6dce41b1ea](https://github.com/tara-sooo/math/tree/1255db9df8f8c5f0f6aede086ed75a6dce41b1ea/research/curved-polygonal-dissection-equivalence)、[凸同値性 R01–06, a77a58144f6c51177118a4e696cad74f1e85d120](https://github.com/tara-sooo/math/tree/a77a58144f6c51177118a4e696cad74f1e85d120/research/convex-polygon-dissection-equivalence)。最後の二系列や独立分類の全補題を再精読したとは主張しない。本稿の正の結果の直接依存は B R01, T R05, Q R02–04 と E の上記補題である。

新ブランチの基点は Q R04 の固定コミットとした。既存系列の進捗を上書きしない。

記号：k=実在 owner 数、m,n=親の辺数、L,M=親の辺長、X=閉 owner-cylinder surface、N=有限外周帰還帯と cap の近傍、P=補曲面。q:X→Γ は二つの placement 頂点と k 本の owner edge を持つ graph への写像。各 P に対し r,s=両親の tips 数、w(P)=refined exterior flats 数、p,q_P=物理資源（外周 real owners−1、内部 real owners−2 の和）、χ(P)=Euler characteristic。以下 q_P は graph 写像 q とは別。総 refined flats を w と書き、Q の W に相当する。外部論文の算術的 W は混同防止のため H と記す。

## 2. J-ROW：外周だけからの厳密な row graph

### 2.1 有限データと角度 Euler

B R01 §§1.2–1.4 により、各 cap の original tip・物理根・追加 cut の間の正長直線区間は、実在 owner と ordinary matching を通る有限第一帰還で、固定点のない対に組まれる。端点を含め帰還等長写像が延長される。これは曲線境界全体の同期ではない。各補曲面は非空境界を持ち、境界回路は refined exterior vertices を少なくとも一つ含む。tip-free P は χ(P)≤0。次の既存等式を用いる。

    p+2r/m=q_P+2s/n,
    2χ(P)=r+s+w(P)−p−q_P,
    Σ_P p=Σ_P q_P=2(k−1).
    4k=m+n+4+w−2Σ_P χ(P).                  (J0)

特に 2r/m−2s/n∈Z、w(P)≡r−s−2r/m+2s/n mod 2。角度 Euler の角度は host のものであり曲線 piece の角度を定義していない。

### 2.2 row graph の定義

H_ext を有限多重グラフとする。頂点は両 cap の full side（同じ直線上でも別 side）、辺は外周帰還区間の各対。一つの side の区間を外周順序に並べる。各区間の二端点の帰還対応を μ、同一 full side 上の連続区間間の接続を J とする。tip に達する端点は terminal とし J で結ばない。すべての区間符号は +。internal row はそもそも導入しない。

成分 F に対し、ℓ_P,ℓ_Q=両親の side 数、ℓ=ℓ_P+ℓ_Q、a=区間対数、b=a−ℓ+1、q_F=その成分の refined flats 数。各 side の区間数は flats+1 だから

    2a=ℓ+q_F,   q_F=ℓ+2b−2.                  (J1)

μ と J を交互に追うと terminal path または circuit。2x=異なる rim 間の terminal paths 数（偶数性は terminal 数 2ℓ_P,2ℓ_Q から）、y_R,z_R=同じ rim R に戻る odd/even-flat paths 数、c=circuits 数、o=odd-flat circuits 数、ι=両 rim を含むが x=0 のとき1、それ以外0。y=Σy_R,z=Σz_R。

    ℓ_R=x+y_R+z_R,   ℓ=2x+y+z.               (J2)

tip で切った接続を復元すると、ちょうど N の境界回路となる。従って各 path/circuit は一つの補曲面 P に属す。tip を含む disk P は一回路であり、すべてのその tips はその回路にある。外部 E Lem.2.3 の tree trace の必要な帰結を、vertex tree の存在を仮定せず得た。

### 2.3 pin 不等式の移植

E Lem.3.1 (lem:pin; Lean Bands.relative, Bands.test, Bands.signed_gap, Wiring.pinned_bound) をこの graph で証明する。F 内の非空 fixed rows U と、path/circuit の真部分集合 B をとる。U 外の各 row の二 terminal は、両方 B 外か、同一の B 内 path に属すとする。F2^a に次の二つの写像をとる。

- row bits h_i (i∈U で0) を、各 pair edge ij に h_i+h_j として送る。
- B 内の path/circuit bits t_C (B 外0) を、その pair の二端が属する C,D に対し t_C+t_D として送る。

第一写像は F の連結性で単射。第二も kernel なら各 pair の両端の bit が同じで、J を通じて row 内、μ を通じて F 全体で一定となり、B が真部分なので0。内積は row ごとにまとめると interior flat の隣接 incidence が相殺し、terminal 項も U または B の条件で相殺する。よって像は直交し、

    (ℓ−|U|)+|B|≤a,
    2|B|+ℓ≤q_F+2|U|.                         (J-PIN)

等号で B 内の circuit がすべて even、path がすべて odd なら、pair edge 全部に1を入れた vector は第二像に直交する。実際 circuit の μ 通過回数は flats 数、path では flats+1。よって第一像に属し、すべての pair の両 row に反対符号、U 全 rows に正符号を与えられる。各 row の正長区間の和はその rim の side length。符号付き和では全区間対が消える。E Lem.4.1 (lem:scales; Conjugates.separation) により L/M は無理数だから、各 rim の正負 row 数が等しい。特に各 rim の row 数は偶数で、その rim の全 rows を U に固定することはできない。

これは E Lem.3.1 の線形代数を移したものであり、新しい部分は有限外周帰還からこの仮定群を実現できるという接続である。

### 2.4 成分別資源

一 row を pin し全 circuits を B として b≥c。一 rim の全 rows を pin し、その rim の returns と全 circuits を B として b≥c+1−x（linked の場合）。sole rim なら一 return を除いて真部分集合にする。従って b≥c+ι。b=c,o=0 の場合一 row pin で全 rim row 数偶数。b=c+ι,x≤1,o=0 なら、どの rim にも even return が必要（その全 rows を pin すると等号になり、すべて odd returns なら符号矛盾）。これは E Lem.3.2 (lem:rank, Wiring.loops_bound, Wiring.shore_bound) に一致。

d=b−c−ι≥0 と置くと次の二 slack は J1,J2 から厳密に

    q_F−(x+y+2c−o+2ι)=2d+x+z+o−2,
    q_F−(ℓ_Q+y_P+2c−o+ι)=2d+x+ι+z_P+o−2 (ℓ_P>0).

E Prop.3.3 (prop:rows, Wiring.symmetric, Wiring.side_cost) と同じ場合分けで非負。明示すると symmetric 側は x≥2 または d≥1 なら直ちに非負、x=0,d=0 なら z+o が正の偶数、x=1,d=0 なら o≥1 または両 rim に even return があって z≥2。one-sided 側は sole rim なら symmetric、linked なら x+ι≥1、これが1で d=0 のとき o≥1 または z_P≥1。x=0 の場合の parity は q_F≡y+o≡ℓ mod2 から得る（x>0 の crossing の mark parity を仮定しない）。

    q_F≥x+y+ρ+2ι,    ρ= o (o>0), 2 (o=0,c>0), 0 (c=0).   (J-ROWS)

また q_F=x+y なら ι=ρ=0、c=0、J1,J2 より 2b+x+z=2。b=0 なら上の rank 条件で各 rim 偶数、b=1 なら x=z=0 で全 returns が odd。従って odd return を持たない rim の row 数は偶数（E Cor.3.4）。

ここでの q_F は実在物理根の数ではない。追加外周 cut を含む。それでも J0 と厳密に接続できるため、この置換は単なる緩い類似ではない。

## 3. ANCHOR-AREA：曲線残余を消去する係数体障害

### 3.1 定理と証明

実係数体 K⊂R は両親の方向を水平基準で表した単位ベクトル成分、全実在 motion の orthogonal matrix entries、及び親の単位辺長面積の係数を含むとする（正多角形では K0=Q(cos(2π/m),sin(2π/m),cos(2π/n),sin(2π/n)) と motion entries で足りる）。各 P の affine holonomy がそれぞれ共通固定点を持つと仮定する。このとき M/L∈K。

証明。もし M/L∉K なら L,M は K 上一次独立。K-linear φ:R→R を φ(L)=0,φ(M)=1 となるように基底拡張で取る。Φ(x,y)=(φ(x),φ(y))。Φ に連続性も正値性も要求しない。

N の exterior record intervals とその実在 transport は有限で、方向は K の unit vectors を持つ。残る gaps を finite physical graph の site と record endpoints を用いて両 placement で有限個の arc に分ける。必要な有限 refinement は seam ごと・owner ごとに局所的に行えばよく、無限の同時同期は要求しない。各 gap はある P に属す。P の基点で固定点を一つ選び、q-word に沿って各 gap の placement chart へ輸送した点を c とする。経路差は H_P の loop なので c は well-defined。水平 seam glue は identity chart map、owner transport では c も f_i(c) へ運ばれる。これが Q R04 §6.2 の中心輸送と同じ構成である。

piece boundary の oriented subarc p→z に次の代数的値を与える。

    record straight interval: det(Φp, Φz)
    unrecorded gap arc:       det(Φc, Φ(z−p)).

第一式は K 方向の直線上の細分に対して加法的（Φ 後も同一直線上）。第二式は端点差なので任意の細分に対して加法的。同じ gap の anchor は一定。実在 record の集合は普通 seam と owner motion の両方で保存され、seam 両側の値の型は一致する。各 placement で owner 境界を正向きに回って総和を取ると内部 seam は反対向きかつ同じ anchor（gap の場合）を持つため相殺する。残るのは親の projected shoelace double-area。

f_i(x)=A_i x+v_i, ε_i=det A_i に対し、いずれの型でも同じ変換式

    value(f_i arc)=ε_i value(arc)+det(Φv_i,A_i Φ(z−p))

が成り立つ。owner circle 一周では translation correction が telescoping で零。ε_i=−1 のとき向きを反転して比較するので、両 placement の owner の正向き総和は同じ。親の projected double-area は一方0、他方は単位正多角形の正の double-area で矛盾する。□

gap arc の値は元の幾何面積ではなく有限加法的な端点評価である。曲線上の積分、境界面積零、Φ の極限交換は一切ない。正多角形の area separation は E Lem.4.1,4.2,4.5 (lem:free-area; Diagram.free_transfer, Diagram.ratio_mem) を利用するが、曲線 gap 上の anchor 項は今回の追加。

### 3.2 全補曲面 disk の排除 (J-DISK)

全 P が disks なら N は連結（各 disk の境界は一つなので別成分を接続できない）。π1(N)→π1(X) は全射。さらに q_*:π1(X)→π1(Γ) は全射：各 level graph は連結なので owner cylinder を任意の word 順に繋ぐ水平経路をとれる。従って N の exterior return words と cap paths は owner loop group を生成する。基点間の実在 cross return を一本取れば owner groupoid 全体が生成される。

親を独立に最初の辺を水平として配置する。各 return の直交線形部は対応する side の二単位方向と determinant で決まるから K0 に成分を持つ。全 owner motion 線形部も K0 に属す。disk の affine holonomy は自明で固定点を持つ。ANCHOR-AREA と E Lem.4.1 の M/L∉K0 が矛盾。従って異なる正多角形間の任意 Jordan 証人に少なくとも一つ nondisk 補曲面が必要。B R01 DFA の係数体仮定を E Lem.4.1 で全正多角形対に広げた形である。T R05 GAP による disk の完全 exterior coverage と有限 projected area を使う別証明も可能。

E Prop.4.3 (prop:visible; Diagram.visible_of_separation) は vertex graph の非tree free endpoint を強制する。J-DISK はそれと同一の graph 命題ではないが、以下の資源証明に必要な nondisk 回路の存在を強制する。物理的 free endpoint と D 上 missing occurrence を同一視しない。

### 3.3 HD/AQ との関係

追補照合：B R02 §2.2 DFA_ext は nonnegative Euler または common-fixed-point の各補曲面に対して有限線形系と height displacement を使う既存定理である。ANCHOR-AREA はその固定点分枝の直接的端点評価による別証明であり、独立の新下界と数えない。両親の方向と全 motion entries が既に同じ K に入るなら、本証明では cross を別途仮定しないが、no-cross の未知の相対 phase を消去できるという主張ではない。

record の第一式は K-linear projection された exterior vector cocycle の determinant 2-form で、E の方向適応面積は全自由直線方向を許すため、各辺を別 frame で評価する。ここでは実際の外周方向が係数体に入る場合に限定し、同一 frame で評価する。一方 gap の anchor は局所 affine cocycle の translation 部を local coboundary として消す選択である。HD の boundary height defect、AQ の面積形式が同じ determinant と translation telescoping を持つことから、この場合の障害は局所係数 cohomology と共通の構造を持つ。ただし E の任意方向の非 K 線分に対する aligned form と、AQ の有限行列そのものが同型という主張はしない。J-PIN は純粋な F2 incidence rank であり、実係数の Hermitian rank HKR/RHKR とは異なる必要条件。両方を同一 exterior pairing に課すことができるが、その rank の単純加算は未証明。

## 4. J-BOUND / J-EQUALITY の証明

### 4.1 disk 資源

T=disks 数、t=mixed-tip disks 数、u=pure-tip disks のうち w(P) が odd のものの数。tip-free disk は存在しない。row components について X_c=Σx,Y=Σy,I=Σι,R=Σρ とする（閉曲面 X と X_c は別）。disk の境界回路は一つなので mixed disk には少なくとも2 cross paths、pure odd disk には少なくとも1 odd return がある。従って

    X_c≥t, Y≥u,  w≥X_c+Y+R+2I.              (J3)

全 tips が disks 上にある場合、J-DISK により少なくとも一つ nondisk が存在し、各 nondisk の全境界は flat-only circuits になる。偶 circuit が一つでもあってその row component に odd circuit がなければ ρ≥2。そうでなければ odd circuit が存在する。この odd circuit の属す cornerless P では w(P) が偶数なので奇 circuit は少なくとも二つ。従ってどの場合も R≥2。これは E Lem.3.5 の追加資源を Jordan の補曲面側で再現している。

一親 m が odd で mixed-tip P が存在するなら、pure m-tip P は存在しない（角度合同より pure なら全 m tips を消費する）。仮に w=t+u なら J3 の全等号で odd returns は pure n disks に尽くされ、各 row component で q_F=x+y。§2.4 の偶数性により全 m rows 数は偶数、矛盾。よって

    w≥t+u+1 (odd rim, mixed-tip component).     (J4)

### 4.2 重みと defect

g=gcd(m,n), A(j)=gcd(j−2,4), H=max(g,A(m)+A(n))。α≥A(m),β≥A(n),α+β=H として ω_P=αr/m+βs/n。E Lem.5.2 (lem:weight) の証明は J0 の合同だけを用いるのでそのまま適用できる。pure の場合 tip fraction は1か1/2、対応 w parity から ω_P≥2−(w(P) mod2)。mixed なら二 fraction は等しいか 1/2 差、前者は共通 fraction≥1/g、後者は小さい fraction≥1/(2g)。従って ω_P≥1、H>g なら厳密に >1。cornerless の重みは0。

J0 から外部 Eq.5.1 (eq:defect, Diagram.decomposition) と同じ defect 恒等式：

    4k−m−n−4+H
      = H−2Σχ+w
      = [H−(2T−t−u)]+2(T−Σχ)+(w−t−u).          (J-DEF)

三項は非負。全 tips が disks なら第三項≥2 (§4.1)。そうでなければ第一項≥1。mixed P があり odd rim なら J4 で第三項≥1。両 rim even なら左辺偶数なので≥2。mixed P が全くなければ各 P の ω_P−2χ(P)+w(P) は非負、tip-bearing nondisk は pure 重みと parity により≥2。全場合左辺≥2。従って

    4k ≥ m+n+6−max(gcd(m,n),gcd(m−2,4)+gcd(n−2,4)). (J-BOUND)

この証明は E Thm.1.2 の定理を仮定していない。E の局所線形代数・算術分離を B の実在 Jordan 外周データ上で使い、頂点木を補曲面 disk に置換した独立な拡張証明である。

### 4.3 等号剛性

H>g かつ J-BOUND 等号なら H=A(m)+A(n)。mod4 より一方だけが 1 mod4、従って odd rim を持つ。mixed P がある場合、全 tips が disks なら第一項正かつ第三項≥2、そうでなければ第一項>1 かつ J4 で第三項≥1、いずれも矛盾。mixed-tip P はないので X_c=0。もし linked row component が存在すれば I≥1。全 tips disks なら第三項≥2+2I、そうでなければ第一項≥1 かつ第三項≥2I、矛盾。従って両 cap を結ぶ exterior return は存在しない。

    a_P=(ω_P−2χ(P)+w(P))/2 ∈ Z_≥0,
    Σ_P a_P=1.                                 (J-EQ-DEF)

整数性は pure の w parity と A(j) の選び方、cornerless の even w による。これが局所 Euler・欠損の単位予算。

C_m(P) を m-rim における物理根数（tips 上も含む）とする。s=0 のとき C_m(P)≤p、J0 と a_P の定義より

    p=[(m−2−A(m))/(2m)]r+a_P.

s>0 のとき r=0。P が disk なら no-cross のため m-cap の boundary vertices を持てない。n-tip nondisk なら全 m 物理根は flats で、C_m(P)≤w(P)≤2a_P−1≤a_P（ω_P≥1,χ≤0）。従って総和で

    2C_m≤m−A(m),  2C_n≤n−A(n).                 (J-EQUALITY)

E Lem.5.3, Eq.5.2, Thm.1.2 等号部 (Diagram.separate_vertices, Diagram.separate_rows, Diagram.joint_bound) の Jordan 版である。さらに例外成分以外の pure P は disk、かつ (ω_P,w(P))=(2,0) または(1,1)。cornerless の欠損0成分は χ=w=0 となるが、全境界回路は refined exterior vertex を含むのでそのような成分は存在しない。例外成分の可能性は (i) pure nondisk χ=0, ω+w=2、(ii) cornerless χ=0,w=2、(iii) pure disk ω+w=4 に限る。cornerless χ=−1,w=0 は境界 vertex の必要性から不可。χ=0 の連結境界付き補曲面は annulus または Möbius band。したがってこの等号分枝では、負 Euler 補曲面が残らない。なお例外成分が disk のみという可能性は J-DISK で排除される。ゆえに例外は (i) または (ii) の一つの χ=0 成分で、残りすべて disks である。§8.1 ではこの唯一の χ=0 成分も cap parity に矛盾することを証明する。

### 4.4 系と数値的強化

境界物理根はどちらの rim にも少なくとも2。0または1なら境界からその点を除いた集合が連結で同じ owner が全境界を含み、反対配置の凸親がその凸包全体を含む。等面積の凸正多角形の真の包含は不可能。

m=4 では H=2+A(n)。E Eq.1.2 と同じく等号を除外（n≡1 mod4 なら J-EQUALITY が C_4≤1 を強制、他は mod4）して

    d_J(P_4,P_n)≥ceil(n/4)+(1 if n≡2 mod4 else 2), n≠4.

任意 Jordan に対する B R01 SQUARE の n≡0,1 mod4 分枝を強化する。

さらに B R01 の diameter/連続 tip arc 資源を J-EQUALITY に同時適用する。a_m を一 owner の連続 m-tips 数の上界とすると、m+split_m≤a_m C_m（split tip は両 arc で数える）。したがって H>g かつ

    2 ceil(m/a_m)>m−A(m)

または n 側の同条件が成立するなら J-BOUND 等号を排除し、

    4k≥m+n+7−H.                               (J-STRICT)

これは単に二つの数値下界の max を取るのではなく、片方の等号の必要条件ともう片方の幾何資源の矛盾を利用する。特に m=3,4,6 なら m−A(m)=2 なので H>g の等号は無条件に不可。n=4h+1,3∤n,m=3 の場合 H=2 で d_J≥h+3（J-BOUND 単独 h+2）。m=6,n=4h+1 の場合 H=5>g で d_J≥h+3（J-BOUND 単独 h+2）。n=13 の三角形相手なら 6。これらは E の表示一般式単独より強く、E の等号定理から polygonal 版も導けるので文献優先権は主張しない。また B R01 GEN/DIAM/TRI/SQUARE との比較であり B R02–09 の全強化との最終 envelope 比較は未実施。

3ピースについて E Cor.5.4 の算術削減が任意 Jordan に成立する。m<n,k≤3 なら A(m)≤m−2, A(n)≤4 より H≤m+2 で n≤8、n=7,8 は A(n)≤2 で n≤6 に矛盾。5を含む (3,5),(4,5),(5,6) は H>g の等号かそれより強い矛盾で除外。残るのは (3,4),(3,6),(4,6) のみ。この削減だけで最後の三対を否定してはいない。

## 5. 正方形―正八角形：コンパクトトーラスの代数条件

Q R04 §8 と R02 OCTB/R03 の残存分類を固定前提とする。W=4,6 の残存 once-holed torus P は χ=−1、H_P compact infinite、その他の補曲面は disks。N は連結。TORUS-DICHOTOMY により D は連結 cycle rank1、Δ+R_off=2。両 ports が D 上なら Δ=2,R_off=0 で全未記録弧が円弧。両方 D 外なら Δ=0,R_off=2 で二つの相異なる内部三重点に局在する。以下はこの二型に共通の制約。

### 5.1 係数体制約

ANCHOR-AREA により a=√(2(1+√2))（octagon unit side に対する square side） は K=K0(全 owner matrices entries) に属す。K0⊂K∞（全 rational-angle sine/cosine の実係数体）で、E Lem.4.1 は a∉K∞ を与える。よって残存型は単に局所無理回転を持つだけでなく、実際の motion field が a を含まなければならない。任意の曲線残余を許しても、この条件から逃れられない。特に全 motion が rational-angle 行列の候補は排除される。

### 5.2 PHASE-RANK-ONE の最初の向き保存証明（§9 で鏡映を含め強化）

条件を明示する：X が orientable、同値に全実在 owner maps の determinant が同じ（target chart を反転すれば全 +）。この場合の残存コンパクトトーラスでは、相対回転位相の R/πQ における Q-rank はちょうど1。

証明。Γ の owner loop の回転位相を R/πQ に送る homomorphism λ は q_* を通じて H_1(X;Q) 上の線形写像を与える。R/πQ は Q-vector space。各 exterior return は rational-angle rotation なので λ は N の loops で零。有限次元像 V の各 Q-linear functional との合成は H^1(X;Q) に属し、q^*H^1(Γ;Q) の部分空間 U を張る。q_* 全射から dim U=dim V。Γ は graph なのでこの部分空間の cup product は零。

一方 X は N に一境界 torus P と disks を貼った orientable closed surface。N,P と disks の境界成分はすべて separating。Mayer–Vietoris または標準 handle basis により ker(H^1(X;Q)→H^1(N;Q)) は P の handle から来る2次元 symplectic space。よってその isotropic subspace U は dim≤1。無限二弧交換の二回転のうち少なくとも一つの位相が πQ 外であるから dim≥1。□

従って二つの実在帰還 f,g の角度 α,β は有理数を法として一次従属し、整数 u,v（同時に0ではない）について uα+vβ∈πQ。これは二区間角度交換の α+β（符号を整えた全弧角）が任意に二自由度を持つわけではないことを意味する。ただし α/β の無理性と矛盾するとは限らない。

さらに有限生成な owner 位相群の torsion quotient は rank1 の自由 Abel 群。ある非根の unity t∈U(1) を生成元の lift として、relative rotation multipliers は ζ_i t^{e_i}（ζ_i roots of unity, e_i∈Z）。実在 cross return 一つの multiplier は root of unity なので、最初の owner map の絶対位相も同じ形になる（cross word は二 placement 間で一回余分に forward owner を通る）。従って K⊂Q^ab(t)（実部分への包含）。§5.1 より a∈Q^ab(t)。もし t が超越的なら Q^ab(t) の代数数は Q^ab に限られ、a∉Q^ab（real cyclotomic field は K∞）に反する。よって t は代数的かつ非根の unity。a²∈Q(√2)、a∉Q^ab なので [Q^ab(t):Q^ab] は偶数。

これは、例えば自由な超越位相を用いた円弧交換構成では正方形―正八角形のこの型を実現できないという新しい障害である。非 orientable X には上の Q 係数 symplectic 制約を無条件には適用しない。ただし §9 で mod 2 位相 lattice を使いこの制限を除去する。P が orientable であることだけでは X の orientability は従わない。外部 E Prop.7.3 の三 owner 線形群剛性を四 owner に持ち込む際も同じ区別が必要。

### 5.3 free endpoint、端点不足、円弧手術の限界

E Lem.2.1/2.3 と E Prop.4.3 の free endpoint は、有限 true edge matching を whole-edge transport して得た free interval の端点であり、対応する vertex graph の木/非木に所属する。D は実際の外周 record endpoints の owner occurrence graph で、Δ はその graph に現れない owner occurrence の数。D 上の次数2の物理点でも free endpoint になり得るし、両側円弧の material port は選択直線 carrier の端点であるとは限らない。よって free endpoint 数を Δ と同一視したり、J-ROWS の circuit 余剰を直ちに material port に課金することはできない。J-DISK/J3 は、この同一視を避けた、補曲面単位の厳密な置換である。

J-BOUND の H=4（m=4,n=8）では k=4 の等号条件は成立しない（4k=16、右辺14、H=g）。よって J-EQUALITY をそのまま TORUS-DICHOTOMY に適用することはできない。W=4 tip-bearing の外周 profile に関する Q R03 の分類、W=6 tip-free の分類は維持される。Q R04 EXTERIOR-PORT-PAIR により、両 port が同じ cap の flats にあることは既に不可。ANCHOR-AREA から円弧中心・半径が単一円板の LOCAL-CONE 条件を満たすとは従わない。具体的に必要なのは、同じ placement の中心円板が互いに素、親との断面が radial、各 surviving owner の横断弧が一つ、owner congruence が円板全体を輸送すること。ここではそれらの無条件証明を得ていない。無限弧の存在が同数多角形化の反例になるとも未証明。

## 6. 4ピース分類と外部の個別排除の限界

### 6.1 予算の同時利用

各外周 pairing について J-PIN/J-ROWS の rank、J0 の local Euler、J3 の disk/tip-free 資源、J-DEF の重み、B の幾何的 root/diameter 条件を同時に満たす必要がある。具体的に、同一 pairing に対し

    p=(r+s+w(P)−2χ−2r/m+2s/n)/2,
    q_P=(r+s+w(P)−2χ+2r/m−2s/n)/2
    p≥C_m(P), q_P≥C_n(P),
    Σp=Σq_P=2k−2,
    w≥X_c+Y+R+2I≥t+u+R+2I.

これは各不等式の独立な最良数値を取るだけでなく、同じ tip partition・同じ refined pairing で局所資源を共有させる必要条件である。有限性は外周区間数の既存 EXTERIOR-RETURN-COUNT と B R01 の有限資源により保証される。ただし実在の内部 word lengths まで有限上界を得たわけではない。AQ/HKR/RHKR を追加する場合は、方向・鏡映・係数体の仮定が成立する同じ pairing にのみ適用する。未実行の有限列挙の結果は主張しない。

C12 = (3,4),(3,5),(3,6),(3,8),(3,9),(4,5),(4,6),(4,7),(4,8),(4,10),(5,6),(6,8)。J-BOUND と J-STRICT の直接代入だけでは k=4 のこのリストから新たに削除できる対はない。既存の閾値同値性7/12は維持、未解決5組も維持する。多角形不存在と Jordan 不存在は区別する。

### 6.2 三角形―六角形（E §6）

E Lem.6.1 diameter, Lem.6.2 interference, Lem.6.3 transfers, Prop.6.4 th (no_triangle_hexagon) の核心は、三角形の三頂点が別 owner で、三つの owner が全て頂点を持つこと、三角形の高さが六角形の直径より大きいこと、四つの完全な六角形辺と二つの分割辺が飽和すること。高さ・直径による包含制約は任意 Jordan へ移せる。有限 true edge と vertex graph の木を使う部分、例外角によって piece が六角形頂点だけで完結することを禁じる部分は、そのまま Jordan に移せない。特に三ピースで diameter seam を持てば片側に一 owner しかないという議論は四ピースでは2+2が可能。第四 owner は三角形の apex を持たないことがあり、interference の全 owner への適用と transfer 数の飽和を失う。外周の J-ROWS を満たすだけではこのケースの未記録 germ を消去できない。新規4ピース不存在証明は未完成。

### 6.3 正方形―六角形（E §7–8）

E Lem.8.1 width の直径・対辺距離・凸包含条件は Jordan に有効。E Lem.8.2 five の「両 rim で二 change なら共通 owner」の部分は、二つの2-owner 集合が k=3 で交わることに依存し、k=4 では disjoint になり得る。E Lem.7.1 square-tree の degree 上限3、E Lem.8.4 sh-linked の mark surplus の飽和、E Prop.7.3 direction の相対群の小生成元性も三 owner 固有である。E Lem.7.2 rim-sign の端点順序は有限外周回路で再現できるが、第四 owner の位相は rational-angle と限らない。E Prop.8.5 (no_square_hexagon) をそのまま4へは拡張できない。

E §9 triangle-square における二つの回転・半回転・鏡映に関する議論も3予算に依存する。E boundaries.tex の穴の処理は SegmentCover の有限性と k≤3 による merge を使うもので、Jordan disk の無限同期問題の解決とは別である。

## 7. 次の研究経路

1. J-ROW を B の selected straight carriers 全体へ拡張した二重 row graph を作り、外周帰還による quotient と実在 through states の余剰を比較する。外部の marks と refined flats の差を測定する必要がある。D の missing occurrence に直接等置せず、physical site ごとの資源で結ぶ。
2. (4,8) W=4,6 の全 finite exterior pairings に J-PIN の等号 row sign と J-DEF の局所配分、Q R04 の Δ+R_off=2、ANCHOR-AREA の motion field 条件を同時に課す。向き保存全体では PHASE-RANK-ONE を追加できる。非 orientable X では twisted cohomology の制約を新たに調べる。有限 word にまで落とせるかは未決。
3. anchor の運搬点と円弧 port の半径の relation を、Q R04 §7 の実在円板横断条件に変換する。特に D-on 型では全 unrecorded arcs が円弧であるため、円弧のない区間から carrier の方向・中心方程式を追加できる可能性がある。D-off 型の非material gap は独立に扱う。
4. 4-pieces の個別候補では、k=3 の saturation が4で失われる四単位の追加資源を J0/J-ROWS の局所配分で限定する。特に (3,6),(4,6) で mixed/nondisk component の候補を明示的に列挙する。

総括：本ラウンドは外部結果の単なる再証明でなく、任意 Jordan への一般下界と等号剛性の拡張、曲線残余の係数体障害、条件付きトーラス位相 rank 制約を与えた。正多角形の最小値同値性自体はなお未解決。全 C12 の存在・不存在表を新規定理によって確定したわけではない。

## 8. 追補：厳密 gcd 等号の完全排除と一般の近下界多角形化

### 8.1 J-STRICT-GCD

§4.3 の H>g, 4k=m+n+6−H の仮定の下、すべての補曲面は pure-tip または tip-free、N は二つの cap components に分離する。a_P の総和1と J-DISK より唯一の χ=0 補曲面 A が存在し、他は disks。X が連結なので A は両 N components に接する。Möbius band は一境界回路だから不可。A は annulus で各 cap に一つずつ境界回路を持つ。

mod4 より少なくとも一方の rim は奇数。これを m とする。角度合同より m の全 tips は同じ pure P_m に属し、重み ω=1（H=A(m)+A(n), A(m)=1）。no-cross なので m-rim の区間はすべて同じ cap 内で対になるから

    m+w_m≡0 mod2、よって w_m は odd.       (NC-PAR)

P_m=A と仮定すると a_A=1,χ(A)=0 から w(A)=1。A の n 側境界回路には n-tip がないので最低1 flat が必要。従って m 側 flats は0。他の disks は m-tip を持たず、no-cross では n-tip disk は m-cap に触れず、tip-free disks は存在しない。ゆえに w_m=0、矛盾。

P_m が disk なら a=0 から w(P_m)=1。A の m 側境界回路は tip-free だから正数 b_m の flats を持つ。他の m-cap disks は存在しない。NC-PAR より b_m は正の偶数、従って b_m≥2。A の総資源は ω_A+w(A)=2 なので ω_A=0,w(A)=2、A の n 側境界回路には tip も flat もない。B R01 §1.3 の「各 boundary circuit は少なくとも一つ refined exterior vertex を持つ」に反する。

以上、等号の全可能性が消え、

    4k≥m+n+7−H   whenever H>g.             (J-STRICT-GCD)

これは E の一般下界単独を強化する場合がある。例えば m=5,n=11 なら H=2>g=1、E 一般下界 k≥5 に対して k≥6。より一般に互いに素の奇数 m,n で m+n≡0 mod4 の全対について E の k≥(m+n+4)/4 を k≥(m+n+8)/4 に強化する。B の全既存個別排除との最終 envelope 比較や文献優先権は主張しない。

### 8.2 J-LOW-SLACK

J-BOUND の右辺を B_*=m+n+6−H とし D_*=4k−B_*+2 とする。負 Euler の補曲面が一つでもあれば D_*≥4。

証明：J-DEF の中央項は最低2。全 tips disks なら第三項も≥2。そうでなければ第一項≥1。mixed-tip P が存在し一方が奇数なら J4 で第三項≥1。両 rim 偶数なら D_* 偶数なので3以上から4以上。mixed-tip P が存在しない場合、負 Euler P が tip-bearing なら pure weight/parity より局所 ω−2χ+w≥4。負 Euler P が tip-free ならそれ自体が最低2を持ち、別の tip-bearing nondisk が最低2を持つ。全場合4以上。□

従って 4k−(m+n+6−H)≤1 の Jordan 証人は全 P が χ≥0。T R05 §3 LOW-POLY の仮定に一致し、同数・同実在運動・物理接触位相（有限細分を除く）を保つ多角形化ができる。

特に K_*=ceil((m+n+6−H)/4) とし、m+n+6−H≡0 または3 mod4 なら d_J≤K_* ⇔ d_poly≤K_*。もし d_J がこの下界を達成すれば d_poly=d_J。全 k の条件付き最小値同値性である。H>g で右辺が4の倍数なら §8.1 により双方不存在で、その場合の同値性は空虚。H=g または丸め余剰1では非空虚な適用可能性が残る。

(4,8),k=4 では D_*=4 でちょうど定理の限界。これで TORUS-DICHOTOMY の全残余を消したとはしない。

### 8.3 GEN/CG/CG0、HKR/RHKR

B R03 §2 の E_0=gcd(m,2)+gcd(n,2), G=max(g,E_0), longer/shorter ratio L_*>1, λ=1+1/(ceil(L_*)−1) による CG は

    k≥1+ceil((m+n−2G+(G−E_0)/λ)/4).

CG0 は λ≤2 による比不要の下界、GEN は (G−E_0)/λ 項なし。J-BOUND は k≥1+ceil((m+n+2−H)/4)。A(j) は gcd(j,2) 以上その2倍以下なので E_0≤A(m)+A(n)≤2E_0。H=g のとき G=g、J-BOUND の ceiling 内分子と CG の差は 2+g−(g−E_0)/λ>0。H>g のとき H≤2E_0,G≥E_0 なので差は

    2+2G−H−(G−E_0)/λ≥2+G+E_0−H≥2.

よって J-BOUND は全対で CG/CG0/GEN 以上（整数丸めで同値の場合あり）。J-STRICT-GCD はさらに strict equality による余剰を要求する。この比較は B の全幾何強化・個別分類を置換するものではない。

B R02 §10 SKR-HKR は ordered side-pairing の unsigned incidence kernel の skew rank と scale cross rank（人工 endpoint cycle の偶奇・signed basepoint sums）に関するもの。B R03 §6.2 RHKR は reflecting data の mixed rank ρ_real,t_real、defect D_def、parallel correction d0 について

    ρ_real+ceil(t_real/2)+D_def≤2k−5+d0

を要求する。ρ_real は本稿 J-ROWS の ρ と異なる。反映を無視した complex HKR の代入は不可。J-ROW の F2 cut/cycle rank は同じ side multigraph に属するが、HKR の ordered skew pairing は順序・符号も読むため同一 rank ではない。J-DEF/J-PIN の等号条件を満たす候補に HKR/RHKR を追加することが正しい結合方法。未実行の数値排除を主張しない。

## 9. 追補：鏡映を含む PHASE-RANK-ONE

§5.2 の向き保存仮定を除去する。一般に N 連結、補曲面が一つの once-holed torus P と disks のみ、親辺方向が有理角、P に無限角の回転があるとする。X は非 orientable でもよい。全 owner loop linear multipliers の rational-angle quotient は有理 rank 1。

F=π1(Γ) を第一 placement を基点とする free group とする。線形部の determinant δ:F→{±1} と complex multiplier u(w) を用いる。向き反転なら z→u(w) conjugate(z)。位相 λ(w)=arg u(w) mod πQ は well-defined で

    λ(wv)=λ(w)+δ(w)λ(v).

両 cap を独立に水平第一辺で置いた座標で、すべての実在 exterior return multiplier は root of unity（反映時も二方向と determinant により決定）。従って F における N loop image 上 λ=0。

δ が非自明なら N に reversing loop が存在する。X は N と P と disks の貼合せ、すべての貼合せ境界は一回路で N は連結。van Kampen で π1(X) は N と P の基づけた loops によって生成される。determinant character は X の orientation character（T R01/R05）だから orientable P 内の loop は全て δ=+1。N も全 + なら q_* 全射に反して δ 全体が自明。よって δ(s)=−1,λ(s)=0 の N-loop image s を選べる。

右から s を掛けても λ は変わらず δ だけ変わる。従って Λ=λ(F) は preserving subgroup の像に等しく加法群をなす。δ 自明の場合も同じ。Λ は有限個の owner free generators の λ 値で生成される torsion-free finitely generated abelian group（R/πQ は Q-vector space）、rank r の free Z-module。

mod 2 では符号 δ が消え、

    λ_2:F→Λ/2Λ≅F2^r

は全射 homomorphism となる。q_*:π1(X)→F 全射。双対の引戻し U⊂H^1(X;F2) は dim U=r、N に制限すると0、Γ は graph なので U の任意二元の cup product は0。

F2 係数なら X の orientability を必要とせず閉曲面の mod 2 fundamental class がある。N に一境界 torus P と disks を貼り、各貼合せ境界は separating。Mayer–Vietoris より

    ker(H^1(X;F2)→H^1(N;F2)) ≅ H^1(P;F2).

具体的に P の二 handle curves の mod 2 dual classes を P 内部に支持させ X に延長する。境界制限は0（一境界は H_1(P;F2) で零）、N への制限も0。これら二元は X で交差数1を持ち、kernel の dimension2 を満たす。cup pairing はこの kernel 上 nondegenerate alternating。N が非 orientable でも変わらない。U は isotropic なので r≤1。無限位相の実在回転から r≥1。従って r=1。□

この証明は orientation-twisted Q cup product の退化を回避するため、実際の finitely generated phase lattice の mod 2 reduction を先に取る。R/πQ 全体を F2 に還元したのではない（そのような還元は零）。reversing loop の λ=0 が全射性の重要な箇所。

Q R04 の (4,8) W=4,6 の残存 P は仮定を満たす。鏡映を含め rank1。非根の unity t を Λ の生成元の実際の angle lift とすれば F の各 multiplier は ζ t^e（ζ root of unity,e∈Z）、determinant は別に ±。参照 owner A0 を固定すると各 A_i=A0 B_i, B_i relative loop。実在 cross return の線形部は A0 B（B loop word）で multiplier は root of unity。従って A0 も全 A_i も Q^ab(t) の成分を持つ。t の複素共役は t^−1 なのでこの体は conjugation-stable。

§5.1 ANCHOR-AREA（または既存 DFA_ext）により a=√(2(1+√2))∈Q^ab(t)。E Lem.4.1 の a∉K∞ より a∉Q^ab。ゆえに t は代数的で、[Q^ab(t):Q^ab] は2の倍数。二円弧交換の二回転位相 α,β は整数係数の非自明関係 uα+vβ∈πQ を持つ。

rank2 の独立位相型を鏡映も含め排除したが、rank1 でも α/β が無理数であり得る（例 α/π が無理数で β=α+π/4）。従って TORUS-DICHOTOMY の全排除ではない。係数体に a を含む代数的位相が実際の外周 word と中心制約を満たし得るかが次の課題。
