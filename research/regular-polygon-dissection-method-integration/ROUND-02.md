# 正多角形の最小分割合同 — 外部証明手法との統合研究 Round 02
## 0. 成果と範囲

2026-12-14 JST。任意閉 Jordan 円板、厳密閉被覆、内部の対ごとの素性、個別平面等長変換（鏡映可）。新しい結果は固定入力の紙上定理を前提とする数学的証明であり、第三者査読・Lean 検証は行わない。

**ODD-LOW2:** 少なくとも一方が奇数辺の異なる正多角形では、余剰 s≤2 の任意 Jordan 証人を、同数・同実在運動で多角形化できる。H=g の未処理分枝を含む。特に B=m+n+6−H≡2 mod4 で一方が奇数なら、K=ceil(B/4) での閾値同値性が成立する。下界達成時は最小値同値性も成立する。

**TORUS-CHARGE:** 各一境界負 Euler 補曲面に対して、Euler 欠損に加え少なくとも2単位の角度/row 資源を必要とする。無限円弧交換を持つ一穴トーラスが h 個なら s+2≥4h。少なくとも一方が奇数辺で h≥1 なら s+2≥4h+1。これは任意 k の資源評価である。

**LOW2-GCD-PROFILE:** s=2,H=g で多角形化の未処理一穴トーラスがあれば、負成分は唯一で χ=−1、その他すべて disks、N 連結。さらに g=A(m)+A(n) の境界も含め (§7)、両親 even、すべての tip-bearing complement は primitive balanced (m/g,n/g) であり、torus tip-free なら W=g+2、tip-bearing なら W=g。後者の外周 pairing は全て長辺側だけが分割され、g/2 個の4-row trees と、残りの whole-side pairs に限定される。前者は必ず同じ外周型の1対の区間を対応分割したもの (§7)。

**PHASE-PRIMITIVE / TORUS-AB (§8):** 実在二帰還語 f,g の位相指数 p,q は gcd(p,q)=1、owner abelianization では [f]=pv,[g]=qv。同一向きの場合、局所回転群自体が無限巡回かつ torsion-free。混合符号では visible rotation subgroup を法とした torsion は奇数位数で一元 h=f^qg^(−p) に集約される。全正多角形対で（唯一トーラス・他 disks の仮定下）位相生成元は代数的。辺長比平方の負共役に対応する位相共役は単位円上にない。

**ENDPOINT-ROW / MULTI-PORT / TWO-PORT-HANDLE (§10):** 任意補曲面の物理分岐と端点不足、選択 row excess の厳密な局所恒等式。compact 局所群の複数無限 material 成分に対する資源上界。任意の階数で ports が高々2個なら、無限残余には埋め込まれた一穴 orientable torus が必要（従って genus 0、又は crosscap 数1,2は有限同期）。§11 の octagon では可視回転位数4以下、W6 level ごとの飽和、D-on core の角度不変量、実在円弧の owner 曲率ベクトルを導く。

**ODD-STRICT-LOW4 / ODD-LOW3-DIRECT (§12):** H>g かつ一方 odd で s≤4 なら負 Euler 特性の総絶対値は高々1。従って (3,5),(4,5) の未処理補曲面は一穴トーラスに絞られる。s=3 の同一向き運動証人は全て固定運動多角形化できる。

(4,8) を含む両偶数辺全体の s≤2 は本稿では未完成。既存の C12 7/12、(4,8) の [4,5] を維持する。以下では新定理と必要条件を区別する。

## 1. 固定入力・用語

- I1: [統合 Round 01, 464c4b7c51f8331cefb03d6ff60ead976fb212fe](https://github.com/tara-sooo/math/blob/464c4b7c51f8331cefb03d6ff60ead976fb212fe/research/regular-polygon-dissection-method-integration/ROUND-01.md)。§§2–4 J-ROW/J-DEF/J-EQUALITY、§8 J-STRICT-GCD/J-LOW-SLACK、§9 PHASE-RANK-ONE、§10 J-SELECTED-ROWS/PORT-CHARGE、§11 PHASE-POLYNOMIAL、最終追補§13 J-LOW-SLACK-PLUS。
- Q4: [正多角形同値性 R04, 5ac498213e53b94b27ab53289c4eb70764532325](https://github.com/tara-sooo/math/blob/5ac498213e53b94b27ab53289c4eb70764532325/research/regular-polygon-dissection-equivalence/ROUND-04.md)。§§2–4 TWO-PORT/ENDPOINT-DEFICIT/R2-MULTIBOUNDARY-POLY、§6 TWO-PORT-DIRECT/R2-KLEIN-POLY/TORUS-DICHOTOMY、§7 LOCAL-CONE。
- Q3: [正多角形同値性 R03, a9b69ea53f8df30fbd0506c7ae7b44f02c3bad12](https://github.com/tara-sooo/math/blob/a9b69ea53f8df30fbd0506c7ae7b44f02c3bad12/research/regular-polygon-dissection-equivalence/ROUND-03.md) §7 O4-SINGLE-CIRCUITS/O6-COMPACT-RED。Q2 は同 pin の ROUND-02.md §§6–7 RANK2-HOL/OCTB。
- B1–9: [一般下界固定点 cc67fc2ec9411ba628c603bdaa72fcf87f6041da](https://github.com/tara-sooo/math/tree/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds)。B1 §§1.1–1.4 finite physical graph, finite exterior return, ANGLE/EULER; B2 §2 DFA_ext; B5 CLASS3; B9 §3.1 CIRANGLE。
- T5: [一般理論 R05, f38a5fa05cf49110997a1d8f084502750e80b929](https://github.com/tara-sooo/math/blob/f38a5fa05cf49110997a1d8f084502750e80b929/research/regular-polygon-dissection-theory/ROUND-05.md) §§2–3 GAP/LHP/LOW-POLY, MACRO。
- E: [kanicoro0/regular-polygon-dissection, db791691dcbcafdbe956aa5180030a7655a14638](https://github.com/kanicoro0/regular-polygon-dissection/tree/db791691dcbcafdbe956aa5180030a7655a14638/research/regular-polygons/paper)。E Lem.3.1 (lem:pin; Wiring.pinned_bound), Lem.3.2 (lem:rank), Prop.3.3 (prop:rows; Wiring.symmetric), Cor.3.4 (cor:tight), Lem.4.1 (lem:scales), Lem.5.2 (lem:weight), Eq.5.1 (eq:defect)。ここではこれらの I1 における Jordan 版を利用する。外部論文の追加調査・Lean closure 再検証は本ラウンドの目的としない。
- その他の固定入力（一般/凸同値性、独立分類、既存4ピース証明）は I1 §1 の固定点を引き継ぐ。全原稿再監査は行っていない。

g=gcd(m,n), A(j)=gcd(j−2,4), H=max(g,A(m)+A(n)), B=m+n+6−H, s=4k−B。w(P)=refined exterior flats、W=Σw(P)。r(P),v(P)=両親 tip 数（余剰 s と区別）。α≥A(m),β≥A(n),α+β=H、ω(P)=α r/m+β v/n。N=外周帯近傍、X=閉 owner-cylinder surface、P=補曲面。

T=disks 数、t=mixed-tip disks 数、u=pure-tip disks のうち odd w の数。tip-free disk はない。row component F の x=半 cross terminal path 数、y=odd returns 数、z=even returns 数、c=circuits 数、o=odd circuits 数、ι=linked but x=0 indicator、b=row graph cycle rank、d=b−c−ι≥0。X_c=Σx,Y=Σy,I=Σι。以下 R'=Σ(2c−o) を使う（I1 の弱い reserve ρ より強い）。

## 2. 回路ごとの強化欠損恒等式

### 2.1 J-DEF の精密化

I1 §2.4 J-ROWS の symmetric slack をそのまま用いると

    q_F=x+y+2c−o+2ι+σ_F,
    σ_F=2d+x+z+o−2≥0.

外周 row graph だけを使用するので q_F は refined flats 数。Σσ_F=Σ≥0 と書く。従って

    F1=H−(2T−t−u),
    F2=2(T−Σχ(P))=2Σ_(P nondisk)(−χ(P)),
    F3=W−t−u
       =(X_c−t)+(Y−u)+R'+2I+Σ,
    s+2=F1+F2+F3.                         (DEF+)

各項非負。F1 は厳密に以下の局所和である：

- mixed disk: ω−1;
- pure disk: ω−(2−(w mod2));
- nondisk: ω.

pure weight は ω≥2−(w mod2)、mixed weight は ω≥1。これは I1 §4.2 と E Lem.5.2 の算術。F1 は整数（α,β が非整数でも定義の総和は整数）。

重要な点：各 boundary circuit は N の band-side/cap-gap walk。tip で切れば terminal paths と flat-only circuits が得られる。tip-free P の全境界は flat-only circuits で、w(P) は正の偶数。各 circuit が even なら R' への寄与2、odd なら1。その odd circuit 数は偶数。よって tip-free P 一個につき R'≥2。境界数 l_P を用いれば R' への寄与は少なくとも 2ceil(l_P/2)（全 circuit odd が可能なのは l_P even の場合のみ）。これは異なる P の間で重複しない。

### 2.2 SAT-PARITY

**補題。** 全 row components で σ_F=0、I=0、全 circuits even (o=0) とする。ある rim に odd return が一つも無ければ、その rim の full sides 数は偶数。

証明。各成分で 2d+x+z=2。x=1 なら d=0,z=1 だが linked で b=c, o=0、I1 §2.4 / E Lem.3.2 の equality test から両 rim に even return が必要で z≥2、矛盾。x=2 なら d=z=0、当該 rim に y_R=0 なら ℓ_R=x+y_R+z_R=2。x=0 なら I=0 より sole-rim component。d=0 の場合 z=2、当該 rim に y_R=0 なら ℓ_R=2。d=1 の場合 x=z=0 なので当該 rim に y_R=0 なら ℓ_R=0。全成分和で偶数。□

この補題は E Cor.3.4 の q_F=x+y に限らず、偶 circuit reserve を飽和した場合にも成立する。odd circuit や linked-no-cross component があるときには無条件に使わない。

### 2.3 TORUS-CHARGE（より一般に一境界負 Euler 成分）

h=χ<0 かつ boundary count=1 の補曲面数とする。各成分の局所寄与として DEF+ の F1+F3 に次を課金できる。

- mixed-tip 一境界 nondisk: ω≥1、境界は両親 tips を訪れるので最低2 cross paths、X_c−t に1。合計≥2。
- pure-tip 一境界 nondisk: w even なら ω≥2。w odd なら ω≥1 と odd return を Y−u に1。合計≥2。
- tip-free 一境界 nondisk: 一つの even flat-only circuit の R' 寄与2。

各 cross/odd return は一つの circuit に属し、disks の t,u 支払いとは互いに素。よって

    s+2 ≥ 2Σ_(P nondisk)(−χ(P)) + 2h
           + Σ_(P other nondisk with tips) ω(P)
           + Σ_(P other tip-free nondisk) 2ceil(l_P/2).      (TOPO-CHARGE)

右辺の最後二和は一境界負 Euler 成分以外に限定する。さらに未使用の disk weight surplus、extra crossing/returns、2I、Σ を加えられる。特に s+2≥4h。s+2=4h のとき、全 h 成分は χ=−1、他は disks（他の nondisk は正の追加費用を持つ）。各 h 成分は最小費用ちょうど2、全 disk weight surplus 0、全 row slacks 0、I=0。全 circuits は tip-free 一境界の even circuits のみ（tip-bearing の一境界は terminal paths を含む）。したがって o=0。

奇数 rim がある場合の equality 排除：
- mixed-tip P が存在すれば、odd rim の pure-tip P は無い（ANGLE より pure odd group は全 tips を消費する）。全 odd returns は equality により pure odd-w disks または pure odd-w 一境界 nondisks の最低支払いに尽くされるので、odd rim に一つも無い。SAT-PARITY に矛盾。
- mixed-tip P が存在しなければ X_c=0。I=0 もあるので N は二 cap components に分かれる。全 P が一境界（disks と h 個の負 P）のため、どれも N の別成分を接続できず X が非連結、矛盾。

よって odd rim があり h≥1 なら s+2≥4h+1。これは h を無限円弧交換の一穴トーラス数に限定しても当然成立する（全一境界負 P の数がそれ以上だから）。境界数≥2 の負 P を h に数えないことに注意。

## 3. ODD-LOW2 と s=2 の完全位相縮約

### 3.1 余剰2での負 Euler 資源

s≤1 は I1 §8.2 J-LOW-SLACK、s=2,H>g は I1 §13 J-LOW-SLACK-PLUS で処理済み。ただし次の議論は s=2 の全 H に直接適用する。

負 Euler P があるとする。F2≥2 偶数。F2≥4 なら F1=F3=0。F1=0 から nondisk に tips は無く、tip-free nondisk の R'≥2 で F3=0 に矛盾。従って F2=2、負 P は唯一の χ=−1。残りは disks または χ=0。Q4 §4 R2-MULTIBOUNDARY-POLY と §6.4 R2-KLEIN-POLY、T5 LOW-POLY により、P が三穴球面、二穴射影平面、一穴 Klein 瓶なら固定運動多角形化できる。よって未処理は一穴トーラスのみ。

一穴トーラスなら TOPO-CHARGE (h=1) はちょうど equality s+2=4。従って他の nondisks は無く、全て disks。全 P 一境界なので X 連結性より N 連結。以上を **LOW2-TORUS** と呼ぶ。Q2 RANK2-HOL により、有限同期できない場合には局所 compact infinite、Q4 TORUS-DICHOTOMY により actual irrational direct two-interval circular exchange、D-on/off 二型となる。これらは (4,8) に限らず任意 m,n,k の s=2 に成立する。

### 3.2 ODD-LOW2 の証明

少なくとも一方が奇数辺なら TOPO-CHARGE の strict parity 版から一穴トーラスは s=2 で不可能。残る負 P の三位相は上で処理済み、負 P が無い場合は LOW-POLY。よって全 s≤2 の証人を同数・同運動で多角形化できる。□

s=2,H=g で odd rim の算術クラス：両方 odd では m+n−g が odd なので s=2 の congruence m+n−g≡0 mod4 に反する。従って m=ga odd, n=gb even（交換可）、g odd≥A(m)+A(n)、gcd(a,b)=1, a+b≡1 mod4。例えば g=3,m=3,n=12、または任意 odd g≥5,m=g,n=4g はこのクラス（H=g）。これらの B≡2 mod4 における下界閾値同値性を得た。実際の下界達成・構成は別問題。

一般に K=ceil(B/4) とし、B≡0,3 mod4 は I1 の既知範囲。B≡2 mod4 なら、H>g または odd rim のいずれかで d_J≤K ⇔ d_poly≤K。d_J=K なら d_J=d_poly。残る B≡2 mod4 の一般分枝は両偶数辺かつ H=g。

## 4. H=g の余剰2残存型の算術と row saturation

### 4.1 全 H=g の局所 equality inventory

LOW2-TORUS が成立し実在無限残余があると仮定する。P を唯一の torus とする。TOPO-CHARGE の equality より次の三場合しかない（すべて N connected、他は disks、I=Σ=0、o=0）。

| P の tips | F1 | F2 | F3 | crossing/return reserve |
|---|---:|---:|---:|---|
| tip-free | 0 | 2 | 2 | X_c=t,Y=u,R'=2 |
| mixed | 1 | 2 | 1 | X_c=t+1,Y=u,R'=0 |
| pure, w odd | 1 | 2 | 1 | X_c=t,Y=u+1,R'=0 |
| pure, w even | 2 | 2 | 0 | X_c=t,Y=u,R'=0 |

表の最後二行は pure の二分枝。各 disk は weight minimum を達成し、P の tip-bearing weight も上の F1 に等しい。全 mixed-tip one-boundary complements は cross paths をちょうど2本持つ。全 pure odd-w complements は odd return をちょうど1本持つ。その他の odd returns は無い。各 linked row component は x=2,d=z=0（SAT-PARITY の proof）、ℓ_R=2+y_R。sole-rim component は x=0, d=0,z=2 又は d=1,z=0。b=c+ι+d=c+d。tip-free P がある場合の唯一の even circuit はこれらのいずれかに含まれる。すなわち全 linked component で b=c、sole-rim だけ d=1 が可能。

さらに H=g かつ g=A(m)+A(n) の場合もこの表は有効。balanced fraction 以外の mixed equality は、2r/m−2v/n が ±1 のときのみ可能。小さい fraction≥1/(2g) かつ重み≥g/(2g)+min(α,β)/2 なので、weight1 なら小さい fraction=1/(2g)、extra half の側の重み=1。両偶数辺では α,β≥2、従って mixed equality は常に r/m=v/n=1/g。

### 4.2 Strict gcd dominance g>A(m)+A(n)

この場合 α,β を admissible interval 内で自由に動かせる。DEF+ の F1 は固定整数、各局所 surplus は非負なので、TOPO-CHARGE の equality はどの admissible α,β についても成立しなければならない。

α>A(m),β>A(n) を同時に選べば pure disk の weight は最低必要値より厳密に大きいので pure disks は存在しない。pure torus についても、ω=1 (w odd) 又は2 (w even) が全 α,β に対して必要だが、pure fraction>0 なので重みが非定数、矛盾。mixed group は weight1 で、両偶数辺では r/m=v/n=1/g。従って全 tip-bearing complements は primitive balanced (a,b)=(m/g,n/g)、ちょうど g 個。

P tip-free なら t=g,u=0,W=g+2。P mixed なら t=g−1,u=0,W=g。どちらも X_c=g,Y=0、I=Σ=0、o=0。linked row components は各 x=2、各 rim に2 rows、合計 g/2 components（g even は既に ODD-LOW2）。sole-rim は z=2,d=0、2 rows。

ANGLE/EULER の parity は各 primitive group w≡a+b mod2。a+b odd なら全 g tip groups の w≥1、W の上記値と tip-free w≥2 から各 w=1、tip-free P があるとき w(P)=2。これは任意 gcd dominance の一般化された O4/O6 型である。

a+b even の場合は a,b ともに odd。w は各 tip group で even であり、w=0 の混合回路を無条件に排除してはいけない。

### 4.3 全 mixed primitive の row-tree rigidity（g>A(m)+A(n), tip-bearing torus）

唯一の P が mixed なので全 circuits を tip で切った flat-only circuit は無い（全補曲面一境界、すべて tip-bearing）。従って c=0。§4.2 で linked components b=0, ℓ_m=ℓ_n=2, q_F=2、sole-rim components b=0,ℓ=2,q_F=0。linked は4頂点3辺の tree。

この tree の cross edges の数 C_F は少なくとも2。理由：4 cross terminal paths は各々最低一つの cross pair endpoint link を使い、cross edge 一つには2 endpoints しかない。C_F=3 なら両 rim の row equations 総和がそれぞれ2Lと2M、全 cross pairs の長さ和に等しく、L≠M に矛盾。よって C_F=2。唯一の same-cap edge がある rim の長さを L とし、他を M とすれば、2L=2M+2λ_edge、よって L>M。短辺 rim の2 rows は各度数1（各 row に少なくとも1 incidence、cross edges 2本）、従って両 cross pair は長さ M。長辺 rim の2 rows は same-cap edge で接続され、各1 cross incidence を持つ（もし一方0ならその row length L=λ_edge、もう一方 L=λ_edge+2M、矛盾）。従って両 long rows は length M と L−M の2区間。

same-cap residual の端点 matching が flat-flat / tip-tip なら、その二つの flat を通る path は短 rim→短 rim return となり、cross terminal paths 4本を作れない。従って両端は tip-flat / flat-tip に対応。4 cross paths のうち2本が0-flat、2本が1-flat。

結論：全 exterior pairing は g/2 個の long-long same-cap pair（長さ L−M）を中心とする 4-row trees と、残りの whole-side pairs だけ。長辺親で g 辺が一度ずつ split、全 W=g flats は長辺親。他の辺は全長 pairing。各 mixed boundary circuit は2 cross paths、w≤2。a+b odd なら w=1、even なら w∈{0,2}、後者は各 g/2 個ずつ。これは実在 owner words の一様長さ上界ではない。

### 4.4 tip-free torus, a+b odd の圧縮

§4.2 より tip-free torus の sole circuit は2 flats。Q3 §7.2 TWO-FLAT-COMPRESS を適用し、2 flats を同時に忘れ、当該 paired intervals を連結。残る全 g mixed circuits と tip inventories は不変。圧縮は外周データのみで、実在 owner word を新たに作る仮定ではない。圧縮後 W'=g, X_c=g,Y=0,c=0。J-ROWS より全 equality、I=Σ=0。§4.3 の純外周議論を適用し、圧縮後は同じ4-row trees と whole-side pairs。元はその一対の区間を対応する内分比で分割したもの。a+b even の場合には w(P)=2 をここからは導けないため、この圧縮を無条件に行わない。

## 5. ここまでの C12 への帰結

ODD-LOW2 により、奇数辺を含む無限系列の下界近傍閾値同値性を得たが、(3,5),(4,5) の k=4 は s=4、(3,6),(4,6) は s=6 なのでそのまま適用できない。(4,8) は s=2 だが H=g=4=A(4)+A(8) で両 even。Q3 の fixed profiles を維持する。従って現在の C12 7/12 と未解決5対に変化はない。実際の4ピース不存在も新たには証明していない。

## 6. 検証・限界

新規結果 §§2–4 は DEF+ の回路別資源の分離、F2 の偶数性、角度合同、row equality の有限代数から導いた紙上証明。外部研究の有限線分性を任意 Jordan に仮定しない。既存 Q4 の局所多角形化定理に依存する。非負 Euler の補曲面や無限同期のない torus は既存理論で処理し、無限残余の必要条件と不存在証明は混同しない。未解決の両偶数辺トーラスに対しては以下の追補で追加の代数・幾何剛性を検討する。

## 7. LOW2-GCD-PROFILE の完全化：境界 gcd 分枝と tip-free 2-flat

### 7.1 全 H=g で pure-tip group を排除

§4.1 の equality inventory を使う。両親 even は ODD-LOW2 により必要。g>A(m)+A(n) は既に §4.2 で処理した。残る g=A(m)+A(n) では A(m),A(n)∈{2,4} なので g∈{4,6,8}。g=8 は両親とも 2 mod4 を要求するが g が4で割れることに矛盾。従って (g,A(m),A(n)) は (4,2,2) 又は (6,4,2)（交換可）のみ。

まず §2.2 の equality 条件では、各 rim について単に「odd return が無ければ偶数」より強く

    m ≡ Y_m mod2,   n ≡ Y_n mod2.          (SAT-RIM-PAR)

実際 linked component は x=2,z=0、sole-rim component は x=0,z=0 又は2、I=0。ℓ_R=x+y_R+z_R の和を取るだけでよい。全 cross count X_c は偶数（各 linked component x=2）。

N 連結かつ I=0 なので X_c>0。従って mixed-tip group が存在する。pure full-tip group はその rim の全 tips を使うので不可。残る pure group は必ず半分の tips を含む（ANGLE）。mixed group は §4.1 より primitive (a,b)=(m/g,n/g)。各 rim の tip fraction 総和1より、pure half-group 数は両 rim で等しい。mixed group があるので各0又は1。

g=4 で両 rim に一つずつ pure half-group があるなら、両 rim は4の倍数であり、各 pure half-group の w は奇数。equality では pure odd group 一個につき odd return がちょうど1、それ以外の odd return は0。従って Y_m=Y_n=1。SAT-RIM-PAR に矛盾。

g=6 で両 rim に一つずつ pure half-group があるなら、残り mixed groups はちょうど3個。equality では各 mixed group の2 cross terminal paths が X_c にちょうど1を与え、他の cross paths は無い。従って X_c=3 は偶数性に反する。

以上、H=g の全未処理 s=2 において pure groups は存在しない。§4.2–4.3 の primitive balanced inventory と tip-bearing row-tree rigidity は strict dominance に限らず全 H=g に成立する。□

### 7.2 全 tip-free torus は w(P)=2

全 g mixed groups が disks、P tip-free torus とする。W=g+2、X_c=g,Y=0,I=Σ=0、c_total=1,o_total=0。唯一の flat-only circuit を含む外周 row component F を考える。b=c+d で、Y=0, x=0 なら z=2,d=0、linked なら x=2,z=0,d=0。従って F の b=1、q_F=ℓ (J1)。sole-rim なら ℓ=2、よって circuit は2 flats。linked なら ℓ=4、q_F=4、circuit は2又は4 flats。

4 flats と仮定すると、F の4 cross terminal paths は全て zero-flat paths、すなわち各1回の μ link だけで一方の tip を他方の tip に結ぶ。1 cross interval pair の両 endpoint links が zero-flat crossings であれば両区間とも full side（異なる長さ）となり不可。従って4 paths は4 distinct cross pairs を必要とする。F は4 edges（a=ℓ+b−1）なので全 pairs が cross。両 rim の2 full rows の長さ総和が同じ（各 pair の長さを両側で一度ずつ数える）となり、L≠M に矛盾。

ゆえに w(P)=2 が無条件に成立。§4.4 の TWO-FLAT-COMPRESS を a+b の偶奇に依らず適用できる。圧縮後の全 g mixed tip circuits を保存し、W'=g,X_c=g,Y=0,c=0、J-ROWS は equality である。§4.3 の4-row trees に帰着する。元はその任意1 pair を対応する内分比で双方分割したものに限られる。□

### 7.3 最終 s=2 profile

H=g の未処理証人は必ず次の形。a=m/g,b=n/g（ここだけ a は辺数商、octagon の辺長比とは別）。

- 両偶数辺、唯一の orientable one-holed torus、他は disks、N 連結。
- g 個の tip-bearing complements、全て (a,b) tips。純粋 tip group 無し。
- torus が tip-bearing: W=g、各 mixed circuit に2 crossings、w=0,1,2 のいずれか。長辺側 g 本の辺のみ一度ずつ分割され、長さ M,L−M（L>M）。M は短辺 full side と cross、L−M は他の long row の残区間と tip-flat matching。同じ長辺側の g/2 個の residual pairs と g 個の cross pairs、その他は full-side pairs。
- torus が tip-free: W=g+2、w(P)=2、上記外周型の1 pair を双方同じ内分比で分割しただけ。全実在 word が圧縮可能とは言わない。
- a+b odd なら各 mixed group w=1。a+b even なら各 mixed group w∈{0,2}、各 g/2 個（tip-free の場合は圧縮後も他回路の flats は保存）。

この theorem は全 s=2 residual の有限外周 inventory を与える。g=4,m=4,n=8 では Q3 の O4-SINGLE-CIRCUITS/O6-COMPACT-RED に一致する（Q3 の追加の辺順序制約も維持する）。これだけで torus を排除したとは言わない。

## 8. 位相格子の primitive 構造と代数的制約

以下 §8 は m,n,k を任意とし、N connected、唯一の負補曲面 P が orientable one-holed torus、他は disks、P の actual infinite compact circular exchange があるとする。LOW2-TORUS はこれらを満たす。F=π1(Γ) は rank k−1 の free owner group、q_*:π1(X)→F は全射。H_vis は π1(N) の based image とする（算術 H と区別）。

### 8.1 実在交換基底の primitive phase 指数

I1 §9 PHASE-RANK-ONE により、actual multipliers の rational-angle quotient Λ は rank1 free Z-module。orientation character δ は determinant、λ:F→Λ は λ(uv)=λ(u)+δ(u)λ(v) の cocycle で H_vis 上0。混合符号なら H_vis に reversing loop があることも I1 §9 の証明通り。Λ≅Z を選ぶ。

Q4 §6.3 の実在 material theta thickening S⊂P は once-holed torus、P−int(S) は annulus（Q4 §6.4 と同じ Euler/connected argument）。従って S の実在二帰還 f,g は π1(P) の自由基底を与える（基点変更は適切に共役）。以下 f,g は実際の isometries だけでなく、その owner words を意味する際は明記する。π1(X) は π1(N) と基づけられた π1(P) により生成され、q_* 全射。λ は H_vis 上0、P 上 ordinary homomorphism（δ=+）。従って

    p=λ(f), q=λ(g), gcd(p,q)=1.             (PHASE-PRIMITIVE)

ここで q は graph map と別の整数。これは arbitrary torus basis の primitive 性ではなく、実際の二分岐交換語に対する結論。p 又は q が0でも gcd の意味は同じ。両0は不可。

### 8.2 整数アーベル化の primitive 直線

λ を integer orientation-twisted 1-cocycle として H^1(F;Z_δ) の類とする。混合符号でも preserving subgroup 上の非零 λ により coboundary ではない。引戻しは H^1(X;Z_δ) で N 上0。P は orientable で局所系 trivial。N と P の一境界貼合せ、disks の付加、H^0 の exact sequence、relative Poincare duality から、その類は P の handle 上の λ|P の twisted PD を延長したもの。

具体的には λ(f)=p, λ(g)=q なら、P の H_1 で b0=q[f]−p[g] はその primitive kernel vector（符号選択可）。λ の twisted PD は ±b0 の X 内像である。N 上の類が0でも基点の twisted coboundary を調整できる；P の境界は separating、relative H^1(P,∂P;Z)→H^1(P;Z) が同型なので、N に零で延長した類との差は無い。必要ならこの議論は Q 係数で行い、最終 abelianization が torsion-free のため整数結論を回復する。

任意 ordinary η∈H^1(F;Z) について λ cup η=0（F は graph）。X で orientation-twisted fundamental class に評価すると η(q_*b0)=0。η は F^ab=Z^(k−1) の全整数双対なので

    q[f]_ab − p[g]_ab = 0.                  (TORUS-AB)

左の係数 q は整数 λ(g)。これに gcd(p,q)=1 を合わせると、ある v∈F^ab について [f]_ab=pv, [g]_ab=qv。mod2 λ は ordinary homomorphism なので v mod2 は非零（p 又は q が odd）。全運動同一 determinant の場合 λ 自体が ordinary homomorphism なので λ(v)=1、v は primitive。さらに F^ab は H_vis^ab の像と Zv で生成され、λ(H_vis)=0。ゆえに visible image は ker λ に厳密に一致し

    F^ab / image(H_vis) ≅ Z                (UNIFORM-VISIBLE-LATTICE)

となる。実在語長や非可換 word はこの abelianization だけで有界にならない。

### 8.3 全向き保存の場合：局所回転群は torsion-free

全 relative linear parts preserving なら linear character F→U(1) は ordinary abelianization を通る。§8.2 の v の multiplier を τ とすれば、実在二回転の乗数は厳密に

    multiplier(f)=τ^p, multiplier(g)=τ^q.

根の unity の余分な係数も不要。gcd(p,q)=1 より局所回転群は <τ> ≅ Z（τ は非根の unity）。これは I1 §11.1 の「visible subgroup を法とした torsion-free」より強い、P の局所群自体の torsion-free 結論である。P は compact affine fixed-point group なので同じ結論が affine holonomy にも成立する。

大弧の角度長を L_ang∈(0,2π)、第一小弧の長さを x∈(0,L_ang) とする（辺長 L と区別）。実際の f,g の角度 lift は α=L_ang−x>0, β=−x<0（Q4 TWO-PORT-DIRECT）。従って

    q(L_ang−x)+p x ∈ 2π Z.                  (ANGLE-WIND)

α/β は無理（x/L_ang 無理）なので、この整数は非零。p,q の一方が0ならその f 又は g は identity になるが、proper arc の非零 α,β には不可能。従って p,q≠0。

また f g^−1 の回転角は L_ang mod2π。局所回転群に非自明な有限位数元が無いので

    L_ang/π is irrational.                  (NO-RATIONAL-SPAN)

したがって全運動同一向きの場合、全弧角が有理π倍の二分岐交換を完全排除する。一般の circular exchange では x/L_ang 無理でも L_ang/π は有理であり得るため、これは追加制約である。ただし proper arc 上の induced irrational rotation は τ の二つの冪で実現可能であり、ANGLE-WIND 自体は矛盾ではない。

### 8.4 混合符号：残る torsion の正確な位置

全 linear group の preserving 部分を L_rot⊂U(1)、visible preserving subgroup を C⊂L_rot とする。C は有限 cyclic。visible reversing loop の multiplier を持つ reflection s0 を基準とすると、全 linear group は L_rot ⋊ <s0>、s0 は inversion で作用。N と P の生成性から L_rot は C と f,g の rotations で生成される。従って L_rot/C は f,g の像で生成される rank1 finitely generated abelian group。

I1 §11.1 の mod2 cup product を再述する：回転部分を C で割って mod2 に落とし、reflection bit を無視すれば F→(L_rot/C)/2(L_rot/C) は全射 homomorphism。visible 上0、P の2次元交叉形式上 isotropic なので dimension≤1。rank1 だから2-primary torsion は無い。よって

    L_rot/C ≅ Z ⊕ Z/dZ,  d odd.             (MIXED-TORSION)

λ の primitive kernel (q,−p) がこの torsion summand を生成する。従って実在 local rotation h=f^q g^(−p) の像の C を法とした位数は厳密に d。残る奇数 torsion はこの一元に尽くされる。局所 group の有限位数部分も h が生成する（全局所 rotations は f,g の積、phase が零になる exponent pair は (q,−p) の倍数）。

TORUS-AB により h の owner word は F の commutator subgroup に属する。L_rot ⋊ <s0> の commutator subgroup は L_rot^2（反射による共役は inversion、rotation 同士は可換）。従って h は L_rot の平方部分群に属し、有限位数 h の 2-primary order は L_rot torsion の2-primary order の半分以下。後者の2-primary part は C に既に含まれる。奇数 d の上界はここからは得られない。

これは混合符号を向き保存に読み替えた結果ではない。orientation-twisted λ と ordinary η の cup product は orientation system を持つため整数評価できるが、二つの twisted 類の積は untwisted であり、非 orientable X の odd-prime 係数では向き保存の場合と同じ交叉論法をそのまま使えない。

### 8.5 全正多角形対で位相生成元は代数的

ℓ=lcm(4,m,n)、K0=Q(sin(2π/m),cos(2π/m),sin(2π/n),cos(2π/n))。K0(i)=Q(ζ_ℓ) で、その real part は K0。E Lem.4.1 より正辺長比 a_scale∉K0、従って a_scale∉Q(ζ_ℓ)。

両親の基準辺を水平にして exterior directions を表すと全 actual exterior return の linear multiplier は μ_ℓ（det は別）。N connected なので relative owner linear group は visible group と P の rotations で生成される。cross return 一つを基準にすれば absolute owner motions の linear parts も同じ係数体に属す。

向き保存の場合、§8.3 により local rotations は τ の整数冪、全 relative rotations は visible μ_ℓ と τ により生成。B2 §2.2 DFA_ext を適用すると（P compact fixed-point、他 disks）

    a_scale ∈ Q(ζ_ℓ,τ).

τ が超越的ならこの体の代数的部分は Q(ζ_ℓ) に限られ、E Lem.4.1 に矛盾。従って τ は代数的な非根の unity。

混合符号の場合、L_rot は rank1 finitely generated abelian group、torsion cyclic の位数は |C|d（d は §8.4 の odd integer）。torsion の2-primary part は C に尽くされ、全 multiplier は ζ_{ℓ d}^j τ^e（適切な free generator τ と visible reflection による gauge）。DFA_ext は

    a_scale ∈ Q(ζ_(ℓ d),τ)

を要求する。E Lem.4.1 で {3,6},{4,12} を除き a_scale∉Q^ab だから τ は代数的。例外二組も ℓ=12、d odd である。a_scale（又はその逆数）はそれぞれ sqrt(6)、(3+sqrt(3))/sqrt(2)。Q(ζ_(12d)) は sqrt(3) を含むが sqrt(2) を含まない。証明：N0=12d は4で割れ8で割れない。Q(ζ_lcm(N0,8)) で ζ_N0 を固定し ζ_8 を ζ_8^5 に送る automorphism が CRT により存在し、sqrt(2)=ζ_8+ζ_8^−1 を負に送る。従って sqrt(2)∉Q(ζ_N0)。ゆえに例外でも a_scale∉Q(ζ_(ℓ d))、τ 超越は不可能。

以上、N connected・唯一一穴トーラスと disks の actual infinite compact exchange では全正多角形対・鏡映混在にも生成位相の代数性が成立。特に LOW2-TORUS の全残余に適用できる。代数的整数性や全共役の unit modulus はこの定理からは従わない。

### 8.6 GALOIS-OFF-UNIT（負の平方共役がある場合）

上の有限 cyclotomic field を F0 とし、a_scale²∈F0^real とする。正多角形の area ratio から常に成立する。σ0∈Gal(F0/Q) が a_scale² を負の実数に送ると仮定。σ0 の F0(τ) への任意 extension σ に対して

    |σ(τ)| ≠ 1.                            (OFF-UNIT)

証明。a_scale は実数で、実係数体 K generated by parent directions and owner motion matrix entries に属す（DFA_ext）。各 generator は F0 の real elements 又は root factors と τ^e の実部・虚部、すなわち (ζτ^e+ζ^−1τ^−e)/2 と (ζτ^e−ζ^−1τ^−e)/(2i) の式。σ0 は cyclotomic conjugation と可換。もし |σ(τ)|=1 なら、これら全ての σ-image は実数。従って σ(K)⊂R、σ(a_scale)∈R。しかし σ(a_scale)^2=σ0(a_scale²)<0、矛盾。□

特に (4,8) の a_scale²=2(1+sqrt2) に対し sqrt2→−sqrt2 の automorphism は F0 上に延長可能なので、すべてのその上の τ-conjugates は unit circle 外。σ0 は F0 の全 automorphism の一部であり、全共役が off-unit とは言わない。Kronecker の定理を誤用して代数的 unit rotation を根の unity と断定しない。むしろ OFF-UNIT は「全 conjugates が絶対値1」の位相候補を（整性を問わず）排除する。

## 9. 一般 genus に対する phase rank / 欠損の関係

N connected、P_j は任意の connected complementary surfaces with boundary。位相 λ:F→R/πQ を determinant-twisted cocycle とし、Λ を F の有限 free generators の λ 値の additive Z-span とする。Λ は有限生成 torsion-free rank r。必ずしも λ(F)=Λ を仮定しない。符号が mod2 で消えるので F→Λ/2Λ は homomorphism、generator images が全体を生成するので全射。H_vis 上0（親方向が rational）。q_* 全射と graph cup-product zero から

    U ⊂ ker(H^1(X;F2)→H^1(N;F2)), dim U=r,
    U cup U =0.

N connected なので relative cohomology の exact sequence で restriction kernel は H^1(X,N;F2) と同型。excision により ⊕_j H^1(P_j,∂P_j;F2)。P_j の boundary count を l_j、orientable genus を g_j、nonorientable crosscap number を c_j とし、h_j=2g_j 又は c_j。相対 degree-one group の次元は h_j+l_j−1。cup pairing の radical は l_j−1（boundary cycles）、非退化 quotient は capped-off P_j の mod2 intersection form、rank h_j。これは relative duality H^1(P_j,∂P_j)≅H_1(P_j) と、intersection pairing の boundary radical による。異なる P_j の supported classes の積は0。従って total radical R_b=Σ(l_j−1)、非退化 rank H_b=Σ h_j。任意 totally isotropic subspace は radical quotient で dimension≤floor(H_b/2)（U_bar⊂U_bar^⊥）だから

    r ≤ Σ(l_j−1) + floor(Σ h_j / 2).        (PHASE-GENUS)

nonorientable capped surfaces の form は alternating と仮定せず nondegenerate symmetric として扱う。N disconnected では位相基点の補正が必要であり、§10.1 に補正つき上界を与える。

特に補曲面が h 個の one-holed tori と disks のみなら r≤h、TOPO-CHARGE より

    r ≤ h ≤ floor((s+2)/4),
    odd rim and h≥1: h ≤ floor((s+1)/4).

これは一般の高階数を直接有限同期する定理ではないが、局所円弧交換数・genus と位相自由度の同時制約である。鏡映を含む場合、r は基準 chart の全 multipliers の additive phase lattice rank であり、pure rotation subgroup の rank 以下と誤って述べない（rotation rank は r 以下）。


## 10. 一般資源恒等式、複数円弧交換の予算、より高階数の有限同期

### 10.1 PHASE-GENUS の disconnected-N 版（基点補正つき）

d_N=#components(N) (1 又は2)。N connected では §9 をそのまま使う。N が二成分なら、水平基準辺 chart の両 cap 間の based transport の位相 α∈R/πQ を一つ固定し、Λ'=Λ+Zα とする。局所可視 loop v の位相は各 cap の chart で0。第2 cap から共通基点へ運ぶと、向き character のため位相は ±(1−δ(v))α となり得る。α が Λ に属すとは限らないので、Λ/2Λ への直接還元でこれを零とすることは正当でない。Λ'/2Λ' では零になる。

Λ'/Λ は巡回群（有限又は無限）なので、Λ/2Λ→Λ'/2Λ' の kernel 次元は高々1。従って F→Λ'/2Λ' の像次元は r−1 以上。α∈Λ+2Λ' などという追加仮定は置かない。より正確には e_base=dim ker(Λ/2Λ→Λ'/2Λ')∈{0,1} とおけば像次元 r−e_base。従って dual isotropic space U⊂ker(H^1(X;F2)→H^1(N;F2)) がこの次元で得られる。

H^0(X;F2)→H^0(N;F2)→H^1(X,N;F2)→H^1(X;F2) の exact sequence により、relative group から restriction kernel への kernel は次元 d_N−1。excision で各 H^1(P_j,∂P_j) に見ると、この kernel は boundary constants の connecting classes、従って relative intersection pairing の boundary radical に含まれる。radical 次元を d_N−1 減らし、非退化 quotient の rank は変わらない。§9 と同じ isotropic dimension bound により

    r ≤ Σ(l_j−1) − (d_N−1) + floor(Σ h_j/2) + e_base.     (PHASE-GENUS+)

d_N=1 では e_base=0。d_N=2 でも例えば α∈Λ なら e_base=0、一般には e_base≤1 まで。ここで h_j=2 orientable genus 又は nonorientable crosscap number、l_j=boundary count。N の二成分は X の連結性により少なくとも一つの多境界 P で接続されるから Σ(l_j−1)≥d_N−1。非連結時の未固定 cap relative orientation を無視しない形である。これは T5/B2 の relative generator budget と同時利用できる。

### 10.2 ENDPOINT-ROW（全補曲面の厳密恒等式）

任意の P で以下を数える（B1 §1.2–1.4, Q4 §3, I1 §10.1 の同一 finite exterior record interface）。

- r,v: 両親 tip 数。S: split parent tips 数。J: true boundary roots 数（split tips と open roots）。B_open=J−S。
- K: added exterior cuts 数。w=B_open+K。
- T_thr: selected straight carrier の internal through states 数（各 internal multi-site 高々1）。
- q_sel=B_open+T_thr。
- R(P)=p+q_P: physical excess resource。各真の外周 root に1、各 selected through に1を支払った後の未使用量 Ξ=R(P)−J−T_thr≥0。
- e_row=T_thr−K≥0: B1 の local cut→through injection の余剰。I1 LOCAL-ROWS より e_row=q_sel−w。
- D の component 数 c_D、cycle rank b_D、missing owner occurrences Δ、off-D resource R_off。

B1 EULER と Q4 ENDPOINT-DEFICIT から

    Ξ + e_row = r+v−S−2χ(P)
              = r+v−S+2(b_D−c_D)+Δ+R_off.       (ENDPOINT-ROW)

証明は厳密な差し引き：R(P)=r+v+w−2χ(P)、J=S+B_open、w=B_open+K。従って R−J−T_thr+(T_thr−K)=r+v−S−2χ。DEF を代入して第2式。全非負性は実在物理資源と cut→through injection から。I1 ROW-EXCESS の偶奇は selected row components 単位であり、e_row(P) の各 P にまで偶数性を仮定しない。

### 10.3 COMPACT-PORT-CHARGE（任意 compact local holonomy）

P の affine holonomy H_P が compact（有限でもよい）とする。局所固定中心を slot ごとに Q4 §6.2 の方法で運ぶ。非孤立 material はこの中心を持つ円弧（有限個の seed radii から来る）であり、同一物理 site の P 内 germs は同じ transported center を持つ。従って Q4 CIRC-PORT の通り、二側 material port は一 site 高々1、D 上なら Δ、D 外なら R_off を1消費する。

さらに、D-on/off dichotomy や χ=−1 を仮定せず、

    A_ports ≤ Ξ.                            (COMPACT-PORT-CHARGE)

証明。内点 port には相異なる2本の circular material germs がある。少なくとも3 real owners が存在するので resource≥1。selected straight-through state が同じ site にあるなら、互いに反対方向の2本の straight germs が更に存在する。circular germs は局所直線でないからこの2本と相異なる。よって物理 graph degree≥4、resource≥2。through への1を払った後でも1余る。外周 port は両 germ が material なので exterior chain の中間 owner。少なくとも3 real owners、resource≥2、boundary-root への1を払っても1余る。各 port site distinct、支払いは重複しない。□

従って

    A_ports + e_row + S ≤ r+v−2χ(P),
    A_ports ≤ Δ+R_off.                       (PORT-LEDGER)

I1 §10.3 PORT-CHARGE の場合ごとの証明は、この一般恒等式と局所 resource argument で一括できる。一般非compact H_P では一 site 高々1 port を仮定しない。

### 10.4 複数独立交換と有限同期

Q4 §2.1 の finite material split/match graph を使う。追加 cuts は base interval の内点での split。各 connected component 内の base interval は二 placement slots を持ち、その両 slots は congruence edge で同じ component に属す。whole matching の slots を数えれば、その成分の追加 cuts 数 I_mat は偶数（2v+I_mat が pair count の2倍）。I_mat=0 なら whole-arc cycle の有限同期。よって infinite actual residual を支える成分は I_mat≥2。その cuts は material ports へ inject する（一般同値性 R01 Prop.2.1、Q4 §2.1）。成分間で ports を重複計数しない。

h_mat=そのような互いに異なる split/match connected components 数とすると、compact P で

    2 h_mat + e_row + S ≤ r+v−2χ(P),
    2 h_mat ≤ Δ+R_off = −2χ(P)+2c_D−2b_D.    (MULTI-PORT)

同様に実在無限 residual を持つ distinct transported radii の数も h_mat 以下。各 material band 内で radius は一定、各 split node でも全隣接 material arcs は同一中心・同一円上だから、radius は成分ごとに一定。これは global common center を仮定した R05 RADIUS-BUDGET を、局所 compact P に拡張する。

特に compact P で右辺のいずれかが2未満なら infinite material は無く有限同期。χ=−1, tip-free なら infinite P で厳密に A_ports=Ξ=2,e_row=0。**tip-free torus の saturation は w=2 や (4,8) に依らず任意 k。**

### 10.5 TWO-PORT-HANDLE：高階数曲面での新しい有限同期条件

任意 P において A_ports≤2 と仮定（compactness は仮定不要）。もし infinite material があれば、Q4 TWO-PORT-DIRECT により唯一の infinite component は theta、actual f,g は同一中心を持つ直接回転。Q4 §6.3 の rounded material-band thickening S⊂int(P) を取る。S の自由基底は f,g なので orientable、χ(S)=−1。ここでは whole H_P が compact とは限らないが、S の based holonomy は <f,g>、従ってその共通中心は S 内の slot へ well-defined に運べる。theta の全 material bands は同一正半径円に運ばれ、S の boundary walks はその円上の actual endpoints を固定する。よって各 boundary word は共通中心とその外の一点を固定する orientation-preserving isometry、identity。S が pants なら全 π1(S) が boundary words で生成され、f,g も identity、矛盾。従って **S は embedded orientable one-holed torus**。

したがって P が orientable genus0、又は nonorientable crosscap number 1,2（任意 boundary count）なら、A_ports≤2 は有限同期の十分条件。この P は orientable one-holed torus を含み得ない。証明：そのような S の外側 complement は連結（S の境界が一つで collar 連結、P 連結）。orientable genus0 なら χ の加法性と boundary count から genus≥1 を強制して矛盾。nonorientable P なら complement に nonorientability が残る（両者 orientable なら一境界沿いの gluing で P orientable）。crosscap number c は complement の crosscap number c' に2を加えたもの、従って c≥3。□

より一般に、各々2-port infinite component の material thickenings は、有限 sector round-off を別々に取れば互いに素な embedded one-holed tori になる（同一物理 site の異なる sector blocks は Q4 §6.3 の rounding で分離）。その数は orientable P の genus 以下、nonorientable P の floor((crosscap−1)/2) 以下。この主張は4以上の ports を持つ単一成分を genus1 とみなしていない。compact P に対しては MULTI-PORT と組み合わせられる。

## 11. 正方形―正八角形：実在 D-core と可視回転の追加剛性

### 11.1 可視回転の位数を4へ改善

Q3 O4-SINGLE-CIRCUITS では square の4 full sides は各1 cross unit interval と a_scale−1 の same-cap interval。octagon の4 cross sides は交互の辺。残る4 octagon sides も交互で same-cap pairs。square first cross side と octagon first cross side を水平とする。cross の方向は両親とも π/2 格子。square same-cap の両側方向も π/2 格子。octagon same-cap の方向は π/4+π/2 格子。orthogonal return matrix の multiplier は、preserving なら方向差（必要ならπ加算）、reversing なら方向和（必要ならπ加算）。従って全 return multipliers は μ_4。特に visible preserving subgroup C の位数は4の約数（I1 §11.1 の8より強い）。

W=6 は一 pair の対応分割（Q3 TWO-FLAT-COMPRESS/O6-COMPACT-RED）。圧縮で actual word 一致は主張しないが、二 subpair の actual affine maps は同一：両者は split point の endpoint 対応と一つの side tangent の向き対応で決まり、endpoint order も圧縮条件により同じ。2D orthogonal matrix の決定には determinant が必要だが、ここでは cap-to-cap の parity が determinant と endpoint order を結び付ける（B9 CIRANGLE の directed cap convention）。従って両 maps は同じで、圧縮 pair の map を与える。全 visible linear multipliers の μ4 制限は W=6 でも成立。さらに visible affine maps は基準 origins を固定すると全て Q(a_scale,sqrt2) の成分を持つ。W6 の split fraction はこの affine map の決定に不要。

§8.3 の uniform-sign case では local τ の整数冪が全局所群、visible factor は μ4。parent directions を含む coefficient field は Q(ζ8,τ)。mixed-sign case では §8.4 の d odd に対して全 torsion 位数は |C|d≤4d（整除関係）、local torsion generator h=f^q g^(−p) の 2-primary order は高々2。従って

    order(h) divides 2d, d odd.

奇数 d の一様上界は得ていない。GALOIS-OFF-UNIT はこの全候補を対象とする。

### 11.2 D-on tip-free torus の CORE-LINE invariant

任意の tip-free χ=−1 compact infinite once-holed torus の D-on 型を考える。Q4 TORUS-DICHOTOMY により D connected, cycle rank1, Δ=2,R_off=0、全 unrecorded arcs は material circles。§10.4 より Ξ=2,T_thr=K、全物理資源は root/through と二 ports に尽くされる。D-collar は annulus。一意の graph core cycle を C_D とする（tree branches を除いた cycle。parallel edges を許す）。D の各 edge は外周境界回路に少なくとも一度使われる。annular regular neighborhood において tree edge の両 sides は同一 boundary component に現れるので、全 tree branches は外周側。inner boundary は C_D を一周し、各 core edge は片側記録、もう一方 material。各 core vertex では inner gap fan に接する二つの recorded straight germs の supporting lines は一致する。

最後の主張を物理資源から証明する。内点で port 無し、through 無しなら resource0、二 owner、記録 germ を共有。through 有りなら resource1、三 owner、二本の straight-through rays は同一直線上で、他の二 owner の material gap はその間にある。内点 port で through 無しなら resource1、三 owner、二 material germs と一本の recorded seam ray、両 recorded owners はこれを共有。port と through が同時なら resource2、四 owner、二 circular germs と二 collinear straight-through rays。外周は tip-free なので全 exterior root が flat、両 exterior rays は同一直線上（port の有無によらない）。exterior added cut は d_D=1 の leaf で core には現れない。余分な branch resource は Ξ=2 により存在しない。従って全 core vertices で一本の無向線 ℓ_z が定義できる。

局所中心 c_z は Q4 §6.2 の実在輸送点。core の material endpoint は中心と異なる（positive-radius arc）。vertical core edge の実在 owner motion は ℓ_z と c_z,z をそれぞれ partner に輸送する。vertex gap fan の両側でも ℓ_z は同一、c_z は物理 site で同じ。従って core cycle 全体で

    κ = |<u_z, z−c_z>| / |z−c_z|          (CORE-LINE)

は一定（u_z は ℓ_z の unit direction、符号任意）。特に κ=0 が一箇所で成立すれば全記録支持線が local material circle の接線。

一箇所の exterior port 又は internal through-port は Q4 §6.6/I1 PORT-CHARGE の接線条件から κ=0 を強制する。κ=0 の場合、両 ports の large owner sign は disk-side +。内点 port でも tangent line 上の他の recorded germs は円板外にあるから、二円弧の内側 sector は large owner に属す（他 owner の seam germ が内側に無い）。Q4 の material 大 edge に沿う side-sign parity から両 ports は異なる placement に必要。

さらに 2-flat tip-free torus で両 flats が同一 cap の true roots なら、κ=0 は不可能。二 roots とも core 上で、一側 material germ を持つ。接線なら circle center は凸親の inward normal 側にある。同一 cap の二つの actual return endpoint paths の affine maps は（その flat における）inward side を outward side に送る。理由：owner steps 数偶数、ordinary seam switches 数奇数、各 owner map は owner interior side を保ち、ordinary switch は反対にする。従って一方の inward center を他方の outward center へ輸送するが、実在 center は両方 inward、矛盾。これは return path の actual word と中心輸送を使う。

結論：
- W=6 D-on で exterior port 又は through-port があれば全 D-core tangent、両 ports 異なる placements。
- W=6 D-on で2 flats が同じ cap の true roots なら、ports はともに内点 nonthrough、core angle κ≠0。少なくとも一方が exterior port の型もこれで排除する（Q4 は両方が同一cap exterior の場合だけを排除していた）。
- W6 の両 flats が true roots かつ別 cap なら、各 cap の2物理資源から root1を差し引いた1が port に尽くされるので各 cap に1 port。D-on/off の双方で成立。

CORE-LINE は中心が親内部にあること、円板同士の非重複、一 owner 一横断を意味しない。LOCAL-CONE の全条件を導いたとは言わない。W4 tip-bearing では split tips と余分な枝が記録支持線を非collinear にするので、同じ κ の全 core 不変性を無条件に主張しない。

### 11.3 W6 の全資源配置の厳密式

P tip-free,w=2,χ=−1 なら ANGLE/EULER より各 level resource p=q_P=2。各 cap i の true roots J_i、selected through T_i、port count A_i を数える。§10.3 の site-by-site inequality が global equality Ξ=2,A_ports=2 を達成するので、各 level でも

    J_i+T_i+A_i=2,
    A_S+A_T=2,   T_S+T_T=2−(J_S+J_T).        (W6-LEDGER)

D-off ports は distinct interior trivalent で through なし、D-on port が root/through と一致しても追加 unit として数える。added-cut→through map は actual singular paths の全単射。従って余分な selected through、余分な内部分岐資源はない。両 flats が同一 cap true roots なら反対 cap に両 ports（D-on/off の双方）。両 flats が別 cap true roots なら各 cap に1 port。added cuts がある場合にはその singular path が終端する cap に T_i が課金されるので、圧縮 pair の形だけで T_i の所属を決めてはいけない。

### 11.4 円弧曲率の owner vector（新しい不変量）

§8 の唯一の compact torus の active material theta を用いる。親側の局所符号を基準にして、実在三 edge paths E0（large）, E1（第一 small）, E2（第二 small）を同一 split node A から他方 B へ向ける。各 path は congruence steps と ordinary switches の列。owner i を S→T に通過する回数から T→S の回数を引いた Z^k ベクトルを V_j とする。E0,E1,E2 は同じ two placements に始終するため V_1−V_0,V_2−V_0 は loop abelianization（sum coordinates0、F^ab の自然な表現）。Q4 の f,g の owner words はそれぞれ E0 を逆に閉じた E1,E2（基点変更による共役は abelianization に影響しない）。よって

    [f]_ab=V_1−V_0, [g]_ab=V_2−V_0.

各 material base interval は一つの owner congruence edge に対応し、円弧の signed curvature integral をその owner の positive boundary direction に対して取る。disk-side owner なら +angle length、outside-side なら −angle length。congruence step は sign を保ち（鏡映時も正向きの境界順を反転して比較）、ordinary switch は sign を反転する。step ごとの placement crossing direction も交互に反転する。従って edge path 内の curvature sign は、固定符号 ε_j とその owner crossing direction の積。split node A の large owner と two small-side owners は円弧の反対側にあるため ε_1=ε_2=−ε_0。各 edge の arc angular lengths は L_ang,x,L_ang−x。

各 owner のこの active theta からの signed circular curvature の総和を C_i、vector を C とすると

    C = ε_0 (L_ang V_0−x V_1−(L_ang−x)V_2)
      = −ε_0 (x [f]_ab+(L_ang−x)[g]_ab)
      = −ε_0 (p x+q(L_ang−x)) v.             (CURVATURE-VECTOR)

最後の式は TORUS-AB を使い、v を sum-zero Z^k に埋め込む。これは角度を arbitrary Jordan arcs に付与したものではなく、実在円弧 material だけの通常曲率である。D-on/off の両方、鏡映混在にも成立。whole-circle components は Q4 の original marks で proper intervals に分けてから数える。active theta 以外の finite whole-arc cycles があればその曲率は C に含めない。

uniform-sign case では ANGLE-WIND により C=±2π n_w v, n_w∈Z\{0}。v primitive, sum v_i=0 なので少なくとも一 owner の active material curvature≥2π、別 owner は≤−2π。各 base arc は proper で角度<2π、従って両 owner に少なくとも二本の同符号 material arc occurrences が必要。**active material が各 owner に一つの proper circular arc しか持たない型は不存在**。また全弧角 L_ang が有理π倍の型も §8.3 で排除済み。

mixed-sign case では p x+q(L_ang−x) は h の有理π angle lift で、非零（零なら α/β 有理）だが 2π 整数倍とは限らない。これは local torsion order の追加制約に依存する。

物理 parent area から直接評価できる形：円弧の oriented double-area integral は det(c,z_end−z_start)+R_radius²·signed angle（通常の円弧の積分）。active theta の全 arc radius は同じ（等長輸送）なので各 owner の angular area part は R_radius² C_i/2。D-on の非記録弧がこの active material 全体である場合には、直線 shoelace 部・anchor endpoint 部とこの項で owner area を表せる。D-off の nonmaterial gaps は任意 Jordan、そこに line/circular area integral を仮定しない。全 owner の C_i 和は0、よって parent の総面積に angular part は現れない。これ単独で個々の owner area や radius を有界化できない（anchor 部が符号付きであるため）。

この不変量は「局所円弧交換の角度関係」と「各 owner に必要な実在円弧数」を結ぶ。位相指数の一様上界や、同一 owner の全 material arcs が一つの transported center を持つことは導いていない。


## 12. 余剰3,4の追加定理

### 12.1 ODD-STRICT-LOW4：より深い負Euler成分の排除

定理：H>g、少なくとも一親が odd、s≤4 なら、Σ_(P nondisk)(−χ(P))≤1。特に負 Euler 成分があれば唯一の χ=−1 成分であり、他は disk, annulus, Möbius band のみ。負成分が一穴 orientable torus 以外なら Q4/T5 により同数同実在運動で多角形化できる。

証明。D0=s+2≤6。F2≥6 なら F1=F3=0 しかなく、全 nondisks tip-free となり R'≥2 に矛盾。F2=4 の場合 F1+F3≤2。以下これも排除する。

(a) mixed-tip component がある。全 tips が disks にある場合、H>g による mixed disk weight strict surplus から F1>0、nondisk は tip-free だから F3≥R'≥2、矛盾。nondisk に tips がある場合、mixed nondisk ならその weight>1、mixed disk しかなくてもその strict surplus と tip-bearing nondisk weight≥1 が加わって F1>1。I1 J4 の odd-rim mixed-tip 条件より F3≥1、再び矛盾。

(b) mixed-tip component がない。H=A(m)+A(n) なので α=A(m),β=A(n)。I1 §4.3 同様、各局所量 ω_P+w(P)−2χ(P) は非負偶整数。nondisk では ω+w≥2（pure odd w は ω≥1、pure even w は ω≥2、tip-free は w≥2）。F2=4 かつ D0≤6 のため、nondisk はただ一つ、χ(P)=−2、ω+w=2。他は全て disks、局所量0。

さらに F1+F3≥2 はその唯一の nondisk の資源で既に使い尽くされる：tip-free なら R'≥2、pure even なら ω≥2、pure odd なら ω≥1 に加えその境界回路群に少なくとも一つの odd terminal return 又は odd flat-only circuit がある（全 w が odd、cross terminal path はない）。この追加 return/circuit は pure disks の支払い u と重ならない。従って 2I=0。mixed-tip group がないので X_c=0 でもある。N は二 cap components。唯一の nondisk P は両方に接する必要がある。

no-cross なので各 cap j の refined flats 数 W_j≡j mod2。cap の全 tips が pure disks にある場合、それらの disks の w の和は j mod2 になる（各 pure group の parity は w≡r−2r/j mod2、全 r=j）。その cap における P の boundary flats は従って even。P が pure-tip-bearing なら、反対 cap の全 tips は disks 上にあり、P が反対 cap に接するためにはそこに少なくとも2 flats が必要。しかし ω≥1、ω+w=2 から w≤1。P が tip-free なら両 cap の全 tips が disks 上にあり、両 cap でそれぞれ最低2 flats、合計4必要だが w=2。矛盾。

以上 F2=4 も不可能。F2≤2 が得られた。□

**C12 への系。** (3,5),(4,5) の4ピースはともに s=4、H>g、odd rim を持つ。従って階数3以上の補曲面および複数の負Euler成分は存在しない。未処理は唯一の χ=−1 一穴 orientable torus（他成分は非負 Euler）である。§8 の「他はすべて disks」という条件はこの系から直ちに得られないので、その位相結論を無条件にここへ転用しない。

### 12.2 ODD-LOW3-DIRECT：余剰3の同一向き運動多角形化

定理：s=3 の Jordan 証人が全 owner motions 同一 determinant なら、同数・同実在運動で多角形化できる。より強く、s=3 で一穴トーラスが存在するなら、必ず実在の orientation-reversing same-cap exterior return がある。

まず s=3 の parity は両親 odd、H=g≥3 (g odd) を強制する。両 even、又は一方 even なら B even。両 odd でも H=2 なら B even。D0=s+2=5。

F2≥4 は不可：F2≥6 は数値的に不可。F2=4 なら F1+F3≤1。全 tips が disks 上なら R'≥2。nondisk 上 tips かつ mixed component なら F1≥1,F3≥1（J4）。mixed component がない場合は pure nondisk 又は tip-free nondisk の局所 ω+w−2χ≥2−2χ から D0≥6。従って F2≤2、残る負成分は唯一 χ=−1。非トーラス三位相は既知多角形化。

その P が一穴 orientable torus と仮定。F2=2, F1+F3=3。

全 groups pure とすると両親 odd なので各親全 tips が一 pure group に入る。tip-free P なら F1≥g−2≥1、F3≥R'≥2。等号には g=3、両純粋 group が disks、I=0、その他 nondisk なしが必要。P が pure-tip-bearing なら F1≥g−1≥2、F3≥1（その w は odd、追加 odd return）、等号には g=3、他方 pure disk、I=0、その他 nondisk なしが必要。どちらも X_c=0, I=0 で N は二成分だが、全 complements が一境界なので X をつなげない。よって mixed groups があり、両親 odd なので pure groups は一つもない。

ANGLE により mixed group の割合は等しく (r/m=v/n) で ω=g r/m は正整数（half-difference は奇数分母なので不可）。u=0、F1=g−t。

- P tip-free の場合：R'≥2 より F1=0 又は1。F1=1 なら F3=2、X_c=t,Y=I=Σ=0、全 circuits は P の唯一の even circuit、SAT-PARITY に矛盾。F1=0 なら全 tip groups は g 個の primitive mixed disks。他の tip-free nondisk は R' を更に2消費し不可能。F3=3。
- P mixed の場合：F1≥1,F3≥1。F1=2 なら F3=1 は全て P の extra crossing に使われ、Y=I=Σ=R'=0、SAT-PARITY に矛盾。F1=1 なら g 個の primitive mixed groups、うち g−1 disks。F3=2、他の tip-bearing nondisk は weight budget により、tip-free nondisk は R' budget により不可。

どちらも N connected、その他 disks、X_c≥g、I=0、o=0（tip-free P のみ唯一の even circuit）。残りの1単位の選択は X_c=g+1 又は Y=1 又は Σ=1。X_c=g+1,Y=0,Σ=0 なら SAT-PARITY により両親 even、不可。Y=1,X_c=g,Σ=0 なら全 linked components の x は2なので X_c は even、不可。従って

    X_c=g, Y=0, Σ=1, I=0, o=0.

ただ一つ exceptional row component F_* が σ=1、しかも X_c が odd なので F_* の x は odd。他成分は x=0,2 で各 rim の row 数は even。F_* では 2d+x+z=3。x=3,d=z=0 なら b=c,o=0 の J-ROWS pin equality が各 rim row 数 even を要求するが、各3 rows で矛盾。x=1,d=0,z=2 なら同じ rank equality により各 rim row 数 even、全 rim 数も even となり矛盾。残るのは

    x=1,d=1,z=0, ℓ_m=ℓ_n=1, b=c+1, q_F=2c+2.

**二-row exceptional component の実在運動制約。** P mixed なら c=0。P tip-free でも F_* が唯一の even circuit を含まなければ c=0。c=0 なら row graph の edges は2本、連結性より cross edge と same-row loop（全 cross では row 長が等しいため不可）。loop は長辺 row にあり、cross 長 M、loop 各 occurrence 長 (L−M)/2、L>M。2 loop intervals は隣接するか cross interval を挟む。loop が同一 row の反対順 endpoint matching なら、隣接時は flat singleton circuit、離れている時は両 row tips を直結する same-rim return を作る。いずれも c=0, x=1, y=z=0 に反する。従って loop intervals は同順 matching。

P tip-free の even circuit が F_* にある場合 c=1、q_F=4。circuit 長は w=2 又は4。w=2 の場合 Q3 TWO-FLAT-COMPRESS で対応区間の二分を戻す。他の terminal paths, X_c,Y は保存され、q_F の総和が2減り c が1減るので Σ=1 が保存される。上と同じ two-row exceptional component に帰着する。圧縮された一対の affine maps は元の二対の actual maps と同一である：共通分割点の像、同じ方向の接線対応、cap-to-cap parity から determinant も一致する。このため圧縮後の反転 affine return は元の実在 return にも現れる。圧縮 word 自体を実在化する必要はない。

w=4 の場合、F_* の全4 flats は唯一の circuit にあり、2 terminal cross paths はともに zero-flat。両端が full tip-tip である cross pair は L≠M により不可だから、別々の cross edges が必要。a=ℓ+b−1=3 より残る1 edge は loop（全 cross は長さ矛盾）、長辺 row に属す。各 row の両 tips は異なる cross intervals の端点にあるため、長辺 row の2 loop intervals は中央で隣接。反対順 matching は中央 flat singleton circuit を作るため不可。ここでも同順 matching。

同一 cap、同一 full side 上の同順で異なる二区間への exterior return の actual isometry は、その接線の向きを保存し、inward side を outward side に送る（owner steps は偶数、ordinary seam switches は奇数）。従って determinant −1（さらに同一支持線上の異なる区間なので非零並進を伴う glide reflection）。全 owner motions が同一 determinant なら偶数 owner steps の積は +1 であり矛盾。

以上、s=3 で同一向きなら一穴トーラスは不可能、残る負成分は既知多角形化。□

この結果は s=2 の両偶数辺 H=g の残存型を解いたものではない。また s=3 の混合鏡映証人では、例外 row の glide reflection が実在することを示しただけで、その全候補を排除したわけではない。

## 13. 結論と未解決箇所

Round 01 の s≤1、s=2,H>g と本稿 ODD-LOW2 を合わせると、s≤2 の一般命題でなお残るのは両親 even、H=g、s=2 の唯一一穴 orientable torus のみ。LOW2-GCD-PROFILE はその全外周 inventory を与えるが、実在語の一様長さ上限、odd torsion の上限、固定運動又は運動変更による同数多角形化は未確立。§8 の位相格子条件は abstract torus basis と実在交換語を区別して導いたものであり、Laurent 方程式の全語一括排除ではない。

(4,8) の W=4,6 の D-on/off はなお未完。W6 では両 port の位置予算を level ごとに飽和させ、D-on core の一定角度条件まで得た。D-off に全未記録弧円弧性を仮定しない。LOCAL-CONE の全仮定が自動的に成立することも証明していない。位相生成元の代数性と OFF-UNIT は新たな候補排除だが、単位円上の代数的非根の unity 一般を排除するものではない。

C12 の現在の閾値同値性解決数は 7/12 のまま。未解決5組は次の通り：

| 対 | s | 本稿の進展 | 4-piece 閾値 |
|---|---:|---|---|
| (4,8) | 2 | 全残存 profile、primitive 位相、torsion・Galois・W6 物理資源・曲率ベクトル制約 | 未解決 |
| (3,5) | 4 | ODD-STRICT-LOW4 により負成分は高々一つの χ=−1、非トーラスは多角形化 | 未解決 |
| (4,5) | 4 | 同上 | 未解決 |
| (3,6) | 6 | 一境界負 Euler 数/局所 port の一般予算を利用可能 | 未解決 |
| (4,6) | 6 | 同上 | 未解決 |

新たな4ピース不存在を主張しない。(4,8) の既存範囲 4≤d_J≤d_poly≤5 も更新しない。残存トーラスが実際に存在するか、又は固定運動多角形化に失敗しても運動変更で同数多角形化できるかは別問題である。

次に優先する課題は、§7 の二種類の exterior inventory のもとで §10 の ENDPOINT-ROW を D-core と material theta の owner-index vectors に同時適用し、§8 の primitive 整数直線と §11.4 の曲率ベクトルを物理 owner occurrence 数へ落とすこと。特に四 owner の同一向きの場合、正負それぞれに2π以上の active curvature が必須なので、その物理円弧本数を実在 graph から上界評価できれば排除へ進める。混合鏡映は torsion の奇数部分が別途必要。D-off の非material gaps については独立に扱う。

本稿は固定入力に基づく紙上の数学研究である。新定理の証明は上に記したが、Lean 形式化、第三者査読、既存全固定入力の再監査、全語・全幾何候補の有限列挙は実施していない。
