# 正多角形の最小分割合同 — 外部証明手法との統合研究 Round 02
## 0. 成果と範囲

2026-12-14 JST。任意閉 Jordan 円板、厳密閉被覆、内部の対ごとの素性、個別平面等長変換（鏡映可）。新しい結果は固定入力の紙上定理を前提とする数学的証明であり、第三者査読・Lean 検証は行わない。

**ODD-LOW2:** 少なくとも一方が奇数辺の異なる正多角形では、余剰 s≤2 の任意 Jordan 証人を、同数・同実在運動で多角形化できる。H=g の未処理分枝を含む。特に B=m+n+6−H≡2 mod4 で一方が奇数なら、K=ceil(B/4) での閾値同値性が成立する。下界達成時は最小値同値性も成立する。

**TORUS-CHARGE:** 各一境界負 Euler 補曲面に対して、Euler 欠損に加え少なくとも2単位の角度/row 資源を必要とする。無限円弧交換を持つ一穴トーラスが h 個なら s+2≥4h。少なくとも一方が奇数辺で h≥1 なら s+2≥4h+1。これは任意 k の資源評価である。

**LOW2-GCD-PROFILE:** s=2,H=g で多角形化の未処理一穴トーラスがあれば、負成分は唯一で χ=−1、その他すべて disks、N 連結。さらに g=A(m)+A(n) の境界も含め (§7)、両親 even、すべての tip-bearing complement は primitive balanced (m/g,n/g) であり、torus tip-free なら W=g+2、tip-bearing なら W=g。後者の外周 pairing は全て長辺側だけが分割され、g/2 個の4-row trees と、残りの whole-side pairs に限定される。前者は必ず同じ外周型の1対の区間を対応分割したもの (§7)。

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

nonorientable capped surfaces の form は alternating と仮定せず nondegenerate symmetric として扱う。N disconnected では H^0 relative sequence の correction が必要であり、この形では主張しない。

特に補曲面が h 個の one-holed tori と disks のみなら r≤h、TOPO-CHARGE より

    r ≤ h ≤ floor((s+2)/4),
    odd rim and h≥1: h ≤ floor((s+1)/4).

これは一般の高階数を直接有限同期する定理ではないが、局所円弧交換数・genus と位相自由度の同時制約である。鏡映を含む場合、r は基準 chart の全 multipliers の additive phase lattice rank であり、pure rotation subgroup の rank 以下と誤って述べない（rotation rank は r 以下）。

