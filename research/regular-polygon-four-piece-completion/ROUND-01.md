# 異なる正多角形間の4ピース分割合同の完全分類 — 独立研究 Round 01

2026-12-14 JST

## 0. 結果と到達範囲

**C12 の完全分類には未到達。新たに存在・不存在が確定した対は0組。** 本ラウンドは閾値同値性の解決数を成果指標としない。次の不存在証明は、いずれも任意の非退化閉 Jordan 円板、個別の平面等長変換（鏡映可）、厳密閉被覆、各配置で内部の対ごとの素性という元のモデルで成立する。

- **TR8-NC**：正三角形–正八角形の4ピース証人において、外周帰還がすべて同じ親に戻ることは不可能。全ての外周平点数 W に対する排除。
- **TR8-W3**：同対で W=1 は不可能。W=3 は二本の cross、長辺残余長 L−1 の対、一辺上の長さ L/2 の self-pair に限られる。唯一の残存補曲面は disk と非恒等回転ホロノミーを持つ annulus であり、元のピースは多角形である。この型の実在性自体は未決着。
- **TR8-W7-2**：同対で W=7、tip-free 補曲面が2個という場合は、cross の有無によらず不可能。
- **SQ7-NC**：正方形–正七角形の no-cross 証人は W=1 の特定の混合環帯型、または W=5,7 の二つの正方形半頂点 disk と対向する真の外周根を持つ型だけに限られる。特に W=3 の全 no-cross 型は不可能。証明では既存の実在直角扇形追跡を七角形に移植し、新たに半頂点 disk の T 字包含障害を使う。
- **N9-ADJ**：正三角形–正九角形の既存 A/B1/B2 残存型において、直接 cross を持たない unsplit 三角形頂点 owner が二本の九角形全辺を所有するなら、それらは隣接する。B2 で X owner が全辺を一つも持たない場合、九角形側の三つの外周 owner は連続した辺ブロックをなす。

上記は証明済みの部分型の排除・縮約であって、対の不存在に数えない。多角形4ピースの全実現可能性判定、厳密な新4ピース構成は完成していない。数値探索の不成功を証明として採用しない。

## 1. 固定入力・記法

指定された以下の固定入力を読み取り、必要箇所を使用する。旧研究の紙上定理は前提とし、全面再監査・Lean 形式化は行わない。

| 略号 | 固定 SHA | ディレクトリ（research/ 以下） |
|---|---|---|
| F | dd41af06f2272c5a594d47b7d56f4ff2092e84be | regular-polygon-four-piece-classification |
| B1–9 | cc67fc2ec9411ba628c603bdaa72fcf87f6041da | regular-polygon-dissection-bounds |
| C1–3 | 2f7c7e546cf7ef506cc49b1693ab7b5e91772cb3 | regular-polygon-dissection-constructions |
| T1–8 | f38a5fa05cf49110997a1d8f084502750e80b929 | regular-polygon-dissection-theory |
| R1 | 12b13d8df737b21c76751b9fd799f0143ebd64c5 | regular-polygon-dissection-resolution |
| M1 | a9a3dd382a01bd0a328a8d2ae929c2666c2dad78 | regular-polygon-dissection-minimum |

特に R1 の固定入力である [Q1–4](https://github.com/tara-sooo/math/tree/5ac498213e53b94b27ab53289c4eb70764532325/research/regular-polygon-dissection-equivalence) の [Q2 §§2–4](https://github.com/tara-sooo/math/blob/5ac498213e53b94b27ab53289c4eb70764532325/research/regular-polygon-dissection-equivalence/ROUND-02.md) TH38-POLY, SH47-POLY の証明に含まれる負 Euler 補曲面の全排除を利用する。単なる閾値同値性より強い、元の任意 Jordan 証人に対する必要条件である。

以下の B, T は上表の SHA における ROUND-nn.md、F は PROOF.md とする。主な参照先：

- [B1 §1](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-01.md)：有限外周帰還、ANGLE/EULER、物理分岐資源。
- [B2 §2](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-02.md)：DFA_min, TF, SCV, TFL。
- [B3 §1](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-03.md)：BETA, CB。
- [B6 §5.2](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-06.md)：four-right-angle lemma。
- [B9 §3.1](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-09.md)：CIRANGLE。
- [F 定理2](https://github.com/tara-sooo/math/blob/dd41af06f2272c5a594d47b7d56f4ff2092e84be/research/regular-polygon-four-piece-classification/PROOF.md)：disk と非恒等回転 annulus に対する全記録多角形性。
- [T4 §5](https://github.com/tara-sooo/math/blob/f38a5fa05cf49110997a1d8f084502750e80b929/research/regular-polygon-dissection-theory/ROUND-04.md)、[T7 §6.3](https://github.com/tara-sooo/math/blob/f38a5fa05cf49110997a1d8f084502750e80b929/research/regular-polygon-dissection-theory/ROUND-07.md)：九角形の全辺所有と X disk の直接 cross 排除。

m を長辺親、n を短辺親とし、短辺を1、長辺を L とする。P は補曲面、t,v は両親の元の頂点数、w は refined flats 数、p,q は両配置の物理分岐資源、χ は Euler 特性。

    δ = 2t/m − 2v/n = q−p ∈ Z
    p = (t+v+w−δ)/2 − χ
    q = (t+v+w+δ)/2 − χ
    Σp = Σq = 6
    2Σχ = m+n+W−12,    W = Σw.

各真の外周根（元の頂点でないものも含む）は所属 P の対応親の資源を最低1消費する。added flat は true root である必要はない。全区間は正長で固定点のない対合によって等長な二つずつに対をなす。

以下では (3,8),(4,7) の両方で m+n=11、Q2 により χ≥0 である。D を disk 数、g を tip-bearing 補曲面数、h を tip-free 補曲面数とする。tip-free P は disk でなく w≥2 の偶数。従って

    W = 1+2D,  D≤g≤3,  W∈{1,3,5,7}.

no-cross の場合、N は両親の外周帯に対応する2成分からなる。一つの境界回路を持つ disk または Möbius band は純 cap である。両 cap を結ぶ混合環帯が少なくとも一つ必要（全貼り合わせ曲面の連結性）。各混合 tip-free 環帯には両親から1個以上の flat が必要である。no-cross では各親の辺数＋その flat 数が偶数。

ここで pure-tip と pure-cap を区別する。例えば (0,7) の補曲面は七角形 tip だけを持つが、正方形 flat を持つことはあり得る。ただし no-cross の disk は pure-cap でなければならない。

## 2. 正三角形–正八角形：no-cross 全排除（TR8-NC）

Q2 §3.1 の L²=8(1+√2)/√3>9 と D_oct²=4+2√2<7 より L>3 かつ L>D_oct。三角形の相異なる二頂点は同一 owner に属せない。各開辺に少なくとも一つの true root が必要なので W_T≥3。

ANGLE は t∈{0,3}, v∈{0,4,8} を強制する。全三角形 tips は一補曲面に属す。no-cross の triangle disk は純 cap (3,0) で w odd≥1、その全 flats は三角形側にある。資源 p=(w−1)/2 なので、この disk が存在すると三角形 open roots の総数 B_T は

    B_T ≤ W_T−w+(w−1)/2 = W_T−(w+1)/2.       (TR8-ROOT)

no-cross では W_T odd, W_O even。以下で T は三角形、O は八角形を表す。

### 2.1 W=1,3

W=1 は W_T≥3 に矛盾。W=3 なら D=1, W_T=3, W_O=0。triangle disk は TR8-ROOT に反する。半八角形 disk (0,4) は w odd≥1 を八角形側で消費しなければならないので不可能。全八角形 disk (0,8) なら全八角形 refined vertices がその disk に属す。他の補曲面は八角形側の頂点を持てず、混合環帯がない。矛盾。

### 2.2 W=5

D=2。

triangle disk があれば、W_O≥2 の場合は W_T≤3 で TR8-ROOT 矛盾。W_O=0 なら他の disk は全八角形 disk でなければならず、前節の連結性矛盾。

triangle disk がなければ二つの八角形半頂点 disk が必要。それぞれ w odd≥1 を八角形側で消費する。W_T≥3 だから W_O=2 であり、八角形の全 refined vertices が二つの disk に属す。混合環帯がない。矛盾。

### 2.3 W=7

D=3。tip inventory は三角形 disk 一つと八角形半頂点 disk 二つ。三つの disk の w は odd。全ての nondisks は tip-free。最低3 flats を disks に使い、残り4以下。

混合 tip-free 環帯に属する両親それぞれの flat 数の合計は偶数である。実際、disk の flat 数の総パリティは三角形側 odd、八角形側 even。純 cap tip-free 補曲面は各親に偶数しか加えない。それぞれ W_T odd, W_O even を保つ必要がある。混合環帯が最低1個あり、両親各々に正数を必要とするので、混合環帯に全4 flats（2+2）を使い切る。

従って triangle disk は w=1、W_T=1+2=3。TR8-ROOT 矛盾。

以上により (3,8) のあらゆる no-cross 4ピース証人を排除した。□

## 3. 正三角形–正八角形：cross 残余の二つの縮約

### 3.1 W=3 の実在長さ・位相（TR8-W3）

W=3, D=1 とする。全3 flats は三角形側にあり、三つの開辺に各1個ずつ、全て true roots。八角形の全辺は whole intervals。各 long side は二分割であり、L>3 のため一本の長辺内に二本の cross は置けない。三角形の外周区間数は6なので cross 数は偶数。§2 で0を排除し、ちょうど2本、相異なる二辺から出る。それぞれ長さ1。

この二辺の noncross 残余は各 L−1>L/2 である。これらが互いに pair でなければ第三辺の別々の二部分区間と pair になるが、長さ和 2(L−1)>L に矛盾。従って残余対は固定され、第三辺は自己の二部分を pair とし、それぞれ L/2。

cross interval は全て三角形 tip を一端に持つ。三角形 tip を含む補曲面 X は八角形 tip も含む必要がある（端点所属）。従って tip inventory は X=(3,8) 又は X=(3,4), Y=(0,4)。

もし tip-free P が存在すれば、それは w=2 で、残る exceptional flat は1個だけ。Q2 §2.2 の CB より compressed cross blocks は高々1本。しかし実在の二本の cross は異なる長辺上にあるので圧縮後も二本。矛盾。従って tip-free P は無い。

X=(3,8) の場合は唯一の disk となり B2 DFA_min により不可能（T1 §4.2 の負の実共役）。よって X=(3,4),Y=(0,4) であり、一方は disk、他方は χ=0。w_X even, w_Y odd。

Y が disk なら w_Y=1 又は3。w_Y=1 なら sole triangle flat の両隣がともに cross でなければならない（Q2 §2.2(B)）。一辺上の二部分が共に長さ1となり L>3 に矛盾。w_Y=3 なら第三辺の self-pair において flat は Y、両 tips は X である。端点所属により flat は自分に対応し singleton circuit をなす。Y は八角形 tips も持つので単一境界の disk ではない。矛盾。

よって X disk、Y nondisk。二本の長さ L−1 の pair は、各片の tip が X であるから、その反対端の二つの flats は同じ group に属する。w_Y odd により第三辺の flat は必ず Y。上と同様に singleton circuit になり、Y は他の refined vertices を持つから annulus（χ=0 で二境界）。B9 CIRANGLE により singleton flat circuit の回転は半回転。F 定理2により全元ピースは最初から多角形であり、記録長は {1,L−1,L/2}。

残存台帳は正確に次の必要条件に限定される（実現可能性を主張しない）。

| X: w, p,q,χ | Y: w,p,q,χ |
|---|---|
| 0,2,3,1 | 3,4,3,0 |
| 2,3,4,1 | 1,3,2,0 |

この縮約では、実際の owner 運動を compressed return の運動と同一視しない。有限外周記録長が固定されるが、その内部反復数に一様上界を与えたわけではない。

### 3.2 W=7 で tip-free P が二つの型の全排除（TR8-W7-2）

D=3 なので (3,0),(0,4),(0,4) は各 disk。h=2 なら全ての w は最小値、disk は各1 flat、二つの tip-free P は各2 flats。後者の flats は CB の regular flats である。三角形 tip disk を X、他の二つを Y,Z とする。§2 により cross が存在する。

X の flat が三角形上にあれば X は pure-cap なので、その三つの tips と flat は cross endpoints になれない。許される長辺側の compressed block endpoints は Y,Z のうち三角形上にある exceptional flats（高々2個）だけ。二つしかなければ高々1 block（Q2 §2.2(C)）、一つ以下なら0。一方、そのような flat を一つ持つ mixed Y 又は Z disk は二つの blocks を要求する（同(B)）。矛盾。

X の flat が八角形上にあれば、長辺側の exceptional flats 数 a は Y,Z のうち triangle flat を持つものの個数で、0≤a≤2。L>3 から CB は C_b≤a。各 mixed Y/Z disk の sole triangle flat に2 blocks が接するため合計 2a incidences。a=0 は cross 無し、a=1 又は2 なら高々 a 本の全 blocks の両端がその a 個の flats にある必要がある。a=1 は非退化区間にならず、a=2 は distinct block が高々1本。いずれも矛盾。□

W=5 全体、W=7 の h≤1、W=3 の §3.1 の二台帳は本稿では未決着。

## 4. 正方形–正七角形：直角扇形の移植

正方形辺 L、七角形辺1、七角形外接円半径 R。面積等式から

    L²/R² = (7/2) sin(2π/7) > 64/25.

厳密比較：π>3, 6/7<2π/7<π/2 より sin(2π/7)>sin(6/7)≥6/7−(6/7)^3/6=258/343>3/4。従って (7/2)sin(2π/7)>21/8>64/25、すなわち L>8R/5。

### 4.1 T 字の幾何

一直線上の bar の端点を (−a,0),(b,0)、直交 stem の先端を (0,L) とし、a,b>0, a+b=L とする。この三点が半径 R の円板に入るなら、円中心 (x,y) に対して

    R² ≥ (L/2)²+y²,   y≥L−R.

第一式は bar の二端点までの距離の大きい方の二乗が右辺以上であるため。R<5L/8 とすれば y>3L/8 なので第一式に反する。従って L>8R/5 の今回の七角形にこの T は入らない。

B6 §5.2 の four-right-angle lemma を適用できる。また純 cap square half-tip disk (2,0),w=1 の p=0,q=1 の場合、二つの unsplit square 90度扇形を実在有限外周帰還で追うと、七角形側の唯一の内部三分岐点の異なる二扇形に到達する。理由は B6 §5.2 と同じ：同配置側への停止では補角270度が必要で、正方形側の資源も無い。七角形側の外周頂点も無い。残りの第三扇形は180度。外周にある追加 flat の180度 through-state も B5/B6 の実在帯追跡でこの bar に対応する。各 endpoint link の長さだけ実在する三本の腕を得る。二つの tip の間の link が stem、tip と flat の間の二つの links が bar である。stem が L、bar 長さ和が L の場合は上の T 字包含障害で矛盾する。以下でその link 長を実際に導く。

### 4.2 根と no-cross 台帳

Q2 §4.1 の SQARC より正方形 true open roots 数 B、split square tips 数 s について

    4 ≤ 2B+s.                                  (SQROOT)

すなわち各物理 root-to-root 弧は高々2 tips を含む。全 tips unsplit で B=2 なら二つの roots は対向する開辺にあり、各 owner の閉外周弧が連続二 tips を持つ。

ANGLE より t∈{0,2,4}, v∈{0,7}。no-cross の W_S は偶数、W_H は奇数。次の四つの tip inventories のみ：

    A: (4,7)
    B: (4,0),(0,7)
    C: (2,7),(2,0)
    D: (2,0),(2,0),(0,7).

w parity は A odd、B (even,odd)、C (even,odd)、D (odd,odd,odd)。
純 cap (4,0) disk の p=w/2、(2,0) disk の p=(w−1)/2。後者 w=1 の flat は added flat、二 tips は unsplit。χ=0 の (2,0) なら p=(w+1)/2、(4,0) なら p=1+w/2。SQROOT に加えて W_S のうち true root の可能なものだけを数える。

## 5. 正方形–正七角形：W=1,3 の no-cross 分類（SQ7-NC low W）

### 5.1 W=1

D=0, W_S=0, s=4。全ての square tips は split。A の一つの混合 annulus（w=1、flat は七角形上）以外は不可能：B の (4,0) は p=1、C の (2,0) は p=1 で、必要な split resources に不足。D は w≥3。tip-free P は w≥2 なので無い。A は両 cap に refined vertices を持つため混合 annulus でなければならない。これは必要型を特定したのみで、排除ではない。

### 5.2 W=3, A/B

D=1, W_S=0 又は2。A の唯一の tip-bearing P は混合 tips を持つので no-cross の disk にはなれない。tip-free disk も無いので矛盾。

B で square disk が存在する場合、w=2 なら W_S=2 を全て同 disk が消費し、p=1 しか無いので SQROOT 矛盾。w=0 なら p=0、全 square tips unsplit であり、最低二つの true open roots が必要。従って W_S=2、対向する二辺に各一つの真の根。二本の whole sides は長さ L 同士で pair となる。二本の split sides の四 proper intervals は、各辺内で self-pair 又は二辺間で parallel pair になる（片方の self-pair はもう片方の self-pair を強制する）。それぞれ端点所属から tip↔tip, flat↔flat。四つの square tips は同 disk の一回路にある。その回路の各 tip に whole flag と proper flag が一つずつ付くので、二つの長さ L の links と長さ和 L の二つの proper links が交互に現れる。B6 §5.2 と §4.1 の半径評価により不可能。

B で heptagon disk が存在し square P が nondisk の場合、W_S=0 なら (4,0) の w even≤2, p≤2 で4 split tips を支えられない。W_S=2 なら heptagon disk は w=1。残り2 flats が square nondisk に属する場合は両方 square 上、tip-free P に属する場合も両方 square 上。どちらも全 P は pure-cap であり、混合環帯が無い。矛盾。

### 5.3 W=3, C — half-tip T の排除

C の混合 tip group は disk になれない。従って (2,0) disk は w odd≥1、pure-cap なので W_S=2,w=1。p=0 からその flat A は added、二 tips unsplit。もう一つの square flat F は別 P に属する。whole long sides の個数は偶数であるから A,F は異なる二辺に各一つ。SQROOT により F は真の根、他の二 square tips は split。

square disk の一回路は二 tips と A の三頂点。A の存在する辺の proper intervals が self-pair なら A が自分に対応すると singleton circuit になるため不可能。よって A は隣の二 tips と対応し、それらは両方 square disk に属す。もう一つの辺の self-pair は、それが A の辺に隣接すると一つの tip が square disk、他の tip が別 group であり、F は square disk 外にあるのでいずれの端点順でも不可能。従って両 split sides は対向。

parallel pair の場合、A は F に対応できず、相手辺の二つの tips に対応する。その二 tips は square disk に属す。一方 F は A の辺の二 tips に対応し、両者は square disk 外。従ってこの場合も対向する二辺。

残る二本の whole sides の pair から square disk の二 tips 間の link は L。A と二 tips の二 links の長さ和は A の属する full side の長さ L。§4.1 の T が強制されるため矛盾。これは F の所属 P が混合 tip group か tip-free group かを区別せず成立する。

### 5.4 W=3, D

全 groups は w=1、tip-free P は無い。heptagon disk ならその flat は七角形上。W_S=0 は二つの half-square nondisks の p=1 に対して各2 split tips を要するので不可能。W_S=2 なら残る二つの flats は square 上、全 P pure-cap となり混合環帯が無い。

square half-tip disk の場合、その flat は added であり p=0。W_S=2 で、他に true open root 候補は1個だけ。他の half-square nondisk の p=1 から s≤1。従って SQROOT に矛盾。

以上 W=3 の全 no-cross 型を排除した。□

## 6. 正方形–正七角形：W=5,7 の no-cross 縮約

### 6.1 W=5

D=2。A は disk 数不足、C は混合 group が disk になれないので不可能。

B では両 tip groups が pure-cap disks。両親別の disk flats のパリティは square even、heptagon odd。混合 tip-free 環帯の flats は両 cap それぞれに正の偶数を必要とする（純 cap tip-free P の寄与は偶数）。従って残り4 flats は全て混合 tip-free 環帯に2+2で属し、square disk w=0, heptagon disk w=1。W_S=2、対向する真の二根、§5.2 の四直角障害により不可能。

D では三 tip groups の w odd。可能な配分は w の置換 (3,1,1)（h=0）又は (1,1,1) と tip-free w=2（h=1）。

(1) 二つの square groups が disks、heptagon group が nondisk：
- h=0 の場合、混合環帯となる heptagon group が square flat を持つ必要がある。square disk flats の合計は偶数なので heptagon group の square flats 数も正の偶数。従って heptagon group w=3、そのうち2 flats が square 上、両 square disks w=1。
- h=1 の場合、両 square disks w=1（added flats）。heptagon group の square flats 数 a∈{0,1}、tip-free P の square flats 数 b∈{0,1,2}。W_S=2+a+b even。全 square tips unsplit だから a+b≥2。従って a+b=2。(a,b)=(0,2) は全 P pure-cap、混合環帯無し。残る (1,1) は両 nondisks が混合環帯である。
いずれも W_S=4、二つの added flats と二つの真の open roots、対向する開辺上の二根を得る。

(2) heptagon group と一方の square group が disks：
- h=0 の場合、他方の square nondisk が混合環帯でなければならない。square disk w odd、nondisk w odd なので W_S even より後者の heptagon flats 数は正の偶数。従って w=3、heptagon flats 2、square flat 1、他の二 disk は各 w=1。square half disk の added flat 以外に square flat が1個しかなく B≤1。SQROOT より B=1,s=2 が必要。nondisk の p=2 であり、その1真の根＋2 split tips の3資源に不足。
- h=1 の場合、全 tip groups w=1。square nondisk の sole flat が square にあれば、tip-free P の square flats は偶数で、全 P pure-cap となる。sole flat が heptagon にあれば tip-free P の square flats は1個、B≤1。nondisk の p=1 から s≤1 で SQROOT に矛盾。

従って W=5 の no-cross は (1) の二種類だけ。

### 6.2 W=7

D=3、D inventory の三 tip groups 全て pure-cap disks。全ての nondisks は tip-free。disk flats の最小和3、残り4以下。square disk flats 合計は even、heptagon disk flats は odd。従って混合環帯の flat 数合計は両 cap 各正の偶数。ちょうど4（2+2）を使い切り、三 disk は各 w=1。W_S=4、二つの added flats と二つの真の open roots が対向する開辺にある。混合 tip-free 環帯は w=4 の一つ、又は各 w=2 の二つ。他の型は無い。

### 6.3 到達点

§§5–6 により no-cross 証人は W=1 の一つの混合 annulus、または W=5,7 の square half-tip disks が二つで真の根が対向する型に限られる。後者では二つの added flats と真の二根を区別する必要がある。§5.3 の全長 L の stem を仮定してはならない。W=5,7 のこの残存型および cross を含む型は本稿では実現性未決着。

なお、W=5,7 の対向根型では二つの真の根間の二本の閉外周弧が別 owner に含まれ、各 owner の像の凸包は七角形に含まれなければならない。これは任意 Jordan に対する必要条件であるが、単に L×L/2 の長方形の包含だけでは一律排除できないため、証明には用いない。

## 7. 正三角形–正九角形：全辺所有の局所強化（N9-ADJ）

T4 §5.5 THREE-SIDE の proof をそのまま出発点とする。固定 A/B1/B2 inventory の triangle-tip owner は60度 wedge に含まれ、九角形頂点を高々4個しか含まない。apex の像が九角形 tip でなければ高々3個。像が九角形 tip の場合にも四つの**他の**九角形 tips を含むことは不可能である（20度の ray spacing と、既に固定した実在 reach が二つの wedge boundary rays 上の chord 長を許さない）。従って4個含むならそのうち一つは apex 自身。

unsplit triangle-tip owner が相隣らない二つの whole nonagon sides を含むと仮定する。それらは計4個の相異なる tips を含むので apex はその一つ、かつどちらかの辺が apex に接する。unsplit であるから apex 近傍の owner は正確な60度 wedge。像は九角形内に含まれ、九角形の辺を apex から含む以上、その辺の ray はこの wedge の境界 ray に一致する（辺方向は九角形の支持直線上であり、wedge の内部方向にはなれない）。実在物理 reach が辺の長さ1に等しくなければならない。reach<1 ならその辺全体を所有できず、reach>1 なら九角形の支持辺の先へ owner がはみ出す。ここでは T4 の reach が真の根までの初期線分であって追加分点までの長さではないことが重要である。

従ってこの unit reach は直接 cross である。ゆえに、直接 cross を持たない unsplit triangle-tip owner の二つの whole nonagon sides は必ず隣接。THREE-SIDE と併せてその全辺所有数は0,1又は連続する2本。これは split tip の owner に無条件に拡張しない。□

適用：
- B1 の unsplit non-X tip Z、および B2 の Y,Z は reach (l,s)（T4 §5.3）で、直接 cross が無い。
- X disk の nonagon internal branch 型では両 X cross が間接である（T7 §6.3）。よって X にも適用可能。
- B2 で X owner が全辺を所有しない場合、T4 §5.8 から残る三 owners の全辺数は2,2,5。上の結果により最初の二つは各連続2辺、第四 owner の5辺は元の T4 で既に連続と証明済み。したがって三 owners の外周は各一つの連続ブロックである。各 whole side に owner が一意であることから、真の外周根はこの三ブロック境界の3 tips に限られる。同一 owner が連続二辺を含む tip に別 owner が接することができない理由：有限物理グラフではその別 owner の非退化局所扇形の両側に同一 owner が必要となり、当該 owner の Jordan 境界円の局所連結な一つの弧という性質に反する。従って非分割 tip である。

この結果から B2 全体、または X の外周を持たない型全体の不存在までは従わない。annulus の word 長や回転パラメータを有限と仮定していない。

## 8. C12 全体の実際の確定状況

d_J は元の Jordan モデルの最小数。固定入力 B9, T8, R1, M1, C1–3 の既知範囲を保持する。upper の一部は固定原稿が採用する構成カタログ上界であり、本ラウンドの新構成ではない。

| 対 | 4ピース存在・不存在 | d_J の既知範囲 | 今回の実質的差分 |
|---|---|---|---|
| (3,4) | 存在（Dudeney、既解決） | 4 | — |
| (3,5) | 未確定 | 4–6 | 新しい終端証明なし |
| (3,6) | 未確定 | 4–5 | 新しい厳密構成なし |
| (3,8) | 未確定 | 4–7 | §§2–3：no-cross 全排除、W=3 具体縮約、W=7 h=2 全排除 |
| (3,9) | 未確定 | 4–8 | §7：全辺所有の隣接性 |
| (4,5) | 未確定 | 4–6 | 新しい終端証明なし |
| (4,6) | 未確定 | 4–5 | 新しい厳密構成なし |
| (4,7) | 未確定 | 4–7 | §§4–6：W=3 no-cross 排除、他 no-cross 型縮約 |
| (4,8) | 未確定 | 4–5 | 新しい終端証明なし |
| (4,10) | 未確定 | 4–7 | 新しい終端証明なし |
| (5,6) | 未確定 | 4–7 | 新しい終端証明なし |
| (6,8) | 未確定 | 4–7 | 新しい終端証明なし |

存在1、不存在0、未確定11（C12 内）。C12 外の既存下界は変更しない。

(3,8) は cross 残余が残り、(4,7) は W=1,5,7 の no-cross 残余と cross 残余がある。(3,9) の角度・全辺所有の制約も全ての実際の内部配置を矛盾に導いていない。他の八対については固定成果の確認に留まり、一般の4ピース不存在を主張しない。

特に既知の同数多角形化は、全ての可能な多角形ピースの辺数が一様有界であることを意味しない。そのため限定的なグラフ・角度・運動族の不可能性を対単位の下界に昇格させない。今回の各排除は有限整数台帳と厳密不等式および既存の実在帯追跡から成る紙上証明なので、再現コードは必要としない。未実行の網羅的代数判定や数値フィットの失敗を証明として記録していない。

## 9. 保存

新規独立ブランチ research/regular-polygon-four-piece-completion の基点は指定 M1 の a9a3dd382a01bd0a328a8d2ae929c2666c2dad78 とした。上流の全固定研究は変更しない。Context も変更しない。本稿は完全分類に至らなかった Round 01 の部分成果を保存するものであり、研究目的を達成済みとするものではない。
