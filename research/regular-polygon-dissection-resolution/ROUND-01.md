# ROUND-01 — 正多角形分割合同：研究経路の再統合と終端証明

2026-12-14. 任意の非退化閉 Jordan 円板、個別の平面等長変換（鏡映可）、厳密閉被覆、内部の対ごとの素性という固定モデルを維持する。境界正則性・可測境界長・有限内部直線化を新たに仮定しない。

## 0. 結果と到達範囲

**C12 の4ピース閾値同値性は依然 7/12。新たな対単位の解決、4ピース構成、一般の無条件同値性定理は得られなかった。** 以下の新しい結論は、固定入力の有限外周帰還・Euler・角度・低位相多角形化定理を前提とする。

- **SP-EXTERIOR-RED**: (4,5) の4ピース固定運動多角形化における未処理証人は、唯一の orientable once-holed torus と disks のみからなる補曲面分解に縮約される。N は連結、正方形の4頂点は必ず二つの補曲面に2個ずつ属する。正方形の全4頂点が一つの補曲面に属する型は、未処理トーラスを含む証人としては不存在。円弧交換を仮定した有限列挙ではなく、外周だけを有限列挙し、任意 Jordan 内部を含む必要条件の矛盾を証明する。
- **SP-FILTER**: 残存型の外周データを7種の台帳に分類し、全配分・全外周区間対・両端点対応・実根の可能な部分集合について厳密な有限検査を実施。A,D,E の全候補と B,C,F の一部を排除した。非零件数は実在証人ではなく、必要条件を通過したデータである。残存型全体を排除していない。
- **TP-TWO-PATH-10**: (3,5) の pure-tip の残存2型において、トーラスの二つの対応根を結ぶ二本の実在端点帰還語の長さの和は少なくとも10。角度・物理資源・端点所有者・トーラス境界のアーベル化を結合する。単独でトーラスを排除しない。
- (3,6),(4,6),(4,8) も含めて、既存結果の適用可能範囲と終端義務を §7 に記録する。今回は (3,6),(4,6) の新たな数値構成探索は行っておらず、これらの対を解決したとはしない。

## 1. 固定入力

各文書は次の指定 SHA を固定する。最新ラウンドの結論と、使用する先行ラウンドの該当箇所を照合した。全ファイル・全定理の再監査や Lean 検証は行っていない。

| 略号 | 研究経路 | 固定 SHA |
|---|---|---|
| X1–2 | [独立突破](https://github.com/tara-sooo/math/tree/b3d9265ae2b6d92f660348950c5caf67cb36e84f/research/regular-polygon-dissection-breakthrough) | b3d9265ae2b6d92f660348950c5caf67cb36e84f |
| D1–3 | [直接証明短縮](https://github.com/tara-sooo/math/tree/2288380d01ff40753cc95f5d3b06d58f5975d3af/research/regular-polygon-dissection-direct-shortening) | 2288380d01ff40753cc95f5d3b06d58f5975d3af |
| I1–2 | [手法統合](https://github.com/tara-sooo/math/tree/40b63e60e783561baaaf989e479ccf9580f3d761/research/regular-polygon-dissection-method-integration) | 40b63e60e783561baaaf989e479ccf9580f3d761 |
| Q1–4 | [正多角形同値性](https://github.com/tara-sooo/math/tree/5ac498213e53b94b27ab53289c4eb70764532325/research/regular-polygon-dissection-equivalence) | 5ac498213e53b94b27ab53289c4eb70764532325 |
| B1–9 | [一般下界](https://github.com/tara-sooo/math/tree/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds) | cc67fc2ec9411ba628c603bdaa72fcf87f6041da |
| T1–8 | [一般理論](https://github.com/tara-sooo/math/tree/f38a5fa05cf49110997a1d8f084502750e80b929/research/regular-polygon-dissection-theory) | f38a5fa05cf49110997a1d8f084502750e80b929 |
| C1–3 | [分割構成](https://github.com/tara-sooo/math/tree/2f7c7e546cf7ef506cc49b1693ab7b5e91772cb3/research/regular-polygon-dissection-constructions) | 2f7c7e546cf7ef506cc49b1693ab7b5e91772cb3 |

d_J は Jordan ピース最小数、d_P は多角形ピース最小数。閾値は d_J≤4 ⇒ d_P≤4（逆向きは自明）。固定入力の C12 下界により対象5組では d_J≥4。従って4ピース Jordan 証人だけを考えればよい。存在しないことを示す方法、同じ又は変更した運動による多角形化、直接4ピース構成の三経路は区別する。

## 2. 使用する台帳

B1 §§1.2–1.4 と I2 §§2,12。N は外周帯から作られる二つの cap と return bands の近傍、P はその補曲面成分。各 P について r,v は両親 tip 数、w は refined flats（真の外周根または added cut）、p,q は物理分岐資源、χ は Euler 特性。

    p+2r/m = q+2v/n
    2χ = r+v+w−p−q
    Σp=Σq=2(k−1)

全外周区間は正長で、等長な二つずつに対となる。対応端点を結んで得る有限2正則グラフの各回路は補曲面の境界回路。各補曲面に少なくとも一つの回路がある。N は cross pair が一つでもあれば連結、なければ二成分。N の二成分をつなぐ補曲面が必要。特に各補曲面が一境界なら N は連結。tip-free disk は存在せず、tip-free nondisk は正の偶数 w≥2。

I2 の H=max(gcd(m,n),gcd(m−2,4)+gcd(n−2,4)), B=m+n+6−H, s=4k−B。T は disks 数、t は mixed-tip disks 数、u は odd w の pure-tip disks 数、W=Σw。

    s+2=F1+F2+F3
    F1=H−(2T−t−u)
    F2=2Σ_nondisk(−χ)
    F3=W−t−u=(X_c−t)+(Y−u)+R'+2I+Σ

各項非負。ここで X_c は cross terminal path 数の半分、Y は odd terminal return 数、R'=Σ(2c−o) は flat-only circuits の reserve、I は linked but zero-cross-terminal row components 数。最後の Σ は I2 の残りの非負 row slack。Pure-tip nondisk で odd w なら odd terminal return 又は odd flat-only circuit を最低1つ持つため、F3 に追加1以上を要する（I2 §12.1(b)）。この費用は他の補曲面の費用と重ならず、u に含まれる pure disks の費用とも重ならない。tip-free nondisk は最低2を R' に使う。

**NO-CROSS-CHARGE**: 全 tip-bearing groups が pure なら X_c=0。実在 cross pair があれば linked row component があり I≥1。従って nondisk の上記費用だけで F3 を使い切れば cross はない。no-cross では各 rim の区間数が偶数、すなわち W_m≡m, W_n≡n (mod 2)。これらは既存台帳の同時適用である。

## 3. (4,5) の低位相残存型の完全縮約

I2 ODD-STRICT-LOW4 が適用できる（H=3>g=1, s=4）。Q4 の低位相多角形化結果と合わせ、終端に必要なのは唯一の orientable one-holed torus P_* (χ=−1) がある場合だけ。他成分は disks と χ=0 の annulus / Möbius band。以下はこの位相型を含む任意の実在証人についての不存在・縮約であり、円弧交換の有無は仮定しない。

### 3.1 角度分類と最小 flat 数

正五角形の辺長を1、正方形の辺長を a とする。等面積より

    a²=5 cot(π/5)/4,
    a⁴=(25+10√5)/16,  1<a<√2.

ANGLE より r/2−2v/5 は整数。従って五角形の5 tips は一群、正方形の4 tips は4又は2+2。以下 Q は正方形、V は五角形。可能な tip-bearing groups（順序は §4 の列挙ラベル）と w のパリティは

| 名称 | (r,v) の群 | w mod 2 |
|---|---|---|
| A | (4,5) | 1 |
| B/C | (2,5),(2,0) | 0,1 |
| D/E | (4,0),(0,5) | 0,1 |
| F/G | (2,0),(2,0),(0,5) | 1,1,1 |

EULER を全て足すと 9+W=12+2(T−1) より

    W=1+2T,   0≤T≤3.

任意の tip-free nondisk は w≥2（正偶数）。従って W≤7。これが内部の無制限形状に対する有限外周列挙への帰着である。

### 3.2 W=1 は全排除

正方形の whole side は他の正方形の whole side としか対になれない（a>1）。正方形に flat がちょうど1個なら whole side 3本のうち1本は相手を失う。従って W_Q=0、W_V=1、cross はない。T=0 だから全補曲面が nondisk、tip-free のものはない。P_* は一境界であり片方の cap の tips だけを持つ。

P_* が正方形2 tips を含むなら odd w を必要とし W_Q=0 に反する。正方形4 tips なら、他の補曲面は正方形 cap に接続する頂点を持たない。五角形5 tips なら sole flat も消費し、他の補曲面は五角形 cap に接続する頂点を持たない。どちらも N の二成分を接続できない。よって W=1 は不存在。

### 3.3 χ=0 の余分な成分を全て排除

**主張:** W≥3 の残存型において、P_* 以外は全て disks。

**全 tips が一群 A:** W=3 (T=1) しかない。唯一の tip-bearing group は disk、P_* は tip-free で w=2、disk は w=1。余分な nondisk を入れる flat はない。

**二群 B/C 又は D/E:** T=1,2。
T=2 では両 tip groups が disks、P_* は tip-free。余分な nondisk があるならそれも tip-free で w=2、P_* も w=2、他の群は表の最小 w=0,1（W=5）。Mixed B の場合は t=1,u=1、F3=3<4 なので二つの tip-free nondisks の reserve が入らない。Pure D の場合は t=0,u=1、F3=4 で全 reserve が消費され、NO-CROSS-CHARGE より cross はない。余分な成分だけが二 cap をつなげるため、それは annulus で w=2 を1+1に配分。Pure disks の w は各自の cap にあり、P_* は一境界で w=2 を一方の cap に持つ。従って W_Q は奇数となり no-cross の偶数条件に反する。

T=1 では W=3。余分な nondisk があるなら、(i) P_* が tip-bearing、もう一群が disk、余分な成分は tip-free w=2、又は (ii) P_* が tip-free w=2、片方の tip group が disk、もう一方が χ=0 である。いずれも二 tip groups の flats は 0,1 であり、余る2 flats は同じ tip-free group のもの。

ここで cross がないことを直接示す。正方形の whole side の偶数性から、cross があるなら少なくとも二つの正方形の side が split。W≤3 なので W_V は0又は1。
- W_V=0 なら五角形の whole side との cross は、その二つの tips と同じ group label を両端に持つ正方形区間を必要とする。B/C では五角形を含む mixed group の w=0 なので whole square side 以外に該当区間がない。D/E では五角形群の w=1 なので、二つの正方形 flats がともに五角形群となることは不可能。いずれも cross 不能。
- W_V=1 なら W_Q=2 で二つの正方形辺に各1 flat。D/E では正方形 tip group の w=0、全正方形区間が正方形 tip を持つのに五角形側に同じ label がない。B/C では五角形の唯一の split side の proper interval が cross なら残る proper interval も cross（他に同長の候補がない）。相手は mixed tip と五角形 flat と同じ label X の正方形 flat を持つ。二つの cross は異なる正方形辺にある（同一辺なら長さ和が a となり1と矛盾）。よって label X の flats が正方形2個＋五角形1個必要。しかし X は mixed group でないので、その群の w は1又は2。矛盾。

No-cross の下で B/C の mixed group は両 cap に接しなければならず、一境界の disk や P_* では不可能。(ii) の χ=0 mixed group なら w=0、他方の pure square group は disk で w=1 を正方形側に持ち、P_* の w=2 は片 cap にある。W_Q は奇数、矛盾。

D/E の (i) では余分な tip-free annulus が両 cap に各1 flat を持ち、前段同様 W_Q が奇数になる。(ii) で χ=0 tip-bearing group が正方形群なら w=0 で反対 cap に接続できない。五角形群なら sole flat が正方形側に必要、正方形 disk は w=0、P_* は片 cap に2 flats なので W_Q は奇数。よって全余分な χ=0 成分が排除される。

**三群 F/G（全 pure）:** T=1,2,3。全群 odd w≥1。
- T=1,W=3: P_* は tip-bearing、他の二群は disk と χ=0 tip-bearing。全 w=1。F3=3−1=2 は二つの odd pure nondisks の費用1+1で尽きる。
- T=2,W=5: 余分な成分があるなら、P_* が tip-free で残る第三 tip group が χ=0、又は P_* が tip-bearing で余分な成分が tip-free。全 tip groups w=1、tip-free のもの w=2。F3=5−2=3 は odd pure nondisk の費用1と tip-free の費用2で尽きる。
- T=3,W=7: 余分な成分があるなら tip-free w=2、P_* も tip-free w=2、全 disk w=1。F3=7−3=4 は二つの tip-free nondisks の費用2+2で尽きる。

全ケース NO-CROSS-CHARGE により no-cross。唯一の余分な χ=0 成分が二 cap をつなぐ必要があるので annulus。Tip-free なら w=2 を1+1に配分、各 pure tip group の w は tips の cap にあり、P_* が tip-free の場合その w=2 は片 cap。従って両 cap の no-cross parity が反転する。Tip-bearing annulus なら w=1 が tips のない cap にある。その cap 上では他の pure tip groups が全 tips を含み、各々の w の合計のパリティは元の cap の辺数と同じ（square なら1+1、pentagon なら1）。さらに sole flat が加わるので反転する。いずれも矛盾。

これで **P_* と disks のみ、N は連結**。I2 §8 の PHASE-PRIMITIVE、TORUS-AB、代数的位相、OFF-UNIT の仮定を (4,5) の全残存型が満たす。これは従来の ODD-STRICT-LOW4 単独からは得られなかった適用範囲である。

## 4. SP-FILTER — 物理根・包含・端点回路・辺長の同時有限検査

### 4.1 真の根の必要条件（任意 Jordan）

各親の真の外周根は、その親の refined vertices の部分集合。各根はその所属 P の対応する cap の物理資源を1以上消費する。連続する真の外周根間の閉外周弧は一つの owner に含まれる。各親の真の根は2個以上必要。0個又は1個なら一つの owner が親の全外周を含み、相手の凸親はその像の凸包（親と合同）を含む。同面積の異なる正多角形なので不可能。

正方形の連続3 tips は同一 owner に属せない。対角線 √2 a は五角形直径 φ=(1+√5)/2 より大きい。実際 a⁴>(φ⁴)/4=(14+6√5)/16。

五角形の連続4 tips も同一 owner に属せない。四点間の3本の長対角線はいずれも長さ φ。その方向角を90度で割った余りは、共通回転を除いて 18°,54°,72°（五角形の頂点角を0°,72°,144°,216°とする）。mod90° の最大隙間は36°。任意の正方形の軸方向に対し、少なくとも1本の対角線の軸への射影長は φ cos18° 以上。φ>8/5, cos18°>9/10 より φ cos18°>36/25>√2>a。この四点は正方形に収まらない。鏡映でも不変。

従って根の部分集合を選ぶ際、連続根間の閉弧に含む tip は Q で高々2、V で高々3。split tip は両隣の弧に数える。これは局所角度台帳と独立な実在幾何の包含条件である。

### 4.2 完全列挙の範囲

§3.3 により P_* と T disks の各成分はちょうど一境界。tip-free disk なし。よってすべての flat 配分は次表（各 tip-free P_* を最後に追加）。括弧内は各群の w。

| 台帳 | tip groups | P_* | W | flat 配分 |
|---|---|---|---:|---|
| A | (4,5) | tip-free | 3 | (1,2) |
| B | (2,5),(2,0) | tip-free | 5 | (0,3,2),(2,1,2),(0,1,4) |
| C | (2,5),(2,0) | tip-bearing | 3 | (0,3),(2,1) |
| D | (4,0),(0,5) | tip-free | 5 | (0,3,2),(2,1,2),(0,1,4) |
| E | (4,0),(0,5) | tip-bearing | 3 | (0,3),(2,1) |
| F | (2,0),(2,0),(0,5) | tip-free | 7 | (3,1,1,2),(1,3,1,2),(1,1,3,2),(1,1,1,4) |
| G | (2,0),(2,0),(0,5) | tip-bearing | 5 | (3,1,1),(1,3,1),(1,1,3) |

正方形2+2 の label pattern は回転を除いて adjacent 0011 又は alternating 0101。五角形の全 tips は同 label。9辺へ W flats を弱組成で配分。各辺上の正順序の区間を列挙し、全 flat へ各群の所定個数の label を割り当てる。可能な P_* label（tip-bearing の場合は全候補）を試し、χ=−1 又は1 として ANGLE/EULER から各群の p,q を厳密に解く。両 cap の真の根の部分集合全てのうち、資源・包含条件を満たすものが存在するか判定。

次に、全区間の完全マッチングと各対の端点順序2通りを列挙。whole square sides と whole pentagon/proper pentagon の不可能な組合せ、whole pentagon と proper pentagon の組合せを落とす。端点 label の一致を要請し、対応端点を union-find で結ぶ。各 label 内全頂点が一回路にある必要があるので各連結成分のサイズを確認。N 連結のため cross が必要（E についてコードは保守的にこの条件を緩和しており、非零候補を落とさない）。回転による代表化は tip label pattern を保つ回転で side subdivision counts を辞書順最小化するだけ。鏡映の可否も motion sign も制限しない。

### 4.3 正の区間長を要請する厳密整数検査

Row graph の頂点を9辺とする。区間対ごとに一辺（self-loop 可）を置き、長さ ℓ_e>0 を重みとする。各 row で incidence 長さの和は a 又は1（loop は二度）。独立集合 S（loop なし、S 内に edge なし）、その隣接集合 N(S) について

    b(S)=Σ_{row∈S} b_row ≤ b(N(S)).

等号なら N(S) に接続する全 edge は反対端が S になければならない。証明：S の全 incidence は N(S) 側に一度ずつ現れ、N(S) の他の incidence の長さは正。従って一つでも他の incidence があれば厳密不等号。これは full feasibility の必要条件であり、逆は主張しない。

両辺差は x a+y、|x|,|y|≤9。符号は整数のみで判定。異符号の場合 X=|x|,Y=|y|, Q=16Y⁴−25X⁴ とおく。Y/X>a iff Q>0 かつ Q²>500X⁸。√5 の無理性から非零整数 X,Y の等号はない。この範囲で64-bit signed integer に収まる。全2⁹−1独立集合を検査。

以上、任意 Jordan 証人は必ず検査を通過する。よって0件の型は無制限の元問題でその型が不存在である。ただし正件数は実在を保証しない。特に owner words の一様長さ上界を使わずに排除できることがこの検査の意義である。

### 4.4 実行結果

再現ソース: [enum45.cpp](enum45.cpp)。GNU C++17。

    g++ -std=c++17 -O3 enum45.cpp -o enum45
    ./enum45 all

出力 length は上記全必要条件通過のマッチング・端点順序数（根の選択やトーラス label 選択を別個に数えない）。configs は label 配分数、raw は根フィルタ後の完全マッチング数、circuits は回路条件後の数。E では cross 不要とした上位集合の検査。

| 台帳 | w | adjacent / 4-tip | alternating |
|---|---|---:|---:|
| A | 1,2 | 0 | — |
| B | 0,3,2 | 0 | 60 |
| B | 2,1,2 | 300 | 480 |
| B | 0,1,4 | 0 | 20 |
| C | 0,3 | 0 | 20 |
| C | 2,1 | 150 | 120 |
| D | 0,3,2 | 0 | — |
| D | 2,1,2 | 0 | — |
| D | 0,1,4 | 0 | — |
| E | 0,3 | 0 | — |
| E | 2,1 | 0 | — |
| F | 3,1,1,2 | 60 | 380 |
| F | 1,3,1,2 | 60 | 380 |
| F | 1,1,3,2 | 40 | 360 |
| F | 1,1,1,4 | 0 | 120 |
| G | 3,1,1 | 30 | 60 |
| G | 1,3,1 | 30 | 60 |
| G | 1,1,3 | 20 | 140 |

A,D,E は全排除。従って **SP-EXTERIOR-RED**: 任意の残存証人では正方形 tips が二群の2+2に分かれ、P_* と disks のみ、W=3,5,7、残る台帳は B,C,F,G の非零行に限る。すでに多角形化可能な低位相の4-piece 証人一般を排除したのではない。特に d_J(4,5)≥5 という結論は出ない。

この実行に用いた C++ ソースの Git blob ID は ea74a5df86ebac66b249b961cdc461d86ebc26a3。計算は整数有限列挙のみ。角度数値の丸め、浮動小数点辺長比較、探索時間打切りはない。

## 5. (3,5) — 外周帰還語の実在長さとトーラス境界

D1–3 と X2 により、未処理型は全て唯一の tip-free torus, w=2 と disks。両 true roots は三角形側の異なる full sides AB,BC の対応分割点。同順の帰還 AB→BC を二つの実在部分帰還が担う（同一 affine map であることと同一 owner word であることは別）。mixed-tip 1型、pure-tip 2型。X2 VISIBLE-DENSE-35 により外周だけで生成する visible group の並進閉包は全平面、しかし局所トーラスの holonomy が compact であることと矛盾しない。

**TP-TWO-PATH-10**（pure-tip 2型）: 二根を結ぶ対応端点帰還語の実在 owner edges の長さの和は10以上。

証明。D2 TREE-ANGLE-LATTICE / D3 §6 の pure triangle disk では三角形の3 tips は unsplit。三角形辺長が五角形直径より大きいので三つの tip owners A',B',C' は相異なる。AB,BC の各辺には当該 true root が一つだけである。二根は tip-free torus の三角形側資源 p=2 を使い切るため、各根はちょうど2-owner の根。対応する二つの実在 endpoint paths U,V は、三角形側から出て三角形側に戻るので、owner edges の方向を S→T で正とすれば交互符号の偶数長の列である。隣接 owner labels は普通 seam の切替により異なる。端の labels は U が A' から B'、V が B' から C'。トーラス境界回路は U V^{-1} であり、orientable once-holed torus の境界のアーベル化は零。従って owner graph の edge-chain abelianization において [U]=[V]。この等式は actual isometry の等式より強く、同じ affine return であることだけからは得られない。

e_A,e_B,e_C を相異なる owner edge の単位ベクトルとする。U が長さ2なら [U]=e_A−e_B。V の長さが2,4,6なら [V]=e_B+追加の正符号項−追加の負符号項−e_C。長さ2,4 では e_B 成分を−1にできない。長さ6 なら中間の二つの負符号項が両方 e_B でなければならず、V の初めの B',B' が隣接して矛盾。逆に V が長さ2の場合も U,V を逆順にし A',C' を入れ替えることで同様。

両方長さ4なら U=(A',X,Y,B') と V=(B',Z,R,C') の表記を、交互符号でそれぞれ e_A−e_X+e_Y−e_B と e_B−e_Z+e_R−e_C とする。等式は

    e_A+e_C+e_Y+e_Z=2e_B+e_X+e_R.

B' 成分から Y=Z=B' が必要。U の末尾又は V の先頭に隣接同 owner が生じる。矛盾。以上、偶数長の和≤8 は全て不可能。□

実在帰還語の長さを制限した定理であり、二本の affine maps の抽象的な圧縮語の長さを制限したのではない。長さ10以上の全語を排除する証明はない。この制約を混合 tips 型へ無条件に移さない（unsplit tip owners が必要）。

## 6. 共通トーラス障害と構成経路

Q4 TORUS-DICHOTOMY、I2 ENDPOINT-ROW、COMPACT-PORT-CHARGE を使う。唯一の tip-free torus の compact infinite material の場合、Ξ=A_ports=2、e_row=0。D は rank1、両 ports が D-on か両 D-off。D-on では全 unrecorded arcs が円弧、D-off では非material gaps が残り得る。

このラウンドの SP-EXTERIOR-RED により、(3,5),(4,5),(4,8) の残存トーラスでは、N 連結・他 disks の共通条件のもとで I2 §8 の phase rank1、primitive phase indices、TORUS-AB を同時に課せる。全同一向きなら local rotation group torsion-free、mixed signs なら有限 visible subgroup を法として奇数 torsion の問題が残る。辺長比の負の代数共役に対する OFF-UNIT は必要条件であって、実在回転を否定しない。

次の含意は現時点では証明されていない。
1. 外周帰還群の平面稠密性 ⇒ 個々の補曲面の局所 holonomy の非compact 性。実在 path の制限があるため一般には成立を仮定できない。
2. 局所の共通円中心 ⇒ Q4 LOCAL-CONE の全仮定（同半径円板の非重複、各 owner の crossing arc 一意性、parent が円板内で cone、切断後の Jordan 性）。D-off では非material gaps の扱いも必要。
3. 固定親・固定 k ⇒ 全実在帰還語長の一様上界。T7 BLOCK-PACK/T8 の有限化は full-record polygonal unique-annulus 等の限定された領域であり、未記録円弧を含むトーラスにそのまま使用できない。
4. X1 ORBIT-HALL、X2 ROBUST-HALL、C3 MFPROP の候補運動に対する排除 ⇒ 全運動族排除。Hall の有限欠損が全候補で必ず出ること、又は有限に被覆する証明がない。

(3,6),(4,6) は s=6（s+2=8）なので near-bound の唯一トーラス縮約は不十分。I2 TORUS-CHARGE を適用すると、一境界負 Euler 成分数は (3,6) で高々1（奇数 rim の strict 版）、(4,6) で高々2。しかし高階数・多境界成分はこの個数制約では排除されない。既存の pure translation (4,6) 多角形化は全相対回転・鏡映に及ばない。C3 の厳密な graph pair 排除は限定された graph family の結果であり、全 Jordan 証人にも全多角形証人にも拡張できない。X2 と C3 の数値探索結果は不存在証明と見なさない。今回はここから新しい厳密4-piece 構成を発見していない。

## 7. 全5組の到達状況と正確な証明義務

| 対 | 固定入力からの範囲（d_J≤d_P） | 今回終端まで到達したか | 残る証明義務 |
|---|---|---|---|
| (3,5) | 4≤d_J≤d_P≤6 | 未 | mixed 1型・pure 2型の tip-free torus の実在無限残余を排除又は同数多角形化。pure の短語≤8は今回排除。別運動の4-piece 多角形構成でも閾値決着 |
| (3,6) | 4≤d_J≤d_P≤5 | 未 | s=6 の高階数/多境界残余を含む全未処理 Jordan 証人の処理、又は直接4-piece 構成／不存在。既存の5-piece 上界は維持 |
| (4,5) | 4≤d_J≤d_P≤6 | 未 | 今回の B,C,F,G の非零外周 inventory で actual torus material を排除／除去（又は4-piece 多角形構成）。高階数、χ=0 companions、全 square tips 同一補曲面の探索は不要 |
| (4,6) | 4≤d_J≤d_P≤5 | 未 | 任意の運動・残存高位相を処理。pure translation 部分だけでは不足。直接4-piece 構成／不存在も可 |
| (4,8) | 4≤d_J≤d_P≤5 | 未 | LOW2-TORUS の W=4,6 残存型について compact infinite exchange の D-on/off を閉じる。特に D3 の残存 interval と X2 の D2 部分排除の外側も含む |

B6 の既知上界（(3,5),(4,5) は6、他は5）を採用し更新しない。4–5 の3組は閾値同値性が証明されれば最小数同値性にも十分だが、4–6 の2組は4の閾値以後に5についても別義務があり得る。

このラウンドでは新たな正多角形対の閾値決着を達成していない。従って成果指標を部分型数で置き換えず、7/12 を維持する。新たな終端定理は §3–4 の限定された位相・外周型の不存在であり、§5 は必要条件の強化。今後の最重要課題は、残存した実在 material の除去又は矛盾を証明し、外周列挙の先に進むことである。

## 8. 再現・保存

enum45.cpp の全モードを実行し §4.4 の件数を得た。ソースは同じブランチの f1317b4530f53dc4749b01b402398b71004ae2d8 に追加し、リモートから読み戻してテキスト一致を確認。実行したローカルソースと Git blob ID も一致した。ROUND-01.md は新規独立ブランチにのみ追加する。main、既存研究ブランチ、形式化ブランチ、ChatGPT-Context の変更なし。