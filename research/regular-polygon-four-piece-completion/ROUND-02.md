# 異なる正多角形間の4ピース分割合同の完全分類 — Round 02

2026-12-14 JST

## 0. 結論と適用範囲

元の任意非退化閉 Jordan disk、各ピース独立の平面等長変換（鏡映を含む）、厳密な閉被覆、各配置で内部は pairwise disjoint のモデルを保持する。今回、新たな対単位の存在証明も不存在証明も完成していない。従って C12 は存在1、不存在0、未確定11のままであり、完全分類の達成ではない。

実質的成果は次の二つ。

- (3,8) の W=5 の全外周台帳を、反射を含む区間対応と端点回路、正長条件、真の根の資源と幾何で有限検査した。tip groups が2個の純型、および3個の型は全排除。残るのは (3,4),(0,4) の二つの tip-bearing disk と一つの tip-free two-flat annulus で、flat 配分 (2,1,2) 又は (0,3,2) の二種類のみ。W=3,7 は未排除。
- (4,7) に同じ検査を実行。W=3 の D 型、W=5 の D 型のうち七角形群と一方の正方形半群が disk となる型を全排除し、W=5 の C 型を一種類に絞った。W=7 の最後の一行 7D-7-11122 も追試で全配分を完走した。928 対応が残り、すべて no-cross（§5.2）。
- 固定長ベクトルを持つ connected exterior・unique nonidentity annulus の all-preserving-return 型に対し、内部境界の長さや頂点数に依存しない、二変数面積形式の負共役による直接排除を整理した。(3,9) の A/B および (6,8) の W=4 の固定長3型に適用する。これは反射を含む全型の排除ではない。

有限外周対応の非零件数は実現可能な分割の個数ではない。内部の有限性定理・全配置の半代数判定・新規構成は未完成である。

## 1. 固定入力

Round 01: [ROUND-01.md](https://github.com/tara-sooo/math/blob/1249d5b774ec9335693ccf6b02beb8d60f102943/research/regular-polygon-four-piece-completion/ROUND-01.md)。

R01 の固定入力を引き継ぐ。以下の略号はそれぞれ指定 commit の研究原稿である。

- F: dd41af06f2272c5a594d47b7d56f4ff2092e84be, regular-polygon-four-piece-classification。
- B1–9: cc67fc2ec9411ba628c603bdaa72fcf87f6041da, regular-polygon-dissection-bounds。特に B1 の有限外周帰還、B2 の DFA_min/DFA_ext、B9 §3.1 CIRANGLE と §3.3 CORE-AB、§5 ODD-HT、§9 LOW2-HT。
- C1–3: 2f7c7e546cf7ef506cc49b1693ab7b5e91772cb3, regular-polygon-dissection-constructions。
- T1–8: f38a5fa05cf49110997a1d8f084502750e80b929, regular-polygon-dissection-theory。特に T4 §5、T6 §3、T7 §§2–5、T8 §6。
- R1: 12b13d8df737b21c76751b9fd799f0143ebd64c5, regular-polygon-dissection-resolution。
- M1: a9a3dd382a01bd0a328a8d2ae929c2666c2dad78, regular-polygon-dissection-minimum。
- Q1–4: 5ac498213e53b94b27ab53289c4eb70764532325, regular-polygon-dissection-equivalence。Q2 §§3–4 の負 Euler 補曲面全排除を (3,8),(4,7) に使用。Q2, Q3 等の閾値同値性は変更しない。

## 2. 有限外周判定の対象

短辺1、長辺 L、長辺親 m、短辺親 n。補曲面 P の両親 tip 数を t,v、refined flat 数を w、物理資源を p,q とする。固定入力の ANGLE/EULER より

    d = 2t/m - 2v/n = q-p in Z,
    p = (t+v+w-d)/2 - chi,
    q = (t+v+w+d)/2 - chi,
    sum p = sum q = 6,
    2 sum chi = m+n+W-12,
    W = sum w.

今回の (3,8),(4,7) は m+n=11、Q2 により chi>=0。従って disk, annulus, Mobius のみ。tip-free は disk でなく、w>=2 の偶数。disk 数 D=(W-1)/2、tip group 数 g<=3、W=1,3,5,7。全 disk は B2 DFA_min と辺長二乗の負の実共役により既に排除。唯一の nondisk は N connected なら B9 §5(a) の Mobius 排除、N disconnected なら連結性のため annulus。ここに B9 §5(b) の「半回転排除」を無条件に適用しない（4で割り切れる親があるため）。

### 2.1 完全な外周組合せの列挙

各 P にラベルを付ける。各親の cyclic tip necklace の全順列を、回転のみで同一視する。各 P の w 個の refined flats の両親への全配分、flat labels の全順列、各 full side への ordered weak composition を列挙する。tip necklace を保存する回転に関してのみ layout を canonicalize する。鏡映による layout 同一視は行わない。

得られた N0=11+W 個の正長 exterior interval を完全マッチングする。各対応について directed endpoint order の反転・保存の両方を取る。両端の P label が一致するものだけを許す。これは実際の exterior pairing を含む有限上位集合であって、内部のピース合同写像を指定したものではない。

同じ親の whole side と proper interval は長さが違う。長辺親 whole side の相手は同じ親の whole side のみ。短辺親 whole side が長辺親 proper interval と対応することは許す。

ある disk の一方の親上の refined vertex がただ一つ、他方にも頂点がある場合、その唯一の vertex の両方の incident flags は cross。そうでなければ same-cap endpoint link はそれ自身に帰るしかなく、単独の境界回路を作るため disk の一回路性に反する（Q2 §2.2(B) SCV）。この条件で incident intervals の相手親を制限する。

two-flat tip-free annulus は二つの singleton circuits を持つ。各 flat の前後 interval は endpoint order reversed で互いに対応し、その flat は自分自身に対応する。両 singleton の間に通常の回路を増やすことはできない。隣接 singleton の強制相手が衝突する layout を捨てる。

### 2.2 正長条件

full sides を頂点、interval pair を辺（自己 loop、平行辺を許す）とする row graph。正の各 pair length x_e を各 incidence に一度ずつ数えると、row sum は long なら L、short なら1。loop は二重 incidence である。

任意の独立集合 S に対し、b(S)<=b(N(S)) が必要である（b は row demand の和）。等号なら N(S) のどの incidence も S の外に行けない。実際、S からの全 incidence は N(S) の側でも一度ずつ数えられ、余分な incidence は正長だからである。各連結成分の全独立集合についてこの必要条件を検査する。これだけで正長実現の十分性を主張しない。

L の厳密な外側有理区間を使用する。

    (3,8): L^2=8(1+sqrt(2))/sqrt(3), 3339/1000<L<3340/1000.
    (4,7): L^2=7 cot(pi/7)/4, 1906/1000<L<1907/1000.

第一の境界は sqrt(2),sqrt(3) の十進有理挟撃から二乗比較。第二は 0.900968<cos(pi/7)<0.900970 と 0.433883<sin(pi/7)<0.433885（B9 §1）から二乗比較。従って比較対象 aL+b (|a|<=4, |b|<=8) の符号は整数の外側区間で一意に確定する。零は a=b=0 のみ。曖昧な符号を浮動小数点で決めない（コードは assert で止まる）。

### 2.3 実際の境界回路

対応する両端を endpoint link で結び、degree-two graph の連結成分を circuit とする。各 P の全回路を数える。B9 CIRANGLE により回路角は long cap の interior angle の総和と short cap の総和の差、符号と 2pi を除いて定まる。単位は (3,8) で pi/12、(4,7) で pi/14。角は順に (4,9,12), (7,10,14)（long tip, short tip, flat）。

disk は一回路かつ角0 mod 2pi、annulus は二回路かつ二角が互いに符号を除いて等しい、Mobius は一回路かつ角0。これは全内部の正確な合同を検査しているのではなく、必要な線形ホロノミーだけの検査である。

(3,8) は R01 TR8-NC により必ず cross。(4,7) の no-cross では N の二成分を繋ぐ annulus が必要。したがって全ての circuit が片親のみなら、少なくとも一つの annulus は両親に回路を持たなければならない。

## 3. 内部頂点数を用いない物理条件

### 3.1 真の根と区間長の外側伝播

各 exterior interval は同じ owner の一つの固有境界区間であり、反対親の直径以下である。pair lengths を 1/1000 単位で包む整数区間 [lo,hi] を持つ。short を含む pair の上限1000、long-long は (3,8) で2614、(4,7) で1907。下限は0（実際は正）。

row i の長さが [a,b]、pair e の multiplicity が c のとき、他 pair の寄与和の外側境界を otherlo,otherhi として

    lo_e <- max(lo_e, floor((a-otherhi)/c))
    hi_e <- min(hi_e, ceil((b-otherlo)/c)).

外側丸めなので実在解を失わない。row 和の範囲が [a,b] と交わらない、lo>hi、hi<=0 の場合のみ拒否。100 sweep で停止しても矛盾を推測しない。

真の exterior root の選択は refinement vertex の有限部分集合。root は所属 P の p を最低一つ消費する。真の根間の開外周弧は一 owner に属し、閉性により弧の両端も含む。added flat を勝手に真の根としない。

### 3.2 Triangle/octet の根検査

単位辺八角形の circumradius R8 と直径 D8 について

    D8^2 = 4+2sqrt(2) < (2.614)^2,
    3 R8^2 = 3(1+sqrt(2)/2) < (2.264)^2.

また L>D8 なので一 owner が二 triangle tips を含むことは不可能。各 full triangle side に一つ以上の真の開辺根が必要（両端を含む whole side を所有できない）。三 tips に最低三 owners を要するので、split tip は高々一つ。

全 long flats の root 部分集合を走査する。ある side の連続区間の長さの下界は、各 pair 下界の和と L の下界から残りの各 pair 上界の和を引いたものの max。真の根で区切った各直線弧の下界が D8 上界を超えるなら、その選択を拒否。

unsplit triangle tip の二 incident reaches がともに 2.264 以上なら、その tip owner の像は辺2.264の正三角形の三頂点を含む。この三点の最小包含円半径は 2.264/sqrt(3)>R8 だから不可能。従ってその tip は split を要する。強制 split 数が2以上又は、三 tips を含む X の残り p を超えるなら、その root 選択を拒否。全選択の拒否で当該 exterior pairing を排除する。

### 3.3 Square/heptagon の根検査

単位辺七角形の直径 D7=1/(2sin(pi/14))<2.247、square diagonal=sqrt(2)L>D7。sin(pi/14)>0.2225209 は pi>3.1415926 と alternating Taylor polynomial x-x^3/6+x^5/120-x^7/5040 で保証でき、0.2225209>1/(2*2.247)。平方根の比較も有理数で行える。

square 上に少なくとも2真の根があり、各 root-to-root closed arc は高々2 square tips。全 long refined vertices の root 部分集合（元の tip を含む）を検査。各 full side の直交座標方向と区間長の外側境界で、全 refined vertex の (x,y) を外側 rectangle に入れる。original tip の座標は side L の外側境界から直接設定し直す。

同じ closed arc 内の任意二点の rectangle から得られる距離下界が D7 上界を超えるなら、その root 選択を拒否。距離二乗比較は整数のみ。各 root の p も検査する。全 root 選択を失った pairing は任意 Jordan model で不存在である。

## 4. Unique-annulus rotation filter

B9 §3.3, §5 の証明を一般の connected N、唯一の annulus と disk 群の場合に使う。L^2 は負の実共役を持ち、annulus core が nonidentity rotation と仮定する。H を N の loop の owner free group F への像、F=<H,b>。T を H の有限線形像の rotation subgroup とすると、必要条件は

    core rotation in 2T.

証明を場合分けしておく。

1. H が reflection を持つ場合。actual linear group G が finite なら、cross alignment で visible reflection 軸が固定され、全 owner matrix は totally real cyclotomic field に入る。B2 DFA_ext と L^2 の負共役に矛盾。従って G infinite。B9 CORE-AB の twisted integral cup-product 証明は辺数や W=2 に依存せず、G=(T x Z) semidirect C2、core word in [F,F] である。ゆえに core rotation in 2T。
2. H,G がともに preserving の場合。core が nonidentity なのに H の ordinary rational abelianization rank が不足すると B9 §5 の annulus duality と graph cup-product により core の abelianization が零となり矛盾。full rank なら全 rotation は有限位数、aligned field に DFA_ext を適用して矛盾。
3. H preserving, G has reflection の場合。唯一の extra generator が reversing、G=T semidirect C2。B9 §5(b) Case 3 の determinant character と任意 mod-two graph class の cup-product が零という議論で、T の指数 mod2 において core は偶数。従って core in 2T。

connected, unique annulus, nonidentity の仮定を全て満たす pairing のみに用いる。

実装では long cap を CCW、short cap を CW、角を整数単位 pi/H0 とする (H0=12 or14)。pair の endpoint order reversed なら det=+1、same order なら det=-1。a,b の directed tangent angle を alpha,beta とし、orthogonal transport は theta -> s theta+r、r=beta-alpha+pi (s=+1) 又は r=beta+alpha (s=-1)。これは directed tangents の関係 d_b=-s A d_a から従う。cross 一つを base transport g として gauge する。same-long pair、g^{-1} (same-short pair) g、g^{-1} (cross pair) を loop generators とする（方向が逆なら inverse）。rotation exponents と reflection exponents の全差を 2H0 と gcd した値を k とする。すると T の exponents は k Z mod 2H0 で、core が 2T にあるためには gcd(2H0,2k) の倍数でなければならない。

このテストは内部 owner word を指定せず、対応する外周 return から生成された実在 subgroup の条件のみを使う。

## 5. 計算結果

### 5.1 (3,8)

R01 §§2–3 を始点とする。W=1 と全 no-cross は既に排除。t は0又は3、v は0,4,8。W=3 は R01 の二 inventory 3X=(2,1),3Y=(0,3)、X=(3,4) disk,Y=(0,4) annulus。W=5,D=2。g=2 の P 型は X=(3,0),Y=(0,8)、M 型は X=(3,4),Y=(0,4)、ともに disk。minimal flats は P=(1,0),M=(0,1)。残り4 flats の配分は A2 を加えて X 又は Y に2、A4、A2+B2 の全て（全 disk は排除済み）。g=3 は X=(3,0),Y=Z=(0,4)、minimal flats (1,1,1)、一つだけ nondisk。残り2 flats は X,Y,Z 又は A。W=7,D=3 は三 tip groups が全 disk、A2 と追加2 flats (X,Y,Z) 又は A4。A2+B2 は R01 TR8-W7-2 で排除済み。

下表はローカルで実行した整数演算 C++ の counts（optional scale filter を用いる前の core 列まで）。labels は upper-set の列挙数であって、実現可能個数でない。反射を含む両 endpoint orders、両親への全 flats 配分を列挙した。

    inventory    layouts match length circuit phys core
    3X              7 27360 1920 352 352 344
    3Y              7 151560 12960 1272 1272 1152
    5g2PX           0 0 0 0 0 0
    5g2PY           7 10080 6720 1148 0 0
    5g2PA           0 0 0 0 0 0
    5g2PAA          0 0 0 0 0 0
    5g2MX           958 254376 43200 3720 3720 3400
    5g2MY           136 131586 17460 300 300 288
    5g2MA           135 65190 0 0 0 0
    5g2MAA          420 32544 0 0 0 0
    5g3XX           424 25600 0 0 0 0
    5g3XY           190 53604 11232 0 0 0
    5g3XZ           190 53604 11232 0 0 0
    5g3XA           0 0 0 0 0 0
    5g3YX           384 8952 0 0 0 0
    5g3YY           140 35460 5184 252 0 0
    5g3YZ           185 40320 6696 60 0 0
    5g3YA           168 2160 0 0 0 0
    5g3ZX           384 8952 0 0 0 0
    5g3ZY           185 40320 6696 60 0 0
    5g3ZZ           140 35460 5184 252 0 0
    5g3ZA           168 2160 0 0 0 0
    7X              7430 223688 41184 2976 2976 2688
    7Y              4716 231984 77160 3752 2824 2648
    7Z              4716 231984 77160 3752 2824 2648
    7A              3410 124308 10320 664 328 304

従って W=5 の生存 inventory は 5g2MX,5g2MY の二つ。どちらも connected N、tip-bearing disks X,Y、tip-free annulus A with w=2。A の回路は singleton, angle pi。F 定理2によりこの型の実際の Jordan 証人があるなら外周記録で全境界が多角形化される。これは内部の記録数が一様有限という主張ではない。W=3,7 の非零型も残り、対全体は未確定。

### 5.2 (4,7)

R01 の A=(4,7)、B=(4,0),(0,7)、C=(2,7),(2,0)、D=(2,0),(2,0),(0,7)。ラベル X,Y,Z。以下は inventory 名 W+型名+disk bitmask+flat vector。mask の低位から X,Y,Z、tip-free は A,B。W=1,3,5,7 の全 inventory のローカル実行結果（W=7 最後の行は追試で補完）。no-cross も含むので R01 の no-cross 部分排除をすべて前処理には使っていない。

    inventory    layouts match length circuit phys core
    1A-0-1          2 2880 2880 205 205 205
    1B-0-01         0 0 0 0 0 0
    1C-0-01         0 0 0 0 0 0
    3A-1-12         39 36960 28320 3444 3444 2296
    3B-1-03         2 11520 4800 697 697 123
    3B-1-21         4 960 0 0 0 0
    3B-1-012        4 960 960 41 41 41
    3B-2-03         5 33120 12960 0 0 0
    3B-2-21         7 8640 5760 0 0 0
    3B-2-012        0 0 0 0 0 0
    3C-1-03         23 7020 6540 246 246 0
    3C-1-21         41 140400 66000 5084 5084 0
    3C-1-012        20 3840 2880 0 0 0
    3C-2-03         3 480 0 0 0 0
    3C-2-21         12 49440 27360 4288 4288 562
    3C-2-012        4 480 480 0 0 0
    3D-1-111        4 1920 0 0 0 0
    3D-2-111        4 1920 0 0 0 0
    3D-4-111        64 10560 6720 0 0 0
    5B-3-014        20 41040 38160 574 574 492
    5B-3-032        38 38520 23640 1612 1612 0
    5B-3-212        101 31200 21120 1968 1968 1312
    5B-3-0122       139 14880 14880 232 232 232
    5C-3-014        21 15660 7740 246 246 0
    5C-3-032        146 18240 13440 246 246 0
    5C-3-212        332 268440 157080 17600 17600 4592
    5C-3-0122       184 13440 8640 0 0 0
    5D-3-113        198 118800 39120 4947 4947 827
    5D-3-131        73 17040 3840 580 498 120
    5D-3-311        73 17040 3840 580 498 120
    5D-3-1112       64 10560 5760 164 164 164
    5D-5-113        321 230760 92760 4946 4946 0
    5D-5-131        81 52080 27120 656 656 0
    5D-5-311        237 92640 53040 738 738 0
    5D-5-1112       264 32160 12000 0 0 0
    5D-6-113        321 230760 92760 4946 4946 0
    5D-6-131        237 92640 53040 738 738 0
    5D-6-311        81 52080 27120 656 656 0
    5D-6-1112       264 32160 12000 0 0 0
    7D-7-1114       1232 344640 139200 2460 2460 1148
    7D-7-1132       3364 665040 344160 30960 30960 7216
    7D-7-1312       2008 269400 175440 6038 5574 656
    7D-7-3112       2008 269400 175440 6038 5574 656
    7D-7-11122      2950 225600 93120 928 928 928

W=3 D 全排除。W=5 D の masks 5,6 は全排除（R01 の no-cross 排除から cross も含めた範囲に拡張）。W=5 C は (2,1,2) のみ。W=7 の最後の行も全配分の検査を完了した。928 対応すべてが no-cross であり、W_S=4 に集中する。W=1 A も残る。

**7D-7-11122 の追試（全8配分、2026-12-14 JST）。** W_S は正方形上の refined flats 数。X,Y,Z は disks（それぞれ tip counts (2,0),(2,0),(0,7)、各 w=1）、A,B は tip-free chi=0（各 w=2）。A,B の annulus/Mobius の全4選択、各 cap への flat 配分、両 endpoint orders を検査した。以下は実行済みの専用版 `outer47_last.cpp` の stdout/stderr 集計。core は unique-annulus filter を適用しない（nondisk が2個）。cross は最後まで残った対応のうち cross を含む数。

    W_S  layouts  match   length  circuit  phys  core  cross
     0        0       0        0        0     0     0      0
     1        0       0        0        0     0     0      0
     2      240    5760        0        0     0     0      0
     3       24    2880        0        0     0     0      0
     4     2296   85440    46080      928   928   928      0
     5       32    7680        0        0     0     0      0
     6      358  123840    47040        0     0     0      0
     7        0       0        0        0     0     0      0
    sum    2950  225600    93120      928   928   928      0

W_S=7 の零件は直接にも確認できる。Z の唯一の square flat は disk の sole-cap vertex なので両 incident flags が cross を要する。全 short vertices が Z である以上、対応する square interval の両端が Z でなければならない。しかし square 上に Z は一頂点だけであり、不可能。W_S=0,1 は X,Y の p=0 と根の必要数2で排除される。

従ってこの inventory の cross 型は全排除、no-cross 型は R01 §6.2 の二つの混合 tip-free annulus と対向する真の根の型のみ残る。928 件は有限外周必要条件を満たす対応の数であり、実際の分割解の数ではない。今回未完走の外周台帳はなくなったが、この残存型の内部実現性は未決着。

### 5.3 再現コード

[outer_round02.cpp](outer_round02.cpp) は、ローカルで実行した二つの C++17 検査器の共通化版。実際の除外件数は、上記の実行版に由来する。共通化では定数・重複部分の整理と、結果表に使わない optional scale filter の除去を行った。リモート共通化版そのもののビルドと全再実行は本ラウンドでは未確認であり、実行版と共通化版の byte-level 同一性は主張しない。再現確認の際は次の手順で表の core までを比較する。

    g++ -std=c++17 -O3 outer_round02.cpp -o outer38
    g++ -std=c++17 -O3 -DSQUARE outer_round02.cpp -o outer47
    ./outer38
    ./outer47 1
    ./outer47 3
    ./outer47 5
    ./outer47 7D-7-1114
    ./outer47 7D-7-1132
    ./outer47 7D-7-1312
    ./outer47 7D-7-3112
    # 最終行の独立実行:
    ./outer47 7D-7-11122

最終行は実行済みの専用版 [outer47_last.cpp](outer47_last.cpp) でも再現可能。共通版の SQUARE 分岐を対象 inventory に特化し、p=(0,0,4,1,1) を明示、nd=2 なので恒等的に通る coreok を除去、cross の通過数を追加した。その他の列挙・整数フィルタは同一。全配分を一括処理せず以下を独立実行した。

    g++ -std=c++17 -O3 outer47_last.cpp -o outer47_last
    for w in 0 1 2 3 4 5 6 7; do ./outer47_last "$w"; done

実行版の Git blob SHA は c3239ae77c003d47cc42c964fdee0cc666527159、SHA-256 は 5ec4609e25faa1752e06497d1b5a0cf16b98863b5f450e1a4437f12aa1bc3d9e。コミット 795e5fc1fff407b84e9bb7629323aefbd40cee07 のリモート blob と実行時の blob が一致することを確認した。

第一引数は inventory prefix、第二引数は任意の long-cap flats 数制限。全数表では第二引数なし。layouts は各 topology 選択込みの candidate partner list が空でない layout 数。match は全 pairings、length, circuit, phys, core は順次検査通過数。正の counts は未知の実現可能性を表す。counts の再実行確認をせずに独立検証済みの定理と呼ばない。

## 6. Fixed-length preserving-return direct obstruction

内部の頂点数制御を中間必須課題としないため、B8 §7.3–7.4 の two-scale argument を次の形で他対に適用する。

### 6.1 定理

connected N、disk 群と唯一の annulus（core linear holonomy nonidentity）、外周 return が全て orientation-preserving とする。両親の各 exterior interval length が

    l_e = a_e L + b_e, a_e,b_e in Q

に固定され、pair の両者で同一係数を持つ。各 long full side の coefficient sum は (1,0)、short は (0,1)。実際に成り立つ equal-area ratio L^2 は負の実共役を持つ。両親の単位辺 double areas を A_m, A_n とし、共通実 cyclotomic field の embedding sigma で A_m^sigma, A_n^sigma が異符号とする。

各 full side 内の ordered interval list 上で

    B = sum_s sum_{i<j in s} |a_i b_j - b_i a_j|.

B^2 < 4 |A_m^sigma A_n^sigma| ならこの型は不存在。

証明。H を N loop の F への像。visible linear group は aligned frames の有限 rotation group T。唯一 annulus connector b で F=<H,b>。G preserving の場合は §4 case2 で矛盾。従って b reversing, G=T semidirect C2。その reflection 軸は未知かもしれないが、共通 frame を回転して reflection を complex conjugation とすれば、全 relative owner matrices は totally real cyclotomic field K にある。original reference cap directions は K(i) にあり、actual cap directions は共通未知の unit scalar omega を掛けたものになる。

long scale を complex variable Y、short scale を X として、各 interval の complex vector を reference tangent times (a_e Y+b_e X) とする。paired exterior vector equation は preserving のため任意 X,Y で成立。row の係数和により cap closure も成立。actual は X=omega,Y=L omega なので非零。cap origins, owner translations を変数とし、actual finite exterior return words の endpoint equations を課す。word の linear parts は固定された K matrices だから、これは Re/Im X,Y と translations に関する homogeneous K-real-linear system。実数の非零 scale solution の存在から、Gaussian elimination と base extension により非零 scale を持つ K-valued solution が存在する。内部の全頂点変数を導入する必要はない。

B8 §7.4 の HD argument（disk boundaries trivial、annulus の二境界の signed height displacements cancel）により、その全 formal endpoint solutions の directed double cap area は零。これは arbitrary complex scale の within-side area correction を含む。実際、side chord の項のほか、ordered interval vectors の determinant sum を足すと

    Q(X,Y) = A_m |Y|^2 - A_n |X|^2 + D Im(conj(Y) X),
    D in Q, |D|<=B.

K-valued solution に sigma の実延長を適用する。cyclotomic extension は totally real であるため、延長は実であり、座標の非零性は保持される。両 diagonal は同符号、determinant は |A_m^sigma A_n^sigma|-D^2/4>0。共役された形式は definite で非零 scale において零にならない。矛盾。

この定理は all-preserving exterior returns に限定する。visible reflecting の場合に同じ complex scale を paired vectors に掛けてよいとは限らない。特に G が infinite の残余に対し、未知の角の coefficient field が totally real と仮定してはならない。

### 6.2 (3,9)

T4 §5.1 の A/B では length freedom zero、unit short sides、long side lengths 1,l=L-1 又は 1,s,s with s=(L-1)/2（任意の順序）。unique annulus の core は order9。二つの singly split sides が各1、doubly split side が1 の補正上界を持つので B<=3。

A_3=sqrt(3)/2、A_9=(9/2)cot(pi/9)。Q(zeta_36) の q=25 embedding は i を固定し、A_3 を正に保ち、A_9 を -(9/2)cot(2pi/9) に送る。cot(2pi/9)>1、sqrt(3)/2>1/2 から |A_3^sigma A_9^sigma|>9/4。よって all-preserving-return 型は §6.1 で排除される。A 型には same-directed-order pair の既知の制約もあるため、この定理は主として B 型で意味を持つ。これは先行する符号排除と重複しても成立する統一直接証明。B の reflecting returns はなお未決着。R01 N9-ADJ と T8 の sharp-core 問題は解消していない。

### 6.3 (6,8)

T8 §6.5 の W=4 の E4,M41,M42 は fixed scalar vectors、unique half-turn annulus を持つ。short side1、long side L とする。補正 B の評価は各 split full side の ordered coefficient determinant の絶対値和だけで得られる。

- E4: H halves L/2, O split intervals L/2 and 1-L/2。二 O split sides が各1/2、B<=1。
- M41: H side 1,(L-1)/2,(L-1)/2 と別 H halves L/2、O halves 1/2。B<=1。
- M42: H side 1,L-1 と別 H halves L/2、O side L-1,(2-L)/2,(2-L)/2。B<=2。

A_6=3sqrt(3)、A_8=4(1+sqrt(2))。sqrt(3)->-sqrt(3), sqrt(2) fixed の実 embedding は共通実 cyclotomic field に延長する。|A_6^sigma A_8^sigma|=12sqrt(3)(1+sqrt(2))>1。従って W=4 の三 inventory の all-preserving exterior returns は全部排除（先行の個別符号排除との重複は許す）。これは角度・内部頂点数を増やしても回避できない。reflecting returns が残る。W=6 の E61,E62,E63 では未固定の正長変数があり、この固定係数版からは全排除できない。

### 6.4 有限化の残課題

T6 ANG-FLOW では完全外周記録があるとき、disk の endpoint spine は tree、annulus は一つの cycle を持つ。tree の bridge flow は cut-demand で決まり、有限角 alphabet と有限長 alphabet を得ても、corner count を制御する必要がある。T7 BLOCK-PACK の nonreversal gap が一様なら bounded count が得られるが、T8 の sharp sectors を含む unicyclic graph では未証明。有限 outer profiles を列挙できることと、有限内部幾何への帰着は異なる。

今回は (3,8) W=3 および (6,8) W=4 について外周形式の conjugate inertia も試験したが、全残余の矛盾は得られなかった。浮動小数点探索、macro disk-tree 角度配置試験、有限体での Witt invariant の探索は行ったが、網羅的な厳密証明の形には至らず、どの数値棄却も新たな不存在の根拠にしない。実際に任意 Jordan 証人を排除できる条件に限って §§2–6 に残した。

## 7. C12 の実際の確定状況

| 対 | 4-piece status | d_J の既知範囲 | Round 02 |
|---|---|---|---|
| (3,4) | 存在（既知） | 4 | 変更なし |
| (3,5) | 未確定 | 4–6 | 新しい終端証明なし |
| (3,6) | 未確定 | 4–5 | 新しい厳密構成なし |
| (3,8) | 未確定 | 4–7 | W=5 を二 inventory に限定する有限外周検査 |
| (3,9) | 未確定 | 4–8 | 固定長 all-preserving 型の統一排除、reflecting 残余 |
| (4,5) | 未確定 | 4–6 | 新しい終端証明なし |
| (4,6) | 未確定 | 4–5 | 新しい厳密構成なし |
| (4,7) | 未確定 | 4–7 | W=3,5 の部分 inventory 排除、W=7 全行完走（最後の型の cross 全排除、no-cross 928件残存） |
| (4,8) | 未確定 | 4–5 | 新しい終端証明なし |
| (4,10) | 未確定 | 4–7 | 新しい終端証明なし |
| (5,6) | 未確定 | 4–7 | 新しい終端証明なし |
| (6,8) | 未確定 | 4–7 | W=4 all-preserving 型の固定長直接排除 |

存在1、不存在0、未確定11。上界・下界は R01 と同じであり、C12 の完全分類は未達。今回の中心を外周有限検査と固定長直接排除に置いた結果、(4,10),(5,6) を含む全重点対について終端判定まで同時に実行することはできなかった。今後の最短の証明課題は、(3,8) W=5 の二 inventory を実在帯追跡で閉じ、W=3,7 も同時に閉じるか、(6,8) の既知6 inventory に reflecting を許した直接排除を得ることである。これを完了したものとして扱わない。

保存先は Round01 から同じ独立研究ブランチ research/regular-polygon-four-piece-completion。既存固定入力および Context は変更しない。
