# 正多角形間の最小分割数 — 独立研究 Round 01

2026-12-14 JST。対象は等面積の異なる正多角形、任意の非退化閉 Jordan 円板、個別平面等長変換（鏡映可）、厳密閉被覆、各配置で内部が対ごとに素。境界の面積零・整長性・多角形性は仮定しない。

## 0. 数値成果

**ODD-MULTIPLE（奇数親・2 mod 4 倍率の下界強化）**

奇数 m≥5、整数 b≥2、b≡2 (mod 4)、n=bm に対して

    d_J(m,n) ≥ (n+10)/4.                           (OM)

右辺は整数。特に b≥6 の無限系列で、固定入力の J-BOUND の整数値 (n+6)/4 を1引き上げる。例：

| (m,n) | 従来の一般下界の envelope | OM |
|---|---:|---:|
| (5,30) | 9 | 10 |
| (7,42) | 12 | 13 |
| (9,54) | 15 | 16 |
| (5,50) | 14 | 15 |
| (11,66) | 18 | 19 |
| (13,130) | 34 | 35 |

b=2 は新数値成果ではない。m=5 は Theory R02 PD10、m≥7 は Theory R03 DOUBLE3 により既に同じ下界が得られている。本稿はそれらも統一的に再導出する。特に (5,10) の四ピース不存在は既知であり、C12（Dudeney を含む12候補、残り11未解決）を変更しない。五つの優先対の上下界、新たな厳密最小値、新たな上界構成については更新なし。

この結果は任意 Jordan 証人の外周帰還だけで等号を排除する。多角形化、一穴トーラスの解決、内部語長上界は使わない。固定入力の紙上定理を利用した新しい数学的証明であり、Lean・第三者査読・既存全証明の再監査は目的としない。文献全体での優先権は主張しない。

## 1. 固定入力

- [一般下界 R01–09](https://github.com/tara-sooo/math/tree/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds)：B1 有限物理グラフ・有限外周帰還・ANGLE/EULER、B2 DFA_ext、B9 §§5,9 LOW2-HT。
- [分割構成 R01–03](https://github.com/tara-sooo/math/tree/2f7c7e546cf7ef506cc49b1693ab7b5e91772cb3/research/regular-polygon-dissection-constructions)：既存上界と限定構成探索の範囲。
- [4ピース分類研究](https://github.com/tara-sooo/math/blob/dd41af06f2272c5a594d47b7d56f4ff2092e84be/research/regular-polygon-four-piece-classification/PROOF.md)：独立分類定理1・2。OM は定理2の多角形性に依存しない。
- [一般理論 R01–08](https://github.com/tara-sooo/math/tree/f38a5fa05cf49110997a1d8f084502750e80b929/research/regular-polygon-dissection-theory)：T2 §§2–3 CF、ICG、WCG、PD10、T3 §§2–5 IRR、CAP、DOUBLE3、T8 最終 C12。
- [証明手法統合 R01–02](https://github.com/tara-sooo/math/tree/40b63e60e783561baaaf989e479ccf9580f3d761/research/regular-polygon-dissection-method-integration)：I1 §§2,3,4 J-ROW, J-PIN, J-ROWS, J-DISK, J-BOUND, J4、I2 §2 DEF+, SAT-PARITY。
- [研究経路再統合 R01](https://github.com/tara-sooo/math/blob/12b13d8df737b21c76751b9fd799f0143ebd64c5/research/regular-polygon-dissection-resolution/ROUND-01.md)：優先5対の範囲と未解決事項。

新ブランチの基点には指定された研究経路再統合 R01 の固定コミット 12b13d8df737b21c76751b9fd799f0143ebd64c5 を選択した。既存の研究・形式化ブランチおよび Context には書き込まない。

## 2. 外周資源の準備

I1/I2 の記法を用いる。補曲面 P の両親 tip 数を r,v、refined flats を w(P)、Euler 特性を χ(P) とし、W=Σw(P)。有限外周帯近傍 N は両 cap を含む。その成分は各々少なくとも一 cap を含み、cross return があれば連結。N の boundary circuits は P の境界に対応し、各 circuit は少なくとも一 refined exterior vertex を含む。tip-free disk は無く、tip-free P の w は正の偶数。これらは B1/B2/I1 の既存 interface である。

    δ=2r/m−2v/n ∈ Z,  w(P)≡r+v−δ (mod 2),
    4k=m+n+4+W−2Σχ(P).                            (E)

T を disks 数、t を mixed-tip disks 数、u を pure-tip disks のうち odd w の数とする。mixed/pure は tip の種類による分類であり、反対側 cap の flat の有無とは区別する。

外周 row graph の頂点は full sides、辺は実在外周帰還の区間対。full side 内の flats で隣接区間端を結び、tips で切ると terminal paths と flat-only circuits が得られる。各 row component F で、2x は異なる rim の tip flags を結ぶ cross terminal paths の数、y_R,z_R は rim R に戻る odd/even-flat paths の数、y=Σy_R,z=Σz_R。c は flat-only circuits 数、o はそのうち odd の数、ι は linked かつ x=0 の indicator、B_F は row graph cycle rank、d=B_F−c−ι≥0。q_F は F の refined flats 数。I1 §2 の厳密式は

    ℓ_R=x+y_R+z_R,  ℓ=2x+y+z,
    q_F=ℓ+2B_F−2,
    q_F=x+y+2c−o+2ι+σ_F,
    σ_F=2d+x+z+o−2≥0.                             (ROW)

さらに B_F=c,o=0 なら F の各 rim の row 数は偶数。B_F=c+ι,x≤1,o=0 の linked F では両 rim に even return が必要。これは同じ side 長の符号付き和と長短辺長比の無理性に基づく I1 §2.4 の rank/parity test である。

g=gcd(m,n), A(j)=gcd(j−2,4), H=max(g,A(m)+A(n))。
α≥A(m), β≥A(n), α+β=H を取り ω(P)=αr/m+βv/n。
B_*=m+n+6−H, s=4k−B_*。
I2 §2 DEF+ を用いる：

    F1=H−(2T−t−u) ≥0,
    F2=2(T−Σχ(P)) ≥0,
    F3=W−t−u ≥0,
    s+2=F1+F2+F3,
    F3=(X_c−t)+(Y−u)+R'+2I+Σ ≥0.                (DEF+)

ここで X_c=Σ_F x、Y=Σ_F y、R'=Σ_F(2c−o)、I=Σ_F ι、Σ=Σ_F σ_F。右辺の各項非負。F1 は mixed disk で ω−1、pure disk で ω−(2−(w mod2))、nondisk で ω の非負局所和。mixed-tip P の ω≥1、pure-tip P の ω≥1。tip-free P 一つは R' に最低2寄与する。mixed disk は2 cross paths 以上、pure odd disk は1 odd return 以上を持つ。全 tips が disks に属す場合、I1 J-DISK と tip-free reserve により F3≥2。一方が odd で mixed-tip P があれば I1 J4 により F3≥1。

## 3. 一単位 odd-return の剛性

**補題 OR1.** F3 のうち全余剰が唯一の odd return に費やされる、すなわち u=0, X_c=t, Y=1, R'=I=Σ=0 の場合を考える。少なくとも一方の rim の side 数が odd で、他方は even とする。このとき：

1. odd return の属する row component は odd rim のただ一つの full side とその二つの proper intervals を結ぶ self-pair だけからなる。その terminal path の両端はその full side の相異なる二 tips。
2. その他の linked row components はそれぞれ両 rim から2 rows を含む tree で、全 terminal paths が cross paths。その他の sole-rim components は2 whole rows の対。

証明。R'=0 は c=o=0 を含意し、I=Σ=0 より各 F で ι=0、2B_F+x+z=2。B_F=1 なら x=z=0、sole rim、全 paths が odd returns。Y=1 よりこの型は高々一つであり、存在すれば ℓ=y=1。q_F=1 で、唯一の flat による二つの proper intervals が互いに対をなす。c=0 なので一つの terminal path が full side の二つの相異なる tips を結ぶ。

B_F=0 の場合、各 rim の row 数は偶数。x=1,z=1 は linked component で両 rim に even return が必要なため不可能。従って (x,z)=(2,0) 又は (0,2)。前者は linked、後者は sole rim (ι=0)。この型に唯一の odd return があれば ℓ_R=x+y_R+z_R によりその rim の rows が奇数になり矛盾。よって Y=1 は必ず B_F=1 の一 row component にある。他の全 component の各 rim の rows が偶数なので、その一 row は odd rim に属する。その他の component の y=0 と上の (x,z) の値を合わせると結論2。□

この補題は物理根が true root か added flat かに依存しない。また cross terminal path を直接の cross interval と同一視していない。

## 4. ODD-MULTIPLE の証明

m≥5 odd, b≥2, b≡2 (mod4), n=bm。A(m)=1,A(n)=4,g=m,H=m。J-BOUND により k≥(n+6)/4。この整数下界の達成を仮定する。s=0 なので DEF+ の右辺合計は2。

### 4.1 辺長と半回転障害

短辺を1とすると

    L²=b tan(π/m)/tan(π/n)>b²≥4.

不等号は tan の (0,π/2) での厳密凸性と tan(0)=0 から従う。L は T3 IRR により無理数。さらに L² は負の実代数共役を持つ。実際 ζ=exp(2πi/n) とすれば tan 比は (ζ^b−1)/(ζ^b+1) と (ζ−1)/(ζ+1) の商である。n=2N_0, N_0 odd、j=N_0−2 と置くと gcd(j,n)=1（gcd(N_0−2,2N_0)=gcd(N_0−2,4)=1）。ζ→ζ^j は cyclotomic automorphism で、

    b tan(jπ/m)/tan(jπ/n)
       = b tan((b/2)π−2π/m)/tan(π/2−2π/n) < 0.

m≥5,n≥10 より分母正・分子負。どちらの辺数も4で割れない。従って B9 §9 LOW2-HT が適用できる：N 連結、disk 以外の補曲面が唯一の rank-one tip-free w=2 成分なら不可能（Möbius を排除し、annulus では二つの singleton-flat circuits の半回転を排除）。この定理は曲線境界を許したまま使う。

### 4.2 重み1の tip inventories

m≥7 なら α>1, β>4, α+β=m と選ぶ。pure m-tip group は r=m、ω=α>1、w odd。pure n-tip group は v=n/2 又は n、ω=β/2>2 又は β>4、w even（n/2 odd, δ=−1 又は −2）。従って pure disk の欠損は厳密に正。

mixed group では r/m−v/n∈{−1/2,0,1/2}。δ=0 なら v=br, ω=r。δ=1 なら r≥(m+1)/2 で ω=r−β/2≥(α+1)/2>1。δ=−1 なら ω=r+β/2>1。ゆえに重み1の唯一の mixed 型は (1,b)。この型は w odd。

m=5 では α=1,β=4。重み1の mixed 型は br+4v=5b を満たし、b≡2 (mod4) より r は odd、従って

    A=(1,b),    B=(3,b/2).

両方 w odd（B は δ=1）。欠損零の pure disks は m-tip 全体（odd w）と n-tip 半分（even w）だけ。もし mixed groups があり全 mixed groups が重み1、pure disks が欠損零なら pure m group は無い。A,B, pure n-half group の数を a,e,f とすると

    a+3e=5,    a+e/2+5f/2=5.

従って e=f, e=0 又は1。全 inventory は A×5、又は A×2, B×1, pure n-half×1。後者の pure n-half は even w。

### 4.3 全 tips が disks に属す場合

J-DISK と DEF+ より F3≥2。従って F1=F2=0,F3=2。全 nondisks は χ=0、全 disks は各々 weight inequality equality。少なくとも一 tip-free nondisk があり、各々 R' に2以上を消費するので唯一。m≥7 ではすべて m 個の A 型 disks、m=5 では §4.2 の mixed inventory、又は純粋な m-tip disk と二つの n-half disks である。

mixed inventory なら u=0、W=t+2。各 mixed disk は w odd≥1、pure n-half disk は w≥0。tip-free nondisk は w≥2 なので、ちょうど w=2。そのほか全て disks、mixed disk により N 連結。§4.1 LOW2-HT 矛盾。

pure inventory は m=5 のみ。t=0,u=1,W=3。m-tip disk w=1、二つの n-half disks w=0、唯一の tip-free nondisk w=2。N 連結なら LOW2-HT。N 非連結なら全 disks は一方の cap に属し、唯一の nondisk が両 cap を接続するためその二つの flats は各 cap に一つずつ。m-rim の総 flats 数は2となる。cross return が無ければ m+W_m は偶数でなければならず、5+2 が odd となり矛盾。

### 4.4 tip-bearing nondisk と mixed-tip P が存在する場合

F1≥1,F3≥1 なので F1=F3=1,F2=0。唯一の tip-bearing nondisk の重みは1で、他の全 disk 局所欠損は0。m≥7 では §4.2 より全 tip groups は A 型。m=5 でも nondisk は mixed である（pure m group は mixed と共存できず、pure n group の weight≥2）。従って §4.2 の二種類の mixed inventory のいずれか。いずれも u=0、W=t+1、mixed group の数が t+1、各々 w odd≥1。よって mixed groups は各 w=1、残り pure disk は w=0、tip-free nondisk は存在しない。

唯一の nondisk P のある boundary circuit に両 rim の tips があれば、その circuit だけで2 cross terminal paths 以上。従って X_c≥t+1。DEF+ の F3=1 を全て使い切り、Y=R'=I=Σ=0。I2 SAT-PARITY により odd return の無い m-rim の rows 数は even、矛盾。

従って P に mixed-tip boundary circuit は無い。P 自体は mixed、χ=0 なので annulus であり、二つの boundary circuits はそれぞれ一方の tip 種類を含む。tip-free circuit は無い。P の唯一の flat は、これらの pure-tip circuits のどちらかの same-rim terminal path に属す。両 circuit 上の flat 合計1は odd return を強制する。従って Y≥1。F3=1 から Y=1,X_c=t,R'=I=Σ=0 で補題 OR1 が適用できる。

odd return は m-rim の一 full side を通り、相異なる二つの m tips を P 内に持つ。従って P は A 型ではない。m≥7 の全 inventory は排除。m=5 の残りは P=B、二つの A 型 disks と一つの pure n-half disk であり、t=X_c=2。OR1 の linked tree は一個で、m-rim から相異なる二 full sides を含み、その4つの terminal flags がすべて cross paths に属す。しかし P の circuits には cross terminal paths がなく、pure n-half disk には m-tip flags が無い。従って二 full sides の全端点は二つの A 型 disks にある二つの m tips だけ。単純正五角形の相異なる二 full sides が同じ二頂点を結ぶことはない。矛盾。

ここでは long-side interval の partner と terminal path を区別した。linked tree の端点 flags 全部が cross paths に属すという ROW の equality consequence を利用し、外周の曲線化可能性は問わない。

### 4.5 tip-bearing nondisk があり mixed-tip P が存在しない場合

全 tip groups は pure。m-rim の tip group は全 m tips の一つ、n-rim は全 n tips の一つ又は二つの half groups。disk score 2T−t−u は m-tip disk なら1、n-tip disk なら2ずつ（parity は §4.2）。少なくとも一 tip-bearing nondisk があるため score≤4、従って F1=m−score≥m−4。m≥7 は F1≥3 で不可能。

m=5 では F1≤2 に必要な score≥3 から次の二型だけ。

- m-tip nondisk と二つの n-half disks：score4, F1=1, t=u=0。
- m-tip disk、一つの n-half disk、一つの n-half nondisk：score3, F1=2, t=0,u=1。

F2 は非負偶数なので両型 F2=0。F3 はそれぞれ1,0、いずれも W=t+u+F3=1。tip-bearing nondisk は唯一、tip-free nondisk は w≥2 のため存在しない。唯一の flat が短辺側なら長辺はすべて whole L>1 で cross 不可能。長辺側ならただ一 long side が二つに分割され、他は whole L。cross があれば両 proper intervals とも cross する必要がある（片方だけではもう片方が同じ長さの未使用 interval を持たない）。しかし両方の短辺 partner は whole 1 で L=2 を強制し、L>2 に反する。よって no-cross。

no-cross の parity により唯一の flat は m-rim にある。第一型では nondisk の唯一の flat は自身に属す（他の半 n disks は even w）。第二型では m-tip disk の odd w に消費され nondisk に flats は無い。従っていずれも nondisk の全 refined vertices は一方の cap 上だけ。N は非連結で、どの boundary circuit も refined vertex を持つので nondisk は両 cap を接続できない。他の全補曲面は disks で一境界だから、X の連結性に反する。

§§4.3–4.5 が全場合を排除する。従って k=(n+6)/4 は不可能であり整数性から OM が従う。□

## 5. 既存下界との比較・適用範囲

本系列は H=g=m なので I1 J-STRICT-GCD (H>g) では改良されない。I1 §8.3 により GEN/CG/CG0 は J-BOUND 以下。T3 CAP の B(0,0) は、mixed 型 (1,b) があるため c_*≤1+b かつ G=m から m に等しい。従って CAP の最大 J(m,n)≥m、CAP≤1+ceil((n+1)/4)=(n+6)/4。T3 §4 により ICG/WCG も CAP 以下。T3 DOUBLE3 は b=2 のみ。固定入力の個別四・五ピース排除は b≥6 の本系列の試行下界（最小9）より小さい。よって表の b≥6 の値はこれらの固定入力の既存下界 envelope を実際に1改善する。比較対象は固定原稿であり全世界の未調査文献ではない。

整数式のみなので再現コードは不要だが、表は以下で再現可能。

    for m,b in [(5,6),(7,6),(9,6),(5,10),(11,6),(13,10)]:
        assert m>=5 and m%2==1 and b%4==2
        n=m*b
        assert (n+6)%4==0
        print(m,n,(n+6)//4,(n+10)//4)

倍率 b=4,8,…、奇数倍率、m=3、非倍数の親への無条件拡張は主張しない。特に LOW2-HT の半回転が2倍の visible rotation になり得る場合には §4.1 を流用できない。OM は n の主項 n/4 を変えず、下界の定数項を改善する。

## 6. 構成・分類・最小値の現在地

Construction R01–03 の既存の厳密上界と限定探索を出発点としたが、新しい上界の完成には至っていない。新しい固定運動探索や数値フィットの失敗を一般不存在として数えていない。

| 対 | 今回終了時の範囲 |
|---|---|
| (3,5) | [4,6] |
| (3,6) | [4,5] |
| (4,5) | [4,6] |
| (4,6) | [4,5] |
| (4,8) | [4,5] |
| (5,10) | [5,9]（既知 PD10、OM からも従う） |

四ピース候補集合は既存の C12 のまま：

    {(3,4),(3,5),(3,6),(3,8),(3,9),
     (4,5),(4,6),(4,7),(4,8),(4,10),
     (5,6),(6,8)}.

Dudeney (3,4) の4が既知の厳密最小値。新たな厳密最小値や4ピース分類の新規除外はない。今回の新規数値成果は OM の b≥6 系列であり、Jordan/多角形同値性の改善を成果指標にしていない。

今後 OM の端点資源を slack≥1 の場合にも使えるように拡張するには、odd return が複数の row components に分散する場合の端点在庫を評価する必要がある。単一の奇 return に限る補題 OR1 をそのまま使うことはできない。n/m が4の倍数の場合や両偶数親には別の等号障害が必要。

