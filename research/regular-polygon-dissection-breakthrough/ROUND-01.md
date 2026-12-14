# 正多角形の4ピース完全分類・最小値同値性 — 独立突破研究 Round 01

2026-12-14 JST. 等面積の異なる正多角形、非退化閉 Jordan 円板、厳密閉被覆、内部の対ごとの素性、個別平面等長変換（鏡映可）。整長性、境界面積零、全内部同期は仮定しない。

## 0. 結果と到達点

本ラウンドの完全証明：

- **ORBIT-HALL**：指定された任意の有限個の実在候補運動について、generic orbit 上の二部グラフの有限 Hall 条件は Jordan 証人の必要条件。有限の開いた欠損証明書は任意 Jordan 境界を排除する。
- **AREA-HALL**：任意の可測部分集合について面積 Hall 不等式が必要。Jordan 境界の面積を零とは仮定しない。平面等長変換群の amenability と Baire genericity を組み合わせる。
- **FRACTIONAL-EXACT**：面積 Hall 条件は指定運動に対する分数的面積配分の必要十分条件。従来の候補運動の両方向被覆・一意所有権伝播とは異なる構成探索の緩和問題を与える。厳密閉 Jordan 円板の存在との同値性ではない。
- **OCT-TRANSLATION-RANK**：等面積正方形―正八角形の全4ピース以下の Jordan 証人において、全 owner motions の線形部分が共通であることは不可能。相対親角、相対並進、境界の滑らかさを任意とする。有限外周帰還から得る方向別頂点 coset 不変量と有理階数による厳密排除。親の辺方向が一致する場合の2304通り、しない場合の16通りの整数検査を実行した。
- 具体的な4並進候補について両方向完全被覆が成立し、欠損 orbit の全頂点に少なくとも2選択肢があるにもかかわらず、12対9の厳密 Hall 欠損で排除されることを示した。これは全運動空間の探索ではなく、候補構成の検証器の厳密なテストである。

**目標の C12 8/12 は未達。7/12 を維持する。** (4,8) の共通線形部の不存在は全運動の不存在ではない。相対回転や鏡映をもつ証人の存在、及び別運動での同数多角形構成を排除・確定していない。新たな4ピース多角形証人なし。数値最小値の更新なし。

## 1. 固定入力と今回の範囲

次の固定点を利用した。最新ラウンドの成果・残余を確認し、必要な箇所を読み込んだ。全面再監査は目的ではない。

- [直接証明短縮 R01–03](https://github.com/tara-sooo/math/tree/2288380d01ff40753cc95f5d3b06d58f5975d3af/research/regular-polygon-dissection-direct-shortening)：R1 §5, R2 §5, R3 §§0,5–7。
- [外部証明手法との統合 R01–02](https://github.com/tara-sooo/math/tree/40b63e60e783561baaaf989e479ccf9580f3d761/research/regular-polygon-dissection-method-integration)：R2 §§0,8,10–13。
- [正多角形同値性 R01–04](https://github.com/tara-sooo/math/tree/5ac498213e53b94b27ab53289c4eb70764532325/research/regular-polygon-dissection-equivalence)：R4 §§6–8、R3 §1,§8.4。
- [一般下界 R01–09](https://github.com/tara-sooo/math/tree/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds)：特に [R01 §1.2](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-01.md) の有限外周帰還（以下 B1）。新しい rank 証明はこの紙上定理を使用する。
- [正多角形一般理論 R01–08](https://github.com/tara-sooo/math/tree/f38a5fa05cf49110997a1d8f084502750e80b929/research/regular-polygon-dissection-theory)：R08 の C12 台帳。
- [分割構成 R01–03](https://github.com/tara-sooo/math/tree/2f7c7e546cf7ef506cc49b1693ab7b5e91772cb3/research/regular-polygon-dissection-constructions)：R3 §§0,2 の MFPROP（多運動強制領域伝播）。

従来の端点木・トーラス分類の追加細分化を主経路としない。今回の Hall 定理は B1 の有限物理グラフにも依存しない。rank 定理は B1 の有限外周帰還だけを用いる。新規性は固定入力の読んだ範囲との比較であり、一般 equidecomposition 文献における各不変量の初出を主張するものではない。

## 2. ORBIT-HALL：任意 Jordan での有限欠損証明

親を S,T、候補運動を g_1,...,g_k とし、G をこれらが生成する平面等長変換の可算群とする。親は閉多角形とする。証人 E_i が存在すると仮定し、source で E_i、target で g_i E_i とする。

任意の Jordan 円板の境界は閉 nowhere dense である。さらに非恒等平面等長変換の固定点集合は空集合・点・直線のいずれかで nowhere dense。したがって、全 owner boundaries（両配置）及び親境界の全 G 逆像と、非恒等 G 元の全固定点集合を除いた集合 U は Baire の定理により dense G_delta、G 不変である。固定点集合をすべて除くことは作用の free 性を保証する。

x∈U に対して、左頂点を Gx∩int(S)、右頂点を Gx∩int(T) とし、左右のコピーを区別する。辺は y→g_i y が右頂点になる場合に限る。x の orbit 上で各左頂点は一意の source owner interior に入り、その像は対応 target owner interior に入る。target の一意の interior ownership を逆に用いると、実在証人はこの二部グラフの完全 matching を与える。よって任意の有限左頂点集合 A、有限右頂点集合 B に対して

    |N(A)| >= |A|,    |N(B)| >= |B|.

ここで N は許容候補運動の全隣接点集合（逆向きでは g_i^(-1)）。同一点の左右コピーは区別し、同じ側の重複頂点は一度だけ数える。

**厳密な有限排除法。** 有限個の G 元から sample 頂点を作り、相対親包含と候補運動による全隣接点を調べる。ある開近傍の全 sample base x において、同じ group-element coincidences と同じ包含／非包含を保ち Hall 欠損があるなら、その開集合には U の点があるため証人は不可能。特定の一点にだけ現れる偶発的な固定点・一致を一般の欠損としてはいけない。逆に有限 Hall 条件だけで Jordan 証人の存在を主張してはいけない。

この証明は正の面積をもつ可能性のある Jordan 境界を measure-zero と見なさない。Baire による genericity で処理する。

## 3. AREA-HALL と分数的構成緩和

### 3.1 可測面積不等式

任意の Lebesgue 可測 A⊂S, B⊂T について

    N(A) = T ∩ union_i g_i A,
    N(B) = S ∩ union_i g_i^(-1) B,
    area(A) <= area(N(A)),
    area(B) <= area(N(B)).                     (AREA-HALL)

証明。先に A を有限多角形和とする（境界の選び方は測度に影響しない）。G は E(2) の部分群で、並進の可換正規部分群、回転の可換商、位数高々2の商からなる有限段階の拡大として amenable である。従って任意の eps>0 に対し有限非空 F⊂G が存在して

    |F union (union_i g_i F)| <= (1+eps)|F|.

ここで使う離散群の Følner 性は標準的な amenability の性質であり、次の初等的な拡大論でも足りる。可換群では有限個の指定元が生成する有限生成可換群内の大きな箱を取る。拡大 1→K→G→Q→1 ではまず指定有限左移動について Q 内の有限 Følner 集合 C を取り、C の各元の代表 r_c を選ぶ。移動後も C に属する各 g,c について g r_c=r_{gc} k_{g,c} と書く。有限個の k_{g,c} に対して K 内の一つの有限 Følner 集合 D を選び、F=union_{c∈C} r_c D とする。商境界の割合と K 内の境界割合をそれぞれ任意に小さくすれば所望の有限左移動の境界割合が小さくなる。この操作を上記有限段階に適用する。

generic x では §2 の完全 matching により

    sum_{f∈F} 1_A(f x)
       <= sum_{h∈union_i g_i F} 1_N(A)(h x).

実在像が右側の別々の点であることを使う。free action により group 元の重複だけを除けばよい。各 indicator の不連続点は有限多角形境界の逆像に限られるので、この不等式は dense U から、その有限閉零面積集合の外の全 x に延長される。ここで積分するのは多角形集合の indicators であり、owner boundaries の indicators ではない。等長変換による面積保存を用いて全平面で積分すると

    |F| area(A) <= |union_i g_i F| area(N(A))
                <= (1+eps)|F| area(N(A)).

eps→0。右から左も同様に g_i^(-1) を使う。任意可測 A は S と有限長方形和との共通部分で対称差面積が任意に小さくなるよう近似できる。N の対称差面積は高々 k 倍の近似誤差なので極限で全可測集合へ延長。B も同じ。□

### 3.2 FRACTIONAL-EXACT：面積 Hall の正確な意味

面積が等しい親 S,T と指定候補運動に対し、次の緩和問題を考える。各 owner label i に可測関数 f_i:S→[0,1] を与え、

    f_i=0 outside S ∩ g_i^(-1)T   a.e.,
    sum_i f_i(x)=1               a.e. on S,
    sum_i f_i(g_i^(-1)y)=1       a.e. on T,

とする（S 外では零延長）。これらは面積を保存する分数的 allocation であり、ピースの indicator に限定しない。

この問題は AREA-HALL の両向き不等式と同値。

必要性は各 A 又は B 上の allocation を積分するだけである。十分性：source coverage が a.e. 成立することは A=S\union_i g_i^(-1)T を AREA-HALL に代入して従う。従って source 側の制約を満たす f=(f_1,...,f_k) 全体 K は非空。例えば最小番号の許容 label を選べる。K は L_infty(S)^k の weak-* compact convex set（単位箱、有限個の weak-* closed 線形制約・非負条件）。target 側密度 M(f)(y)=sum_i f_i(g_i^(-1)y) は weak-* continuous linear map なので M(K) は weak-* compact convex set。

任意の bounded real measurable φ on T について

    max_{f∈K} integral_T φ M(f)
      = integral_S max_{i:g_i x∈T} φ(g_i x).

最大の label を最小番号で tie-break すれば可測な f が存在する。右→左の Hall を B_t={y∈T:φ(y)>t} に適用すれば

    area(B_t) <= area({x∈S:max_i φ(g_i x)>t}).

φ に定数を加えて非負として layer-cake 積分する（親面積が等しい）と

    integral_T φ <= max_{f∈K} integral_T φ M(f).

同じことは任意の real L_1(T) test に truncation で成立する。誤差は max の積分で高々 k 倍の L_1 誤差、また M(f)≤k a.e. で一様に抑えられる。もし 1_T が M(K) に属さなければ weak-* compact convex set と一点の分離定理により、ある L_1 test がこの不等式に反する。よって 1_T∈M(K)。□

この同値性は境界を無視した分数的緩和の完成定理であり、実在の整数 allocation、連結性、非退化閉 Jordan 円板、境界の congruence、同数多角形化を保証しない。特に面積 Hall が成立しても元の4ピース問題は解けない。

構成側への用途：指定運動で強制領域の伝播が止まっても、Hall 欠損で棄却できる。逆に分数的緩和が通れば整数・位相・幾何の課題が残ることが明示される。これは候補運動を固定して判定するもので、連続的な運動空間を網羅したことにはならない。

## 4. 構成候補の厳密検査：正方形―正八角形

正八角形を

    T={ (x,y): |x|<=1, |y|<=1, |x|+|y|<=sqrt(2) }

とし、h=sqrt(2(sqrt(2)-1))、正方形 S=[-h,h]^2 とする。T の面積は 4−4(2−sqrt(2))^2/2=8(sqrt(2)−1)=4h^2。候補運動を四つの並進 d=(±1/4,±1/4) とする。

両方向被覆は成立する。S の点を各成分の符号と反対の d で写すと成分絶対値は高々 h−1/4（h>1/2）。h−1/4<1、2h−1/2<sqrt(2)。逆に T の点を符号の一致する d で戻すと各成分絶対値は高々3/4<h。これらの不等式は 0.9<h<0.92、1.41<sqrt(2)<1.42 から従う（平方で確認可能）。従って最初の bidirectional cover test は通る。

一方、target の点集合 Y を座標が各々 ±1/4,±3/4 である16点のうち四隅 (±3/4,±3/4) を除く12点とする。全て T の内部。逆移動して S 内に入る全候補 X は

    X={-1/2,0,1/2} × {-1/2,0,1/2}

の9点ちょうどである。整数座標 ±1 は S 外で、列挙した包含・非包含は全て strict。両集合を共通微小ベクトルだけ平行移動しても隣接関係は不変なので §2 の適用条件を満たし、12>9 から不存在。さらに X の全点の target 選択肢数、Y の全点の source 選択肢数はいずれも2以上。小さな共通近傍でも同じなので、この orbit 成分では通常の一意所有権伝播に開始点がない。他の orbit からは同一候補運動で到達できないため、ここでの欠損は強制選択だけからは検出されない（強制伝播の実装一般が他の検査も併用することを否定しない）。

これは実行した厳密有限検査であり、新しい構成成立ではない。また全共通線形部は次節でより強く排除するため、単一候補だけを数学的終点とはしない。

## 5. OCT-TRANSLATION-RANK：全共通線形部の4ピース排除

### 5.1 方向別 endpoint coset 不変量

全 g_i の直交線形部分が同一なら、target 配置全体に g_1^(-1) を適用して g_1=id、g_i が並進 t_i（i>=2）となる。これは元の共通線形部が鏡映でも可能。以下 target の角度・中心位置はこの正規化後のもの。G_tr=sum_{i>=2} Z t_i とする。V=span_Q G_tr は実平面を Q 上のベクトル空間と見た部分空間で、

    dim_Q V <= k-1.

この rank は通常の実次元ではない。

B1 §1.2 の実在有限外周帰還を用いる。各 paired open interval は並進で合同、対応 endpoint 差は G_tr に入る。両親の外周を正向きに取り、source の directed interval を正、target を負として数える。同 cap の帰還は内側を外側に写すので directed tangents は逆向き、異 cap の帰還は同じ向き（owner congruence は側を保存、ordinary seam switch は側を反転し、同 cap なら owner steps 偶数・switches 奇数、異 cap なら owner steps 奇数・switches 偶数）。従って符号付き directed interval pairs は coset 上で相殺する。

各無向辺方向 d ごとに、端点記号 [z] を自由可換群の生成元（z mod G_tr）とする。正向き辺 a→b には [b]−[a] を対応させ、target の符号を反転。外周の精製点は同じ full side 内で telescoping し、paired intervals の端点寄与は相殺する。従って

    sum_(S sides parallel d) ([b]-[a])
       - sum_(T sides parallel d) ([b]-[a]) = 0.     (ENDPOINT-COSET)

正負の multiplicity を保てば、各方向で正 endpoint と負 endpoint の全単射が存在し、各対応点差は G_tr⊂V。全 endpoint matching が実在 interval pairing を与えるとは仮定しない。この必要条件の上集合を有限列挙して rank 下界を証明する。

### 5.2 共通辺方向がある場合

T の中心を原点とする平行な軸を選び、T を前節の octagon、S の中心相対位置を任意とする。座標原点を S 中心へ移し T 中心を b と書いてもよい。T の無向辺方向は0,45,90,135度。S と T が一つでも共有するなら S の二方向は両方その集合に入る。T の45度回転対称性で S を軸平行としてよい。

r=sqrt(2), u=r−1, h=sqrt(2u)。1,r,h は Q 線形独立である。もし h∈Q(r) なら h²=2(r−1) の r→−r 共役が負になるが実数の平方なので不可能。

S 頂点は (±h,±h)、T 頂点は b+(±1,±u) と b+(±u,±1)。各 endpoint matching の差を

    c b + (a_1+a_2 r+a_3 h, a_4+a_5 r+a_6 h)

と記録する（c=0,±1、a_j integers）。c=0 の差はそのまま V 内。c≠0 の差は c を掛けて b+z とし、最初のそのような差を anchor b+z_0 として全てから引く。これで得る z−z_0 は V 内、b を消去している。残る整数6座標の Q 階数が実平面内の Q 階数と同じなのは 1,r,h の独立性による。b に関する仮定はない。

水平・垂直それぞれ4正 endpoint、4負 endpoint、対角二方向それぞれ2正・2負。従って 4!^2 (2!)^2=2304 cases。§6 の完全整数検査結果（cross は c≠0 の差があること）：

| rank | no cross | cross |
|---:|---:|---:|
|4|16|208|
|5|32|928|
|6|16|1104|

全候補で dim_Q V≥4。k≤4 の dim_Q V≤3 に矛盾。

### 5.3 共通辺方向がない場合

T の四方向それぞれ正負各2 endpoint なので T のみの invariant の matching は2^4=16通り。各差は b が消え Q(r)^2 に属す。§6 で8通りは rank3、8通りは rank4。後者は即矛盾。前者でも k≤4 と仮定すれば V はこれらの差の Q-span と一致するので V⊂Q(r)^2。

S の任意の一辺方向について、S のみの endpoint matching が存在する。正方形の対向する2辺の endpoint から、任意の正 endpoint と任意の負 endpoint の差は正方形の辺ベクトル又はそれに垂直な一辺長のベクトル（CCW の2辺は逆向き）。従って V は長さ2h のベクトル v を含む。しかし v∈Q(r)^2 なら

    v_x²+v_y²=4h²=8(r−1),

r→−r の共役を施した左辺は実平方和非負、右辺は負。矛盾。

以上、正方形―正八角形では、全線形部共通の任意 Jordan 証人は少なくとも5 owners を必要とする。□

この定理は非共通線形部の4ピースを排除しない。特に唯一一穴トーラスを残す非有限円弧交換型への一般適用はできない。逆に、純並進の連続的な候補位置や親角度を探索する必要はなくなった。

## 6. 再現コード

Python 3 標準ライブラリのみ。以下をファイルに保存して実行可能。外周 matching は multiset の正負端点ごとの全順列、座標は整数6係数、rank は整数の分母なし行消去（共通 gcd で縮約）。Hall sample の包含は Fraction の厳密比較。浮動小数・数値 LP の不成功は証明に使用しない。

```python
from itertools import permutations, product
from collections import defaultdict, Counter
from fractions import Fraction as F
from math import gcd

# Each point is (b, x_1,x_r,x_h, y_1,y_r,y_h).
# b is the coefficient of the unknown centre shift vector, r=sqrt(2).
def sq(x,y): return (0,0,0,x,0,0,y)
def oc(x,y): return (1,*x,0,*y,0)
P=[sq(1,1),sq(-1,1),sq(-1,-1),sq(1,-1)]
one=(1,0); u=(-1,1); no=(-1,0); nu=(1,-1)
Q=[oc(one,u),oc(u,one),oc(nu,one),oc(no,u),oc(no,nu),oc(nu,no),oc(u,no),oc(one,nu)]
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def direction(a,b):
    d=sub(b,a); x=d[1:4]; y=d[4:7]
    if not any(x): return 'v'
    if not any(y): return 'h'
    if x==y: return '+'
    if x==tuple(-t for t in y): return '-'
    raise AssertionError(d)
def groups(polys):
    ans=defaultdict(lambda:[[],[]])
    for poly,sign in polys:
        for a,b in zip(poly,poly[1:]+poly[:1]):
            p,n=ans[direction(a,b)]
            p.append(b if sign==1 else a)
            n.append(a if sign==1 else b)
    return ans
def options(group):
    p,n=group
    return [tuple(sub(a,b) for a,b in zip(p,m)) for m in permutations(n)]
def constants(rows):
    c=[]; anchor=None
    for row in rows:
        if not row[0]: c.append(row[1:]); continue
        assert abs(row[0])==1
        z=tuple(row[0]*v for v in row[1:])
        if anchor is None: anchor=z
        else: c.append(sub(z,anchor))
    return c,anchor is not None
def rank(rows):
    basis=[]
    for r in rows:
        a=list(r)
        for p,v in basis:
            if a[p]:
                a=[v[p]*x-a[p]*y for x,y in zip(a,v)]
                g=0
                for x in a:g=gcd(g,x)
                if g:a=[x//g for x in a]
        if any(a):basis.append((next(i for i,x in enumerate(a) if x),a))
    return len(basis)
def hist(polys):
    out=Counter()
    for p in product(*(options(g) for g in groups(polys).values())):
        rows=sum(p,()); c,cross=constants(rows)
        out[rank(c),cross]+=1
    return out
A=hist([(P,1),(Q,-1)])
B=hist([(Q,-1)])
print('aligned',sorted(A.items()))
print('octagon only',sorted(B.items()))
assert A=={(4,False):16,(5,False):32,(6,False):16,
           (4,True):208,(5,True):928,(6,True):1104}
assert B=={(3,False):8,(4,False):8}
# finite Hall certificate, all membership decisions exact
# (strict) square membership x^2<2(sqrt2-1) iff (x^2+2)^2<8.
def insideS(p): return all((x*x+2)**2<8 for x in p)
# octagon interior, |x|+|y|<sqrt2
def insideT(p): return max(map(abs,p))<1 and sum(map(abs,p))**2<2
moves=list(product([F(-1,4),F(1,4)],repeat=2))
ys=[p for p in product([F(-3,4),F(-1,4),F(1,4),F(3,4)],repeat=2)
    if insideT(p)]
xs={sub(y,d) for y in ys for d in moves if insideS(sub(y,d))}
assert len(ys)==12 and len(xs)==9
assert all(sum(insideS(sub(y,d)) for d in moves)>=2 for y in ys)
assert all(sum(insideT(tuple(a+b for a,b in zip(x,d))) for d in moves)>=2 for x in xs)
assert all(max(map(abs,p))!=1 for p in ys)
print('Hall',len(ys),len(xs))
```

実行結果：

```text
aligned [((4, False), 16), ((4, True), 208), ((5, False), 32), ((5, True), 928), ((6, False), 16), ((6, True), 1104)]
octagon only [((3, False), 8), ((4, False), 8)]
Hall 12 9
```

## 7. C12 台帳と残る最終命題

一般理論 R08 の C12 と、統合 R02・直接短縮 R03 の閾値同値性台帳を継承する。閾値同値性は4ピースの有無の同値性であり、厳密最小値決定とは区別する。

| 対 | 4ピース閾値同値性 | 今回の差分 |
|---|---|---|
| (3,4) | 解決済 | 変更なし（最小値4） |
| (3,5) | 未解決 | Hall 緩和を適用可能。対単位の排除なし |
| (3,6) | 未解決 | 既存4–5範囲を保持 |
| (3,8) | 解決済 | 変更なし |
| (3,9) | 解決済 | 変更なし |
| (4,5) | 未解決 | Hall 緩和を適用可能。対単位の排除なし |
| (4,6) | 未解決 | 既存4–5範囲を保持 |
| (4,7) | 解決済 | 変更なし |
| (4,8) | 未解決 | 全共通線形部の4以下不存在。12対9欠損の厳密候補検査。既存4–5範囲を保持 |
| (4,10) | 解決済 | 変更なし |
| (5,6) | 解決済 | 変更なし |
| (6,8) | 解決済 | 変更なし |

解決数7/12、未解決5/12。未解決五組の任意 Jordan 証人全体の不存在、新規4-piece polygonal witness、元の運動を変更する無条件同数多角形化のいずれも未証明。従って目標を達成したとは記載しない。

## 8. 結論と再開点

今回の独立経路は二つある。一つは owner-cylinder の残存曲面と無関係に、実在候補運動を有限 orbit の Hall 欠損、面積 Hall、分数的 allocation の順で評価する方法。もう一つは、全運動の線形部が一致する場合について、連続な並進パラメータを列挙せずに方向別 endpoint coset と Q-rank に落とす方法である。

構成側では具体的な4並進候補が両方向被覆を満たしても不存在になることを確かめた。全共通線形部を排除したので、(4,8) の4ピース構成を探すなら異なる直交線形部を必須とする。次の候補生成は相対回転・鏡映を含むものに限定できる。ORBIT-HALL の頑健な有限欠損は固定運動の不存在証明に使えるが、連続運動パラメータへの有限被覆、又は整数・Jordan allocation の構成法がなければ対全体の決着にはならない。

既存トーラス残余の円弧交換をそのまま一般の並進証人として扱うことはできない。FRACTIONAL-EXACT から連結な実在 Jordan 証人へ移ることも未証明。新規数値上界、無条件一般同値性、第三者査読、Lean 形式化、全運動空間の探索は行っていない。

ベースは main の 10c4e7ac86a561cc9d2b330f5eb8f54b86959979。独立ブランチ research/regular-polygon-dissection-breakthrough に本ファイルのみ追加。既存研究・形式化ブランチ・Context は変更しない。
