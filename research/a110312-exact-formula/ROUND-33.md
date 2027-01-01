# 第33報　W=8、外周近傍が連結なときの自由偏角と非記録辺

正八角形の辺を1、等面積正方形の辺を $L=\sqrt{2(1+\sqrt 2)}$ とする。各片任意鏡映可、一般の有限単純多角形で辺数上限なし。$k=4$、$W=8$、少なくとも一つの外周帰還が両親の間にある場合。外周近傍 $N$ は連結。正八角形は一辺が水平、正方形のフレームは一つの cross 帰還を恒等にするよう選ぶ。この規格化により両親辺の方向の偏角は $\pi\mathbb Q$。この座標で各ownerの線形写像を $z\mapsto v_i z$ または $v_i\bar z$ と書く。

独立監査役が全論証を確認済み。Lean未形式化。

**命題 L32.** 4つのtip成分は円板で、残る成分は環帯 $a$ 個・Möbius帯 $b$ 個、$1\le a+b\le2$。全 $v_i$ の偏角が $\mathbb R/(\pi\mathbb Q)$ に生成する自由階数 $r$ は
$$1\le r\le a+\lfloor b/2\rfloor.$$
特にただ一つのMöbius帯は排除。残りで $r=2$ となり得るのは、二環帯・全外周帰還が向き保存で実際の相対群には反転がある場合だけ。$r=1$ なら共通の無限位数の単位複素数 $u$ があり、全ownerの乗数は単位根×$u$の整数冪、かつ $L\in K_\infty(u)$、$u$ は代数的で $\sqrt2\mapsto-\sqrt2$ の全埋込みで $|\sigma(u)|\ne1$。ここで $K_\infty$ は複素全円分体。これは存在の肯定や全位相の排除でない。

## 1　補曲面と等方次元

[一般下界 B2 §9 OCTB](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-02.md)の $\sum\chi=4,\ \sum r_P=4$ とtip-free成分の非正Euler標数により、4つのtip円板 $r_P=1$ と0標数のtip-free成分に限る。各円板は奇数のflat、各tip-free成分は正の偶数のflatを持つので $a+b\le2$。全円板だけなら外周帰還の有限二面体群が全相対線形群を生成し、§2と同じ面積矛盾。

閉owner-cylinder曲面を $X$、ownerグラフを $\Gamma$ とし、$q_*:\pi_1X\twoheadrightarrow F=\pi_1\Gamma$ は全射。$\lambda(f)$ を $f$ の線形部の複素乗数偏角 mod $\pi\mathbb Q$ とする。偏角の符号は次の反転により変化するが、$\lambda(fg)=\lambda(f)+\det(f)\lambda(g)$。全 $\lambda(f)$ が張る加群 $\Lambda$ は有限生成ねじれなし可換群。crossを恒等化したので各owner乗数もこの基点ループ相対群に属する：cross経路を逆に付けてループにすれば線形部を変えない。従って $\operatorname{rank}\Lambda=r$。全外周帰還の乗数は有理角なので $\lambda$ は $N$ 上で0。$\Lambda/2\Lambda$ への射影は通常の**全射準同型**になる。双対を $F$ から $X$ に引き戻した像 $U\subset H^1(X;\mathbb F_2)$ は $r$ 次元等方空間：二つの引戻しのcupはグラフ $\Gamma$ の次数2で0、自己cupも同じ。

$N_0$ を $N$ に4tip円板を埋めた曲面とする。$U$ は $H^1(X)\to H^1(N_0)$ の核に入る。相対コホモロジーの完全列で $H^0(X)\to H^0(N_0)$ は同型。切除と各成分のPoincaré–Lefschetz双対により、この核は $a+b$ 個のcore曲線のPoincaré双対 $\mathrm{PD}(c_j)$ を基底に持つ：各寄与は $H^1(P,\partial P)\simeq H_1(P;\mathbb F_2)$。coreは互いに交わらず、環帯では両側、Möbius帯では片側なので自己交差は各々0,1。従って核の対積は $\operatorname{diag}(0^{a},1^{b})$。非退化な $b$ 次元部の等方次元は高々 $\lfloor b/2\rfloor$、よって $r\le a+\lfloor b/2\rfloor$。

## 2　平方辺の検出

全補成分のアフィン・ホロノミーは共通固定点を持つ。円板は自明、環帯の境界循環がcoreを生成し、実在の外周端点に戻る。Möbius帯のcoreは向き反転、二乗が境界の共役として固定点をもつ。反転の二乗は並進なので恒等、従ってglideではなく固定直線を持つ鏡映。[一般理論 R05 §§2.2–2.3](https://github.com/tara-sooo/math/blob/f38a5fa05cf49110997a1d8f084502750e80b929/research/regular-polygon-dissection-theory/ROUND-05.md)。

$K$ を全owner乗数と全単位根の生成体とする。複素共役で閉じる。両親の辺とその全記録の傾きが $K^+=K\cap\mathbb R$ にあり、直交行列実成分も $K^+$。従って[統合研究 R01 §3.1 ANCHOR-AREA](https://github.com/tara-sooo/math/blob/40b63e60e783561baaaf989e479ccf9580f3d761/research/regular-polygon-dissection-method-integration/ROUND-01.md)を適用できる。各実 $K^+$ 線形写像 $\phi:\mathbb R\to\mathbb R$、$\phi(1)=0$ に対し、記録辺は両端を成分ごと投影した行列式、非記録gapは共通固定点から輸送した錨を使う加法的評価。正八角形の投影面積0、正方形は辺方向が単位根なので投影面積 $\phi(L)^2$。従って全ての $\phi$ につき0、$L\in K^+$。

$r=0$ なら $K=K_\infty$、$L^2$ の負共役が円分体上の二乗ノルムであることに矛盾。一変数 $r=1$ なら $K=K_\infty(u)$（$\Lambda$ の生成元の単位複素数の代表を実際の乗数の積として選ぶ）。$u$ 超越なら $K_\infty$ はその純超越拡大において相対代数閉、$L$ が代数的で $L\notin K_\infty$ に矛盾。$\sqrt2\mapsto-\sqrt2$ の埋込み $\sigma$ で $|\sigma(u)|=1$ なら、単位根と $u$ の双方で $\sigma$ が複素共役と可換、ゆえに $\sigma(L)$ が実数になり負共役と矛盾。この議論は全gapが外周記録で被覆されることを仮定しない。

## 3　二環帯と非自明core

$a=2$ なら両環帯の各 $w=2$、よって各境界は孤立flat一個の回路。隣接する両区間をそのflatで端点逆順に返す実在ホロノミーは、端点中心の半回転。従って各環帯coreに非自明な位数2回転がある。[一般理論 R05 §2.2 GAP](https://github.com/tara-sooo/math/blob/f38a5fa05cf49110997a1d8f084502750e80b929/research/regular-polygon-dissection-theory/ROUND-05.md)：環帯の二つの境界語を共通の巡回既約語にそろえると、物理的な二つの開始点は同じ非自明回転の固定点であり一致する。従って実際の端点グラフ両境界のliftが一致し、mod2 gap鎖は0。円板も0。ゆえに**この二環帯型では、cross有無・反転有無によらず全境界が外周帰還の実在線分で完全被覆される**。単独環帯 $w=2$ や、単独 $w=4$ 環帯の境界線形部が非恒等の場合にも同じ。外周区間の一様な正の下限は別問題。

二環帯で全相対線形部が保存的なら $X$ は向き付きで $\Lambda$ への偏角は普通の全射準同型。$r=a=2$ と仮定する。$\mathbb Q$ 係数で同じ切除を行うと、上の引戻し $U_\mathbb Q$ は核全体で、各 $\mathrm{PD}(c_j)$ は $q^* H^1(\Gamma;\mathbb Q)$ に入る。グラフ由来のcupは全て0だから、各 $v\in H^1(\Gamma;\mathbb Q)$ に対し $v(q_*c_j)=0$。従って $q_*c_j$ は自由群の整数アーベル化でも零。全線形部が回転で可換なので、各coreの線形部は恒等となり半回転に反する。一般に、連結 $N_0$ と $a$ 本の環帯だけで構成され向き保存相対群の場合、非自明なcore線形部が一つでもあれば $r\le a-1$。この議論は[一般下界 B8 §7.3](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-08.md)の一環帯の場合の拡張。

二環帯で外周に反転が一つでもあれば、その係数は単位根。回転部分群を $C_t\times\mathbb Z^s$ とすれば、半回転があるので $t$ は偶数。全相対線形群はこの回転群と一反転による反転作用の半直積であり、mod2アーベル化は次元 $2+s$。$F$ は3生成元だから $s\le1$。外周に係数が単位根の反転が存在することで、全乗数の自由偏角 $r$ は $s$ に等しく、従って $r\le1$。残る二環帯、外周保存・全体反転の場合にはこの軸の既知性はなく、二変数の可能性を無条件には除去していない。
