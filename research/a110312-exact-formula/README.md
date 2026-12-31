# A110312 の厳密一般公式を目指す研究

2026年12月31日開始。専用ブランチ `research/a110312-exact-formula`。分岐元は [main の固定時点](https://github.com/tara-sooo/math/commit/1fff4c3f131b37638b8ab8e79d263e11f73c9175)。

## 最終目標

各整数 $n\ge3$ について、正 $n$ 角形と等面積の正方形の最小分割数 $a(n)$ を決める厳密な一般公式を与え、全域で最小性を証明する。ピースは非退化な単純閉多角形領域で、各ピースに独立の鏡映を許す。両配置とも厳密な閉被覆で、内部は対ごとに交わらない。切断線の折れ数には上限を設けない。

[OEIS A110312](https://oeis.org/A110312) の表には予想値が含まれる。各辺数での達成例とそれ未満の全候補の排除を区別する。一般の下界、漸近式、個別の最小値、手法を制限した最小値は途中の成果として扱う。

## 現在の到達点

[第1報　漸近上界 U1](ROUND-01.md) で、奇数辺・偶数辺を一緒に扱い、鏡映を使わずに $a_+(n)\le n/4+206\log_3 n+C$ となる紙上の構成を得た。既存の多角形下界と合わせると $a(n)/n$ と $a_+(n)/n$ の極限はともに $1/4$。論証は未査読・未形式化。加法定数への改善、個別の新しい厳密最小値と最終公式は未解決。

[第2報　下界の等号条件 L1](ROUND-02.md) で、$n=4j+2$ において $j+2$ 枚の分割が存在するなら、外周帰還の帯の補集合の総階数は必ず1となることを既存の紙上補題から導いた。正10角形を含め、二つの環帯が残る場合を排除した。階数1の全排除は未解決。

[第3報　外周間の帰還がない場合 L2](ROUND-03.md) では、この場合に両外周を結ぶ環帯に元の頂点が必ず入り、平点の総数 $W$ は高々4となることを示した。第2報の一回の移動から、分岐点に着く順序が違う二点を同時に追う議論へ進めた。

[第4報　平点6個の全排除 L3](ROUND-04.md) では外周間に帰還がある場合も含め、$n=4j+2,\ k=j+2$ の等号候補を、唯一の環帯と $1+W/2$ 個の円板、$W\in\{0,2,4\}$ まで絞った。

[第5報　全辺の帰還と向き反転 L4](ROUND-05.md) では同じ等号候補が **$W=0$** に限られ、両外周で向きを反転する帰還を必要とすることを示した。従って鏡映を用いない場合は $a_+(4j+2)\ge j+3$。鏡映を許す場合の最後の候補は、正方形の四隅と正多角形の半数の頂点が一環帯に入るもの。

[初期記録](https://github.com/tara-sooo/math/tree/1c389fa289538cc395b144fa61d05b50a4c035c5/research/a110312-exact-formula)の再現方法は [SEED.md](SEED.md) を参照。第1報では初期案の帯の作り方を変更した。

### 検証用コード

このディレクトリで `python3 verify_band.py` を実行する。Python 3.10 以上の標準ライブラリのみ。絶対座標を有理数で表せる一定角度の開いた辺列112通りについて、三分割、補助2長方形、積層後の帯、右端の二台形と素材の帯の有向境界・面積を厳密に照合した。回転は有理パラメータの試験用で、正多角形全周を閉じるとは仮定しない。第4.2節の平行四辺形を通る操作と第6節は紙上で証明する。計算だけで一般の上界を証明するものではない。

`python3 verify_square.py` で第2報の正方形上の対応候補35,280通りを検算できる。幾何学による最後の排除は第2報第4節を参照。

`python3 verify_annulus.py` で第3報の対応7通りと、外接半径に関する有理数の不等式を検算できる。

`python3 verify_six_flats.py` で第4報の半径の上限と、二交差の場合の正方形の検算を行える。

`python3 verify_circuits.py` で第5報の正方形の回路を検算できる。

## 出発点と研究順

1. [当初の構成案](SEED.md) を精査し、奇数辺を含む $a(n)=n/4+O(\log n)$ を証明する。
2. $a(n)-n/4$ が有界かを調べる。異なる大きさのピースを同じ切断線でまとめる構成と、余分なピースを強制する下界の両面を調べる。
3. $a(6),a(8),a(12)$ の各一枚差を詰める。特に $a(4j)=j+2$ の達成条件を無限族で検討する。
4. 最小値を左右する構造を特定し、厳密一般公式と一致する構成・下界を得る。

## 参照する既存研究

- [一般下界、Round 03 §7](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-03.md) — $4j$ 辺で $k=j+2$ のとき外周追加分点数 $W\le8$。
- [統合研究、Round 01](https://github.com/tara-sooo/math/blob/40b63e60e783561baaaf989e479ccf9580f3d761/research/regular-polygon-dissection-method-integration/ROUND-01.md) — Jordan 版の下界と等号条件。
- [CORE-J3 の Lean 検証記録](https://github.com/tara-sooo/math/blob/4f2a75a094827ea4fc7dca669f79f55d7a34d55f/research/regular-polygon-jordan-lean/README.md) — 異なる正多角形間の一様下界4。
- [構成研究、Round 01](https://github.com/tara-sooo/math/blob/2f7c7e546cf7ef506cc49b1693ab7b5e91772cb3/research/regular-polygon-dissection-constructions/ROUND-01.md) — (4,6), (4,8), (4,12) の既存上界と限定探索。
- [正30角形・正60角形の図と座標](https://github.com/tara-sooo/math/tree/f848f08c254da1c46e5df7cd4f109a59f1c1cb98/research/regular-polygon-record-hunt/candidate-30-60) — 外周のレンズと櫛状の切断の着想。57枚候補の合同性は本研究で仮定しない。
