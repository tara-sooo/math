# 曲線切断版 Dudeney の短縮経路

[第1稿の第2節](https://github.com/tara-sooo/math/blob/9b6065aff58854e13cf928b84afca556cf1d1ceb/research/dudeney-curved/direct-shortening/ROUND-01.md#L19-L38) の外周への戻りを [CurvedDudeney.Direct](../CurvedDudeney/Direct.lean) で形式化した。既存の `RoundFive` と `Statement` は変更していない。以下の定理は `CurvedDudeney.Direct` 名前空間にある。

## 証明したこと

[Physical.exterior_returns](../CurvedDudeney/Direct/Physical.lean) の入力は、有限個の直線区間の二つの配置、各支持直線の距離座標、外周区間の指定と次の接触条件である。接触とは、同じ配置の別の区間で、同じ支持直線上の同じ内点を共有することをいう。

- 各点で接触相手は高々一つで、外周区間の内点には相手がいない。
- 外周以外の内点には、有限集合の印の上を除いて接触相手がいる。印は配置と位置の組で区別する。

外周以外で相手がいない点の数を `f`、元の外周区間数を `L` とする。外周から出て最初にそのような点に着く出発点を切れ目にすると、切れ目の数 `k` と戻り区間の組数 `m` は **`k ≤ f`、`2m = L + k`** を満たす。切れ目を除いた外周を有限個の開区間が覆い、各区間では戻るまでの歩数が一定である。逆経路は同じ長さの相手区間を与える。対応は両端まで連続に延びる。端点自体で経路が定義できるという主張は含まない。

| Lean の入口 | 証明の要点 |
|---|---|
| [same_line と Physical.overlap_iff](../CurvedDudeney/Direct/Physical.lean) | 2点からの距離で座標変換を決定し、物理的な接触を座標の対応に移す。 |
| [Lines.Compatible.nearby](../CurvedDudeney/Direct/Lines.lean) | 相手の座標が開区間にあるため、その近傍で接触相手が変わらない。 |
| [Straight.uniform](../CurvedDudeney/Direct/Straight.lean) | 連結性から区間全体の移動をそろえる。戻らないと仮定すると、コンパクト性と鳩の巣原理から同じ幅の二つの像が重なる。単射性で共通の歩数を戻すと、外周への帰還が得られる。 |
| [Matching.reverseFirst と noLoop](../CurvedDudeney/Direct/Reversal.lean) | 偶数歩で自分に戻れば途中で停止し、奇数歩なら配置の交換に固定点が生じる。 |
| [Straight.subdivide](../CurvedDudeney/Direct/Subdivision.lean) と [Straight.pairing](../CurvedDudeney/Direct/Pairing.lean) | 切れ目を一つずつ追加する。往復で区間の幅を比較し、相手区間全体への対応を示す。 |

ここでは全弧分割 `WholeArcPartition`、残余集合の有限性、内部の通過点から出る全経路の有限性を使わない。

## 選択された直線への適用

[Direct.Skeleton](../CurvedDudeney/Direct/Skeleton.lean) を読み込むと、[IncidenceGeometry](../CurvedDudeney/IncidenceGeometry.lean) と [SkeletonCertificate](../CurvedDudeney/CoreCertificates.lean) から上の接触条件が得られる。以降の定理は `CurvedDudeney.Direct.Carrier` にある。

1. [layout](../CurvedDudeney/Direct/Carrier.lean) は所有者と点集合が同じ直線区間を一つにまとめる。両配置で同じ固有端点を原点に取り、距離を座標にする。
2. [unique_contact と exterior_free](../CurvedDudeney/Direct/CarrierContact.lean) は、接触が開区間で続くことを利用し、例外点を避けて所有者を比較する。[ordinary_contact](../CurvedDudeney/Direct/CarrierReturns.lean) は内部三重点以外で、別のピースが同じ区間に沿うことを使う。有限個の選択区間の一つが相異なる2点を含むので、[極大性](../CurvedDudeney/Direct/CarrierMaximal.lean) から区間全体を含む。これで `incidence` と `exterior_returns` が従う。
3. [straight_boundary](../CurvedDudeney/Direct/CarrierGerms.lean) は直線区間の内点を挟む両側が境界の二つの弧を局所的に覆うことを示す。[straight_angle](../CurvedDudeney/Direct/CarrierAngles.lean) では十分小さい同じ半径で測ると、通過するピースの角度が π になる。三重点の角度の和は 2π で、三つとも正なので、通過するピースは高々一つである。
4. [stop_injective と cuts_le_triples](../CurvedDudeney/Direct/Skeleton.lean) により、異なる切れ目は異なる内部三重点を使う。配置を区別して三角形側は高々1個、正方形側は高々2個なので、**切れ目は合計で高々3個**となる。`local_cuts` は終点が指定した集合に属する場合の局所版である。

既存の [Beta.certifiedSkeleton](../CurvedDudeney/Beta/ActualResidual.lean) が `IncidenceGeometry` から選択区間とその証明を与える。短縮経路ではこの構成を独立に再検証していない。任意の3ピース分割から `IncidenceGeometry` を得る部分も、この節の仮定に含まれる。

## 補領域を数える前に6組・7組に絞る

[Carrier.six_or_seven](../CurvedDudeney/Direct/ExteriorSize.lean) は、上の二つの証明に加えて `PolygonCounts` だけを使う。補領域のオイラー標数や円板の角度合同式は使わない。三角形側と正方形側の外周接合点数を `jT, jS`、分割された正方形の頂点数を `σ` とする。`PolygonCounts` の条件は次のとおり。

- `jT ≥ 3`、`jS ≥ 2`、`σ ≤ 2`。さらに `jS = 2` なら `σ = 0`。
- 元の外周区間数は三角形側が `3 + jT`、正方形側が `4 + jS − σ`。

[branch_budget](../CurvedDudeney/Direct/Branches.lean) は内部三重点と外周の二重接合点を合わせた分岐点数を `b` として、`jT + jS + b = 8` を示す。各接合点にまず1本を割り当てると、二重接合点でだけもう1本必要になる。切れ目は内部三重点に単射で対応するので `jT + jS + k ≤ 8` となる。

ここで `2m = 7 + jT + jS − σ + k`。右辺は11以上15以下の偶数なので **組数は6または7** である。`k = 3` なら `jT = 3, jS = 2, σ = 0` となり、右辺が15で矛盾する。[size_bounds](../CurvedDudeney/Direct/Size.lean) は **切れ目が高々2個**、細分後の三角形側が6〜8区間、正方形側が5区間以上であることも示す。

ここでは `jS = 2 → σ = 0` が効いている。この条件を外すと、`jT = 3, jS = 2, σ = 1, k = 3` で細分後が6区間と8区間、合計7組という数値例が残る。これは算術上の例であり、実際の分割を与えるものではない。

## 補領域別の分類

6組の場合の例外などを詳しく調べるには、[DiskCount.alternatives](../CurvedDudeney/Direct/DiskCount.lean) の入力が必要になる。[Components.counts](../CurvedDudeney/Direct/Components.lean) は有限個の補領域のデータからこの入力を作る。

- [Matching.retained](../CurvedDudeney/Direct/Retained.lean) により、内部の停止点に至る経路は外周同士を結ぶ戻り経路と順方向にも逆方向にも重ならない。通常の戻りに使われない点を両配置間で移すときに所属が保たれる領域では、[hit_in_region と region_bound](../CurvedDudeney/Direct/Regions.lean) により最初の停止点も同じ領域にあり、領域内で `k ≤ b` となる。
- [Cells.euler](../CurvedDudeney/Direct/Cells.lean) は両配置の残ったグラフの各頂点で、辺の端、長方形の端、外周の隙間の端を数える。長方形を貼るたびにオイラー標数が1減るというセル数の式から、各領域について `t + s − σ = 2χ + b − k` を導く。`t, s` はその領域の各多角形の頂点数である。
- [Components.profile](../CurvedDudeney/Direct/Components.lean) は領域ごとの上限とオイラーの式を使い、切れ目と分岐点の総数を所属先ごとに集計する。数値が同じ領域も別々に数える。

## 残っていること

実際の3ピース分割から以下の入力を作る作業が残っている。

1. 実配置から `PolygonCounts` の接合点と頂点分割の条件、元の外周区間数の式を導く。
2. 実際に帯を除いて補領域を作る。各点の所属、残る長方形とグラフの接続、頂点の局所次数、セル数からのオイラー標数、各頂点の集計、円板の角度合同式を証明して `Components` を構成する。
3. [DiskCount.alternatives](../CurvedDudeney/Direct/DiskCount.lean) に残る6組の例外を法線交差で排除する。面積・運動群・整数性の議論から [SmallNorm](../CurvedDudeney/Direct/SmallNorm.lean) と [ShortEndpoint](../CurvedDudeney/Direct/ShortEndpoint.lean) の仮定を得る。

以上が必要なため、`Three → False` と最小4ピースの無条件証明はまだ完成していない。

## 検証

`research/dudeney-curved/formalization` で固定版の Lean と依存ライブラリを使う。

```sh
lake build +CurvedDudeney.Direct:olean
lake env lean -DwarningAsError=true DirectExamples.lean
lake env lean -DwarningAsError=true AuditDirect.lean
lake build +CurvedDudeney.Direct.Components:olean
lake env lean -DwarningAsError=true AuditDirectSkeleton.lean
python3 scripts/check-policy.py
python3 scripts/check-v5-pins.py
python3 scripts/check-v6-role-snapshots.py
```

[DirectExamples](../DirectExamples.lean) では長さ2の区間が長さ1の二つの区間と部分的に重なる例を検査する。算術テストは6組、7組、6組の例外、局所上限が総数からは出ない例を含む。[AuditDirect](../AuditDirect.lean) は短縮経路の補助定理を含め、推移的な公理依存が `propext`、`Classical.choice`、`Quot.sound` の範囲に収まるかを検査する。

幾何との接続は [AuditDirectSkeleton](../AuditDirectSkeleton.lean) で主要18定理から推移的に検査する。`Statement` 経由で Mathlib 全体が読み込まれるため、この検査は抽象部分と分けている。上記は通常環境用の手順である。端末での今回の検査では Mathlib の読み込み範囲を絞り、依存順に同一の Lean 環境で検査した。通常の Lake によるモジュール単位の検証は残っている。
