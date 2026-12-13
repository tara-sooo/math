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

既存の [Beta.certifiedSkeleton](../CurvedDudeney/Beta/ActualResidual.lean) が `IncidenceGeometry` から選択区間とその証明を与える。短縮経路でもこの構成を使う。任意の3ピース分割から `IncidenceGeometry` を得る部分は残っている。

## 補領域を数える前に6組・7組に絞る

[Carrier.returns_of_incidence](../CurvedDudeney/Direct/ActualPolygons.lean) の明示的な入力は `J : IncidenceGeometry I` 一つである。選択区間を構成し、外周の個数条件 `PolygonCounts` を証明して [six_or_seven](../CurvedDudeney/Direct/ExteriorSize.lean) に渡す。補領域のオイラー標数や円板の角度合同式は使わない。三角形側と正方形側の外周接合点数を `jT, jS`、分割された正方形の頂点数を `σ` とすると、個数条件は次のようになる。

- `jT ≥ 3`、`jS ≥ 2`、`σ ≤ 2`。さらに `jS = 2` なら `σ = 0`。
- 元の外周区間数は三角形側が `3 + jT`、正方形側が `4 + jS − σ`。

**元の外周区間数 + 分割された頂点数 = 辺数 + 接合点数** の証明は三角形と正方形で共通にした。

1. [Sides.gaps](../CurvedDudeney/Direct/SideGaps.lean) では各辺の内部にある接合点を一つずつ取り除く。1点につき区間が一つ増える。頂点にある接合点はすでに端点なので数え直さない。
2. [Sides.realize](../CurvedDudeney/Direct/SideCarriers.lean) は各開区間が一つのピースに属することから、その閉包と選択区間の一致を導く。外周上で直線が通過する点ではそのピースが角度 π を使い切るので、頂点も接合点も通過できない。逆に選択区間の中点から元の区間を復元し、[Sides.original_count](../CurvedDudeney/Direct/SideCount.lean) で全単射を示す。
3. [両多角形の辺の座標](../CurvedDudeney/Direct/PolygonSides.lean) を使い、[initial_count](../CurvedDudeney/Direct/PolygonCount.lean) でこの式を戻りの計算に使う区間へ移す。正方形の対角の2頂点が両方とも分割されると、それぞれ3ピースのうち2ピース以上に属し、共通のピースが対角を含んでしまう。既存の `Eta.noOppositeSquareCorners` と [split_limit](../CurvedDudeney/Direct/TipBounds.lean) により、分割される頂点は対角線ごとに高々一つである。

[branch_budget](../CurvedDudeney/Direct/Branches.lean) は内部三重点と外周の二重接合点を合わせた分岐点数を `b` として、`jT + jS + b = 8` を示す。各接合点にまず1本を割り当てると、二重接合点でだけもう1本必要になる。切れ目は内部三重点に単射で対応するので `jT + jS + k ≤ 8` となる。

ここで `2m = 7 + jT + jS − σ + k`。右辺は11以上15以下の偶数なので **組数は6または7** である。`k = 3` なら `jT = 3, jS = 2, σ = 0` となり、右辺が15で矛盾する。[size_bounds](../CurvedDudeney/Direct/Size.lean) は **切れ目が高々2個**、細分後の三角形側が6〜8区間、正方形側が5区間以上であることも示す。

ここでは `jS = 2 → σ = 0` が効いている。この条件を外すと、`jT = 3, jS = 2, σ = 1, k = 3` で細分後が6区間と8区間、合計7組という数値例が残る。これは算術上の例であり、実際の分割を与えるものではない。

## 帯を除いた後の連結成分を構成する

ここでは `J : IncidenceGeometry I`、`S : SkeletonCertificate F` と、戻り区間の被覆・対応を使う。セル数の式や円板の角度条件を使う前に、残った筒をつないだ空間と、その連結成分を作れる。

1. [Pairing.visit_unique](../CurvedDudeney/Direct/StripVisits.lean) は一組から片方向だけを選び、出発から戻りの直前までの各歩を調べる。同じ向きで同じ点を通れば、短い方の経路を逆にたどって、歩数と出発点が一致する。向きが逆なら片方はもう片方の逆経路で、代表の選び方に反する。
2. [base_eq と return_unmarked](../CurvedDudeney/Direct/CylinderPoints.lean) はこの判定をピース番号と移動前の点に移す。通常の戻りに使う点はどちらの配置でも元の印を避ける。さらに [closed_unique](../CurvedDudeney/Direct/Skeleton.lean) により、同じピースの別の区間の端点が、使っている区間の内点に重なる可能性も除ける。
3. [StripFamily](../CurvedDudeney/Direct/StripFamily.lean) は各組の代表から中央半分を閉区間として取り、その像を各歩で記録する。`strips_disjoint` と `strip_segment` により、各像はピース境界上の正の長さの線分で、同じピースの中では互いに交わらない。`removed` はピース番号付きの閉線分の和集合である。保存すべき点はこの閉集合も避ける。
4. [StripArcs.remainder と residual_pieces](../CurvedDudeney/Direct/ResidualSites.lean) は、各ピースの境界から線分の相対内部だけを除き、両端を残す。[Delta.finite_jordan_partition](../CurvedDudeney/Delta/RoundTwoBoundary.lean) で有限個の端点に沿って分け、[Beta の弧の包含補題](../CurvedDudeney/Beta/ResidualPartition.lean) で各小弧の内部が残るかを判定する。これでコンパクトな連結集合による有限被覆が得られる。
5. [StripArcs.assignment](../CurvedDudeney/Direct/ComponentsOfStrips.lean) は、各被覆要素を高さ方向に延ばした部分を頂点とし、どちらかの配置で同じ点を共有する頂点をつなぐ。連結成分を所属先とすると、ランクの値によらず `retained` と `keeps_ends` が成り立つ。被覆の外の点に使う既定値は、印や保存すべき点の所属には影響しない。

[CylinderSpace](../CurvedDudeney/Direct/CylinderSpace.lean) はこのグラフと、残った筒を実際の位置で貼り合わせた空間を対応させる。高さ `t` が0と1のときには、それぞれ三角形側と正方形側の位置だけで点を同一視する。中間の高さでは、ピース番号と移動前の点に `t(1−t)` を掛けた座標を加え、別の筒が途中で交わるのを防ぐ。`component_iff` は、この空間の連結成分が有限グラフの分類と一致することを示す。

## 補領域別の分類

6組の場合の例外などを詳しく調べるには、[DiskCount.alternatives](../CurvedDudeney/Direct/DiskCount.lean) の入力が必要になる。[Components.counts](../CurvedDudeney/Direct/Components.lean) は有限個の補領域のデータからこの入力を作る。

- [Matching.retained](../CurvedDudeney/Direct/Retained.lean) により、内部の停止点に至る経路は外周同士を結ぶ戻り経路と順方向にも逆方向にも重ならない。通常の戻りに使われない点を両配置間で移すときに所属が保たれる領域では、[hit_in_region と region_bound](../CurvedDudeney/Direct/Regions.lean) により最初の停止点も同じ領域にあり、領域内で `k ≤ b` となる。
- [Cells.euler](../CurvedDudeney/Direct/Cells.lean) は両配置の残ったグラフの各頂点で、辺の端、長方形の端、外周の隙間の端を数える。長方形を貼るたびにオイラー標数が1減るというセル数の式から、各領域について `t + s − σ = 2χ + b − k` を導く。`t, s` はその領域の各多角形の頂点数である。
- [Components.profile](../CurvedDudeney/Direct/Components.lean) は領域ごとの上限とオイラーの式を使い、切れ目と分岐点の総数を所属先ごとに集計する。数値が同じ領域も別々に数える。
- [Assignment.row と components](../CurvedDudeney/Direct/PhysicalRows.lean) は、配置と位置から所属領域を指定すると、各領域の頂点、分割された頂点、辺の内部の接合点、分岐点、切れ目を集計する。[Assignment.counts](../CurvedDudeney/Direct/ActualPolygons.lean) まで進めるには、各領域のランク、残る経路の所属保存、セルの接続と計数、円板の角度合同式が要る。

## 6組の例外を排除する

[Assignment.classification](../CurvedDudeney/Direct/DiskClassification.lean) は `Assignment.Geometry` と [KeepsEnds](../CurvedDudeney/Direct/FlagTransport.lean) を仮定し、実際の戻り対応について以下の分類を与える。円板の個数はランク0の成分数として数える。

| 戻りの組数 | 円板の個数 | 三角形の頂点の所属 |
|---|---|---|
| 6 | 2 | 3頂点とも同じ円板 |
| 7 | 3 | 3頂点とも同じ円板 |

全成分のランクは高々1である。7組では正方形の頂点に分割はない。[StripArcs.classification](../CurvedDudeney/Direct/ComponentsOfStrips.lean) は上で構成した所属を使い、同じ戻り対応について、ランク・セルデータと円板の角度合同式からこの結論を得る。以下では、数え上げだけでは残る「6組で三角形の頂点を含まない円板が2個」の場合を排除する。

### 正方形の対辺を特定する

三角形の頂点を含まない円板が2個なら、[Assignment.square_disk](../CurvedDudeney/Direct/PhysicalRows.lean) により、正方形の各頂点はそのどちらかに属し、同じ円板には正方形の頂点がちょうど2個ある。

さらに戻りが6組なら、[exceptional_geometry](../CurvedDudeney/Direct/Exceptional.lean) は同じ戻り区間の集合について次の二つを示す。

- 切れ目はなく、正方形の接合点2個は向かい合う辺の内部にある。[opposite_bands と WholeSide.length](../CurvedDudeney/Direct/WholeSides.lean) により、残る向かい合う2辺はそれぞれ全長が一つの戻り区間になる。
- 三角形の接合点は3個で各辺に一つずつある。異なる2点から内向きに引いた正方形の一辺と同じ長さの法線が、どちらも全長にわたってピース境界に載ると、既存の [actual_equal_normals_boundary_impossible](../CurvedDudeney/Eta/EnumerationFree/Terminal.lean) と矛盾する。

### 端点を運んで対辺の対応を決める

ここからは `Assignment.Geometry` に加えて [KeepsEnds](../CurvedDudeney/Direct/FlagTransport.lean) を使う。これは、各選択線分の固有端点を同じピースのもう一方の配置へ移すとき、移す前後の点が同じ補領域に属するという条件である。区間の内部と違い、固有端点には開区間上の状態がないため、この条件を別に置いた。

1. [kept_switch](../CurvedDudeney/Direct/ClosedReturns.lean) は、区間内部での接触を端点まで連続に延ばす。延長先が別の通常の戻り経路の内部なら、逆向きの接触相手は近くで一定なので延長前も通常の経路に入る。この対偶を使うと、経路が端点で定義できなくても、端点は各移動で取り除いた帯の内部を避ける。
2. [leg_limit と leg_end](../CurvedDudeney/Direct/FlagTransport.lean) は、始点の所属を途中の各段階と終点まで運ぶ。向きを反転する戻りにも適用できる。
3. [triangle_tip と square_full](../CurvedDudeney/Direct/CornerBands.lean) により、三角形の区間には必ず三角形の頂点があり、正方形で一辺分の長さを持つ区間は辺全体である。三角形の頂点は正方形の頂点を含む円板にはないので、[戻り先は正方形に限られる](../CurvedDudeney/Direct/SquarePair.lean)。接合点を内部に持つ2辺と自分自身を除くと、反対側の1辺が残る。
4. [paired_sides](../CurvedDudeney/Direct/PairedSides.lean) と [exceptional_pair](../CurvedDudeney/Direct/ExceptionalPair.lean) は、実際の戻り対応で対辺同士が組になり、出発辺の両端が別々の円板に属することを示す。両端が同じ円板なら、到着辺の頂点もそこに入り、2個という上限を超える。

### 法線の全長を局所的な判定に帰着する

2個の円板にはいずれも分岐点がない。両方に長さ `a = equalAreaSide` の法線があれば、所属の違いから根元の接合点も異なり、上の交差定理と矛盾する。そこで [exceptional_endpoint](../CurvedDudeney/Direct/ExceptionalPair.lean) は、そのような法線のない円板に属する端点を一つ取り出す。

[leg_trace](../CurvedDudeney/Direct/ReturnTrace.lean) は、選んだ端からの距離をパラメータとして区間全体を運ぶ。各段階で像は距離を保ち、閉区間 `[0, a]` が一つのピースの境界に載る。[Trace.full_normal](../CurvedDudeney/Direct/NormalTrace.lean) は Mathlib の `Isometry.affineIsometryOfStrictConvexSpace` を使う。距離を保つ直線の写像はアフィンなので、根元と正の距離にあるもう1点で内向き法線と一致すれば、全長で一致する。したがって `exceptional_trace` が選ぶ端点には、どの段階でもそのような三角形の接合点と法線上の1点が同時には現れない。

### 直角を運び、三角形の辺に達する

[CornerSample](../CurvedDudeney/Direct/CornerSample.lean) では、運んでいる直線を `f` とし、正の十分小さな距離 `r` ごとに二つの情報を記録する。

- 同じピースの境界に点 `q` があり、`f 0` からの距離が `r`、`f r` からの距離の二乗が `2r²` となる。したがって2本の腕は直角をなす。
- 直線を逆向きに延長した点 `f (-r)` は、正方形側でピースの外、三角形側でピースの内部にある。ここでは各段階で隣のピースへ移った直後の状態を記録する。

[Trace.start_corner](../CurvedDudeney/Direct/SquareCorner.lean) は正方形の隣辺から `q` を取る。[Trace.advance](../CurvedDudeney/Direct/TraceStep.lean) により、次の配置へは同じピースの剛体移動で直線全体を運べる。分岐のない内部の接触では、近くにあるのは2ピースだけで境界が一致する。隣のピースへ移ると内外の判定は反転する。

[corner_arrival](../CurvedDudeney/Direct/CornerArrival.lean) は、この端点が正方形へ戻る前に三角形の外周の接合点に達することを示す。正方形に到着した時点で、ピースを移る前の `f (-r)` は内部にある。凸性により `f (-r)` と `f r` の中点も正方形の内部になるので、最初の外周到達が正方形だと矛盾する。

[Trace.exterior_arm](../CurvedDudeney/Direct/ExteriorArm.lean) では、三角形の接合点で共有される直線が、その近くで2ピースの共通の切断弧を覆うことを使う。`q` まで三角形の内部にあれば同じ弧に載り、直角の条件と矛盾する。そこで接合点と同じ辺上に `q` を取り、[inward_normal](../CurvedDudeney/Direct/InwardNormal.lean) で三平方の定理から `f r` が内向き法線上にあることを示す。これで [Assignment.no_exception](../CurvedDudeney/Direct/DiskClassification.lean) が `exceptional_trace` との矛盾を得る。

## 残っていること

実際の3ピース分割から以下の入力を作る作業が残っている。

1. [LocalSectorConstruction](../CurvedDudeney/StraightClosure.lean) で要求される、局所的な扇形の向きと巡回順まで整合した構成を与える。[Alpha.certifiedCutExtraction_of_sectors](../CurvedDudeney/Alpha/Incidence.lean) で `IncidenceGeometry` が得られる。
2. 残った筒に外周のふたの隙間を貼って補曲面を作り、連結成分が変わらないことを示す。長方形と両配置のグラフの接続、頂点の局所次数、セル数とランクの関係から `Cells` を構成し、ランク0の成分で角度合同式を証明する。
3. 面積・運動群・整数性の議論から [SmallNorm](../CurvedDudeney/Direct/SmallNorm.lean) と [ShortEndpoint](../CurvedDudeney/Direct/ShortEndpoint.lean) の仮定を得る。

以上が必要なため、`Three → False` と最小4ピースの無条件証明はまだ完成していない。

## 検証

`research/dudeney-curved/formalization` で固定版の Lean と依存ライブラリを使う。

```sh
lake build +CurvedDudeney.Direct:olean
lake env lean -DwarningAsError=true DirectExamples.lean
lake env lean -DwarningAsError=true AuditDirect.lean
lake build +CurvedDudeney.Direct.DiskClassification:olean +CurvedDudeney.Direct.CylinderSpace:olean
lake env lean -DwarningAsError=true AuditDirectSkeleton.lean
lake env lean -DwarningAsError=true AuditDirectPolygons.lean
lake env lean -DwarningAsError=true AuditDirectTransport.lean
python3 scripts/check-policy.py
python3 scripts/check-v5-pins.py
python3 scripts/check-v6-role-snapshots.py
```

[DirectExamples](../DirectExamples.lean) では長さ2の区間が長さ1の二つの区間と部分的に重なる例を検査する。算術テストは6組、7組、6組の例外、局所上限が総数からは出ない例を含む。[AuditDirect](../AuditDirect.lean) は短縮経路の補助定理を含め、推移的な公理依存が `propext`、`Classical.choice`、`Quot.sound` の範囲に収まるかを検査する。

幾何との接続は [AuditDirectSkeleton](../AuditDirectSkeleton.lean) の18定理、[AuditDirectPolygons](../AuditDirectPolygons.lean) の45定理、[AuditDirectTransport](../AuditDirectTransport.lean) の49定理から推移的に検査する。`AuditDirectPolygons` には `J` から選択区間と切れ目の上限を取り出す例と、補領域の仮定から円板数と三角形の頂点の所属を取り出す例がある。

[`research/dudeney-curved-direct-lean` の検証](../../../../.github/workflows/dudeney-fast-ci.yml) では、対象の Lean ファイルなどをプッシュすると GitHub Actions が [短縮経路の三つの入口](../fast-ci-request.json) と依存先を Lake でビルドし、使用例と公理依存を検査する。既存の Alpha・Beta・Eta も通常のモジュールとして読み込む。上記の Python スクリプトは固定入力や既存仕様を別途確認するために使える。
