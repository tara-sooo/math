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

## 6組・7組への条件付き帰着

[Lines.Compatible.six_or_seven](../CurvedDudeney/Direct/Reduction.lean) は、上記の直線モデルで `false` を三角形側とし、実際に作った区間の組数が6または7、切れ目が高々2個であることを示す。入力は [DiskCount.Profile](../CurvedDudeney/Direct/DiskCount.lean) と、各側の元の区間数、切れ目の集計の一致である。通過点の総数をあらかじめ2以下とする仮定はない。

実際の3ピース分割から以下の入力を作る作業が残っている。

1. [SkeletonCertificate](../CurvedDudeney/CoreCertificates.lean) の選択直線を所有者と点集合で重複なく取り、二配置での距離座標、外周の判定、`Physical.Incidence` を与える。座標の原点は両配置で同じ固有端点に取る。
2. 各補領域で追加した切れ目の終点が同じ領域にあり、一つの三重点に通過状態が高々一つであることを示す。[Matching.cuts_le_branches](../CurvedDudeney/Direct/LocalCuts.lean) が局所の不等式を与える。さらにオイラーの式と円板の角度合同式を導き、各領域の数を集計する。
3. [DiskCount.alternatives](../CurvedDudeney/Direct/DiskCount.lean) に残る6組の例外を法線交差で排除する。面積・運動群・整数性の議論から [SmallNorm](../CurvedDudeney/Direct/SmallNorm.lean) と [ShortEndpoint](../CurvedDudeney/Direct/ShortEndpoint.lean) の仮定を得る。

以上が必要なため、`Three → False` と最小4ピースの無条件証明はまだ完成していない。

## 検証

`research/dudeney-curved/formalization` で固定版の Lean と依存ライブラリを使う。

```sh
lake build +CurvedDudeney.Direct:olean
lake env lean -DwarningAsError=true DirectExamples.lean
lake env lean -DwarningAsError=true AuditDirect.lean
python3 scripts/check-policy.py
python3 scripts/check-v5-pins.py
python3 scripts/check-v6-role-snapshots.py
```

[DirectExamples](../DirectExamples.lean) では長さ2の区間が長さ1の二つの区間と部分的に重なる例を検査する。算術テストは6組、7組、6組の例外、局所上限が総数からは出ない例を含む。[AuditDirect](../AuditDirect.lean) は短縮経路の補助定理を含め、推移的な公理依存が `propext`、`Classical.choice`、`Quot.sound` の範囲に収まるかを検査する。
