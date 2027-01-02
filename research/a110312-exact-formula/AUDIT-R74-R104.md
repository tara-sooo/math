# 第74–104報の独立監査記録

2027年1月2日、研究再開後に独立監査役が固定SHA `3763c3bc67f82612e9a1af0c7bd0d88161d1dc3b` の論証・原検算を確認。未変更の固定ソースを読戻し、共有Dot cloudのPython3で標準入力から実行した（最適化せずassert有効）。依存モジュールは固定版の原ソースをロード。以下は独立した紙上の査読・計算再生であり、外部査読やLean形式証明ではない。

|範囲|監査内容・原検算の確認|
|--|--|
|R74–77|n≡3基準のW3唯一型、W5/7全排除、W1/3、乗数/共役体、h条件。verify_odd_w3 336→同型2、verify_odd_phase 277、verify_odd_high_flats 15行、verify_odd_four_segments 4096不可。|
|R78–83|芯高さ/星形rankと次数bound、W3幅、W1 κ≥32・I≥6、隣辺M16四片各4。verify_odd_core_bounds 377(n,h)/2925指数/101帰還/1132内訳/16方向。κ全域の排除ではない。|
|R84–88|R36既存分割細分のt0−2a資源障害、R85完成43補材、R86全n 172loglog、R87 18/72loglog、R88固定X標準組数の無限族で厳密。verify_lens_stack（m=1..10000、28厳密tilings、414 schedules、10444 heavy paths）。組数≠総枚数。|
|R89–91|傾斜符号制御・8補材、R90全n係数8、R91無限族の組数最小・log₃log₂上界。verify_tilted_stack（20 folds/90 tilings/680 schedules/212 exponents/common26/10444 paths）。|
|R92–93|両弓形保持レンズ族の2残片不可能、奇n少なくとも3片にπ/n外角。verify_lens_corner m=1..10000、verify_corner_orbits 31回転/8軸/15000 lifts。|
|R94–95|主片消去・残4片相対群（全片群と別）、方向軌道、V二次拡大/自由度≤5。verify_residual_group.py 1365符号面積、12800方向群。|
|R96–99|有理角対称積D、3無理角片/6角の厳密同時最小、三点対応・三残片運動の限定。verify_irrational_pieces 9996指数/8平均例/100 triangle pairs。R97–98は有理角補材多数可、総枚数最小と別。|
|R100–104|6角且つ固定2lens/1cap保持の体条件・t倍数、角数自由の指定混在有限tにおけるΛ符号制約、R104方向変更枚数は追加枚数でない。verify_six_angles 16 patterns/311150 shifts、verify_square_transports 6050/22107/19934 lift、verify_partial_areas 22107組と18,1170,72558の表一致。|

計14本の固定原コードがexit0。各有限検算は本文の一般証明と組み合わせて評価し、無制限片数・辺数の全探索とは同一視しない。R104時点の全n上界係数8は独立承認され、第105報で係数7へ更新した。全nでの最小値一般式およびa(8)は未確定。最新の研究は一般の数値窓を閉じる四班配分に従い、限定族の探索だけに偏らない。
