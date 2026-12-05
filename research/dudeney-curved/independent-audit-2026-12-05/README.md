# 曲線切断版 Dudeney — 独立監査 (2026-12-05)

対象:
- 紙上証明圧縮第1–5巡: https://github.com/tara-sooo/math/tree/7c6333b9a859903d23d6d8aa7310a9a4ff391139/research/dudeney-curved/proof-compression
- Lean共通基盤第4版: https://github.com/tara-sooo/math/tree/8509c389cb7720d36a5f81702d9fdb00ebf4b394/research/dudeney-curved/formalization

このブランチは圧縮側固定SHAを親とし、形式化側は固定SHAへの参照で監査する。元の両ブランチは更新しない。

## 1. 結論と範囲

現行経路 R2（抽出・面積・直線骨格）→ R4（無限残余排除）→ R5（実弧と端点弦の有限図式・射影）＋ R3（有限検査）をソースから追跡した。読んだ主経路に具体的な反例や致命的な論理矛盾は発見していない。有限検査の原版を固定SHAの入力バイト列と照合して再実行し、別の必要十分なフロー判定でも全候補排除を確認した。ただしこれは全補題を独立再形式化した最終証明監査ではない。旧R1–2の置換済み部分、外部トポロジー定理の依存全体、100以上のLeanファイルの全宣言の再監査・ローカル再ビルドは未完了。全定理の列挙なし証明も未成立。以下は実施した監査の範囲である。

## 2. 幾何・位相の接続

- R1の有限Jordan境界グラフに依存する経路はR2の二切断抽出に置き換わる。有限個の正則閉Jordan領域の互いに素な内部から、内部と他領域の閉集合が交わらないことを得る。外周上に区間を持つ異なる所有者を二人選び、各境界の未挿入部分を任意Jordan横断弧として挿入する。有限部分集合だけでも一回につき補領域が一つ増え、元のピース内部の連結性・境界の空内部性から個数は3以下。よって挿入はちょうど2本。端点共有・第一切断上の二端点も扱われる。ここでは一般Schoenfliesと横断弧定理が実質的前提であり、単なる曲線近似ではない。
- 二切断の局所リンクから b+2u+t=4。面積は各所有者の内部指示関数＋境界指示関数の半分で数える。外周は零測度、三重点は有限なので任意の正測度Jordan境界も許される。直径比較によりTの三頂点は別所有者で各頂点は単独所有。Sの対頂点同時所有は、T頂点を基点とする60度錐の距離不等式、基点が対頂点自身の場合の対角方向の最大距離 h/cos(15°) により排除される。ここからTの各開辺に外周接合があり、Tの三重点は高々1、Sは高々2。
- R2の選択最大直線区間の有限性は長さの有限個の候補とコンパクトなJordanパラメータ区間の直径パッキングから従う。全ての最大直線区間が有限だと仮定してはならない。印は両配置から取るが、通常の局所共有は使用中の配置色だけで判定される。R5の有限分割には残余飽和の有限性が必要で、これをR4が供給する。
- R4の主要短縮は、個々の軌道でなく飽和全体の閉包を取り、非例外ギャップの等直径遷移を使う点。繰返しギャップのコンパクト弧を保つ等長変換の4乗は恒等。マークを避けた近傍で同じ有限語が成立するため、種に到達可能な点の周期閉成と矛盾する。有限ギャップから支持弧を取り、各色で独立な分割を作り、内部切断数 I>0 が偶数、2|U|=n+2N+I から活性三重点数は正の偶数。上限3ゆえ2個の bad triple（すべての所有者が非直線芽を持つ）。曲線の微分・弧長・円弧性は不要。
- R4の直線角グラフは bad triple を除くと不均衡頂点が高々一つで次数1。成分の角和合同式からT三頂点を同一成分に置き、葉数 l=2-2β+d3 により第三三重点が一意の次数3頂点となり、T成分は3葉の木。Sの二外周接合は対向開辺にあり、全長 a の二辺の端点トレースは別々のS角パス成分を通る。最初の非通常到着点は異なるT辺の直角内向き切断。L=M=a, h=√3 に対し 3a>2h なので両内向き線分は内部で厳密に交差し、局所リンクの高々3芽に反する。ここでは真の直線芽を用い、曲線の接線や形式的弦を直線切断に代用しない。
- R5はWを実弧のまま1 IDにする。端点が等しい別弧を同一視してはならない。端点スロットの実共有対合と合同対合を区別する。共通半径での first exit は単調な曲線の円周交差や接線を仮定せず、局所横断弧と側のラベルで角和を与える。保持されたπ角と省略された直線通過を区別する。角スコア χ と平坦角部分グラフの交互符号から通過数高々2及び正通過プロファイルを導く。真の通過に限り直線ランの両岸分割を使う。
- R5のトレース上界は、固定スロット同値類のビット割当から多重グラフの偶次数部分集合への写像を作り、一類を固定すれば単射となる（double contactで異なるビットの共存を排除）。従って c≤β+1。正ランクの可視性は全葉が木にあれば全実弧の両スロットが木か非木か一致し、各所有者の一つの境界周回を介し全角が木に入ることから得る。葉なしWは閉スロット軌道となり木に入れないためWは空。その後に限って実直線方向の角格子と射影矛盾を使う。弦方向をfirst exit方向と等しいとする循環推論はない。
- R3のHalf/Anchor/Connectedから混合鏡映チャートを通じて角度パラメータを有理化する。Halfは同一T辺の逆向きスロット対応により nδ=1 mod 2、Anchorは位相を2倍して拘束、Connectedは全外周・通過群へ伝播。Kを実円分体の合併とすると B=2/3^(1/4) はKに入らない（X^4-3のEisensteinと非実共役）。K線形射影 ell(1)=0, ell(B)=1 を端点に適用。R5の実raw atomの逆向きペアが相殺し、外周と真の直線通過の再結合だけにK方向が必要。平行移動項は周回で消え、鏡映の行列式と正向き周回反転も相殺する。Sの射影面積0、Tは√3で矛盾する。射影はEventsそのものではなく方向条件から成立するので前記可視性証明から利用しても循環しない。

旧R1の外部多角形定理依存、R2の旧rank-two円弧性経路は現行経路に必須ではない。旧経路全体の独立再証明をここで完了したとは扱わない。四片上界の独立幾何再計算は未実施（下記の専用Lean CIによるEta.upperの確認とは区別）。

## 3. 有限検査の網羅性と再実行

R3 gen.py: T/S外周の有界語（T各辺に開辺ポート）、所有者割当、三重点予算、0–2通過、別ラン／結合ランと両停止岸、既存端点の再利用と新端点、葉端点対の重複排除・偶数容量を追跡。端点の順序付けによるランの符号反転は行全体の零需要を変えず、Half/Anchorは外周のみ、Connectedは端点ビットに依存しない。葉の直線長は正、Wの弦長が真の直線方向である必要はない。R3 check.cpp: 最小未被覆点を含むブロック候補を全て試し、電荷・次数超過・葉跨ぎパリティで枝刈り。ペアリングではピボットの全許容相手と両ビットを試す。途中のpalette枝刈りは残りの各端点結合が同値類数を最大1減らすことによる下界。三値双対の符号計算は B∈(3/2,2) と係数範囲から厳密。

コードの固定配列・ビットマスクは生成入力（最大19点、18葉、9行）を前提にする。任意入力向け検証器としての安全性は主張しない。紙上で示された各制約から実配置のモデルが得られることの完全な形式証明は別問題。

固定原版SHA-256:
gen.py 7bd647fa3684d1b16e5b546362ec3af0bd798c4599269d5c00c9f7098830b42c
check.cpp 2679bfa2c05eac8561322cf004e2056a2d8bdeecb2443da7c9f87a878b258bf1
canonical model stream 3eabaa844fee7c50c7fb4a1a39c558b07a3ca20aaceca59ac82fb0fffe729928

原版をg++ -O3 -std=c++17で実行:
```
pass 0 models 40 covers 1136 complete missing-event pairings 4248 palette-ok 2560 survivors 0
pass 1 models 126 covers 13193 complete missing-event pairings 86740 palette-ok 57208 survivors 0
pass 2 models 128 covers 129892 complete missing-event pairings 2356828 palette-ok 1569180 survivors 0
```

新フロー版（palette途中枝刈り無効）:
```
pass 0 models 40 covers 1136 complete missing-event pairings 4444 palette-ok 2560 survivors 0
pass 1 models 126 covers 13193 complete missing-event pairings 95157 palette-ok 57208 survivors 0
pass 2 models 128 covers 129892 complete missing-event pairings 2682794 palette-ok 1569180 survivors 0
```
新フロー版（上記に加え外周の二面体対称性削減も無効）:
```
pass 0 models 496 covers 9120 complete missing-event pairings 29280 palette-ok 16848 survivors 0
pass 1 models 942 covers 74064 complete missing-event pairings 560496 palette-ok 341712 survivors 0
pass 2 models 312 covers 325944 complete missing-event pairings 6651800 palette-ok 3884664 survivors 0
```

再現: このディレクトリから
```sh
python3 replay_flow.py ../proof-compression/round-03
python3 replay_flow.py ../proof-compression/round-03 --nosym
```
Python3、g++ C++17。固定原版ハッシュ検査、一時ディレクトリで変換・実行。元の再帰的被覆・ペアリング列挙は共有するため、全検査器の独立実装ではない。元のreplay.sh全モードの実行とも区別する。

## 4. Lean側の実態

固定SHAの専用Curved Dudeney formalization CI https://github.com/tara-sooo/math/actions/runs/47490098734 は成功。固定依存取得・Statement照合・第4版実弧契約・Epsilon高速検査器とプロファイル等価性・kernel benchmark・build & audit の各step成功をActions APIで確認。一方同SHAの一般Lean build https://github.com/tara-sooo/math/actions/runs/47490098762 は失敗（Build and check Lean failure、conditional/geometric audit skipped）。失敗原因ログの特定は未実施。専用CIと混同しない。独立環境にはLean/lakeなし、ネットワーク制約もありローカル再ビルドなし。

RoundFour.lean の assemble_v5 / exclude_three_v5 は以下の明示的証明引数を取る。
1. CertifiedCutExtraction
2. CertifiedSkeletonConstruction
3. CertifiedTwoBadFromInfinite
4. CertifiedStraightTerminal
5. CertifiedCoverageArcs
6. FiniteClaim sharedModels Admissible
7. CertifiedEventContradictionArcs

Eta.upper、Alpha.smallExclusion、Eta.smallScaleRigidity、Eta.squareSideRigidityは既存証明から供給。Audit.lean の許可公理検査は有用だが、命題の証明を引数に取ることは公理依存ではないため、通過はこの7個の充足を意味しない。FastCheck.fastSharedCheckerSound は fastSharedCheck=true の引数を取る。FastBenchの2例のkernel評価と全モデルの閉評価は異なる。Delta.Generator の sharedModels は対称性削減なし、原版との数学的な全モデル対応・実配置の供給は別に確認が必要。同じ件数だけでは同一集合の証明にならない。実弧のarcID、ownerExact、endpointExact、oneOwnerCycle、actualSiteEq、doubleContact、actualAngle、motionForward、overlapForward等は忠実な契約だが、構造体のフィールドが宣言されていることと実配置から構成済みであることを区別する。主定理の無条件閉証明は現SHAでは確認できない。

## 5. 新定理と残余課題

NEW-PROOFS.md に完全な紙上証明を記録した。
- 正長さの存在を必要十分に判定する符号付きリテラル二重被覆の整数最大フロー。三値双対の列挙を廃止。全被覆・ペア列挙は残る。
- 全剛体運動が共通の点を同じ点へ送る場合の二次・四次距離モーメントによる反証。残余飽和・直線骨格・有限図式・円分体を使わない。鏡映・任意Jordan領域を維持。相対運動群に共通固定点がないケースは未解決。

全列挙廃止には、欠落イベントを持つ実配置からフローの閉集合障害を直接導くか、共通固定点を持たない相対運動の幾何的排除が必要。R5の方向軌道不変量だけでは偶数位数半回転を含む群が全軌道を殺す場合を排除できず、混合符号で無理回転と反射軸の条件が両立する代数例も残る。これらは実切断の反例ではない。本監査では全一般性の新しい無条件証明は得ていない。
