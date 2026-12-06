# 共通基盤 v5 — 列挙不要証明・7担当の実装仕様

紙上の固定入力: [COMPRESSED-PROOF.md / AUDIT.md / LEAN-PLAN.md](https://github.com/tara-sooo/math/tree/6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f/research/dudeney-curved/enumeration-free-independent)。v4 は 8509c389cb7720d36a5f81702d9fdb00ebf4b394。旧仕様は ROLES-v4.md に保存する。

共有API: CurvedDudeney/EnumerationFree/*.lean と RoundFive.lean。名前空間 CurvedDudeney.EnumerationFree (以下 EF)。役割の提出型は実際のLean宣言型であり、構造体の存在を仮定しただけでは完了ではない。共有APIの変更は統合担当が審査。作業は固定された専用CI成功SHAから新規 -v5-alpha 等に分岐し、既存担当枝を変更しない。各担当は受取型を引数とした汎用補題を先行実装できる。他担当の未完成の定理を独自公理で導入しない。

## α — 平面位相・局所sector・正向き

所有: Alpha.lean, Alpha/*.lean, docs/ALPHA.md。新規 Alpha/EnumerationFree.lean。
既成成果: JordanDiskEquivalence、crosscut/二切断抽出補題、真のmark、局所germ・第一退出・局所角、実incidence予算、smallExclusion。第3版CIで実Incidenceの構成と certifiedCutExtraction_of_sectors が検証済み。local sector の供給が未完。
提供仕様:
```lean
Alpha.localSectors : LocalSectorConstruction
Alpha.exteriorIntervals : ExteriorIntervalSupply
Alpha.certifiedCutExtraction : CertifiedCutExtraction
-- ∀ D : Three, ∃ I : Incidence D, Nonempty (IncidenceGeometry I)
-- LocalSectorConstruction:
-- ∀ (D : Three) (c : Placement) (x : Plane),
--   (actualOwners D c x).Nonempty →
--   ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ →
--     Nonempty (SectorFamily D c x r)
-- ExteriorIntervalSupply:
-- ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
--   UnmarkedExteriorStraight I ∧ OwnerExteriorStraight D
```
残存: actual owner/star の完全性、germ の局所一致の推移・向き、inside に沿った正向きと鏡映、共通小半径での sector 和、内部三叉の巡回二者組と外部三叉の鎖、実三角頂点の唯一所有者と局所外周区間。未マーク外周点は真の非退化直線区間上であることを証明する。一点接触の所有者に直線germを強制しない。三叉の総数上限（外部三叉も含む）は R4 §1,2.5 の実junction予算と各外周のjunction下限から導く。β・γへは局所link、直線性の実germ不変性、γ・δへは正向きと等長写像の符号を供給。列挙不要 §1–3: 同一実サイトの共通 SectorFamily から両隣接実弧の PlacedArcGerm・実角・鏡映符号を同定する。両flagが一つの別owner角へwhole-matchされる場合はordinary内部2者であることを局所linkから示す。人工sector/仮想点・第一退出rayと遠端弦の比例は不要。旧極限角・円弧性のための解析は不要。完了条件: 三つの提供定理と実link補題、有限枝の正向きに必要な物理的根拠を検証する。



## β — 全残余飽和の閉包と二つのBadTriple

所有: Beta.lean, Beta/*.lean, docs/BETA.md。新規 Beta/EnumerationFree.lean。
既成成果: StraightReach、有限キーから skeleton、実ordinary局所写像、最大直線carrier・有限interval packing、intervalGap の構成と有限性への帰着、旧回路関連補題。
提供仕様:
```lean
Beta.certifiedSkeleton : CertifiedSkeletonConstruction
-- ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
--   ∃ F : Skeleton I, Beta.SkeletonCertificate F
Beta.finiteClosureGaps {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {F : Skeleton I}
    (S : Beta.SkeletonCertificate F) : FiniteClosureGaps F
Beta.closureDecomposition {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {F : Skeleton I}
    (S : Beta.SkeletonCertificate F) : Nonempty (ClosureDecomposition F)
Beta.certifiedWholeArcPartition : CertifiedWholeArcPartition
-- ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
--   ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
--     Nonempty (WholeArcPartition F)
Beta.certifiedTwoBadFromInfinite : CertifiedTwoBadFromInfinite
-- ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
--   ∀ (F : Skeleton I), Beta.SkeletonCertificate F →
--     ¬ FiniteResidual F → TwoBadTriples D
```
受取: Alpha.exteriorIntervals : ExteriorIntervalSupply、実link補題。既存 Gamma.arc_self_isometry_square は arc 上で自己等長写像の二乗が恒等であることを示す。閉包の周期点排除に利用可。ただし gap の端点近傍での有限周期語の延長は別途証明する。
残存: αの外周区間から種・有限straight keys・選択閉包を実構成。SkeletonCertificate.outerCovered は Beta.ExteriorStraight c p のみを前提とする。全残余 R の所有者別 closure K と非孤立 support L を構成し、ordinary の実局所写像で双方の不変性を示す。反対色のmarkは局所写像を妨げない。K は選択区間の端点を含み得るため開直線区間の内部を排除し、一方の直線germを持つ点全体を排除しない。各ownerの proper K、空・singletonの処理、非例外gapの whole matching、直径固定で有限packing、同じgap/phaseへの回帰から周期的普通軌道、閉包からRの点を選び residual_misses_closed_unmarked により矛盾。有限gapから ClosureDecomposition。二独立色の partition を実構成し追加切断を other-color marked endpoint と対応させる。PortInventory の marked/added/addedTarget/addedInjective を構成、実pair involutionと2v+I_add の偶奇、I_add=0 の周期矛盾から全数式を証明。marked_positive_even を利用し active triple の寄与 0,0,1,3（外部は0/1）、総数≤3からちょうど2つのBadTripleを得る。2サイトは (Placement, Plane) で区別。列挙不要 §2 有限側: 選択最大直線carrierを1 IDのまま残し、補区間を有限Rの点だけで分割した実Wと合わせ、WholeArcPartition を証明する。Wが直線か非直線かを問わず両配置で唯一の同じwhole W相手が存在することを証明。端点交換等長写像はslot交換として扱い、stabilizer分割や新切断点の伝播は不要。実境界の一つの巡回順序とαの外周区間をγへ渡す。完了条件: 上記providerを旧SimpleRay・phaseCore・rank2・gapChargeActual・matchingSignActualに依存せず構成する。旧回路契約の修復は主経路では不要。



## γ — 有限同期化・外周分割・角対応グラフ（§3–4, §7.2）
所有: Gamma/EnumerationFree/*.lean, docs/GAMMA-v5.md。既存 Gamma の actual_word_transport、arc_self_isometry_square、finite graph、Delta.Alternating の involution/slot-path を再利用。旧仮想辺生成器は不要。
受取: Alpha.localSectors : LocalSectorConstruction、Alpha.exteriorIntervals : ExteriorIntervalSupply、Beta.certifiedWholeArcPartition : CertifiedWholeArcPartition、Eta の独立法線・頂点幾何。実有限 W を任意の引数として同期化以降を並列に進める。
提供:
```lean
Gamma.certifiedSynchronization : EF.CertifiedSynchronization
Gamma.certifiedExterior : EF.CertifiedExterior
Gamma.certifiedCornerRanks : EF.CertifiedCornerRanks
Gamma.certifiedSevenRigidity : EF.CertifiedSevenRigidity
```
具体型は Synchronization.lean, Exterior.lean, RoundFive.lean。有限 pass 経路、全 cut 閉性・厳密な集合等式、実 carrier 同期化・接触と正向き、外周 interval の実全単射、mate の長さ・端点輸送、cross の存在を構成する。pass score f≤2、非有限開始集合の長さ零、最大有限区間、k≡f mod 2、f=2 の B∞ 二本の排除を旧rank-visible等に置換しない。C/I 経路の有限化は selected open carriers の一次元長さだけを使う。W は whole のまま。角グラフは真の同期切断角をすべて含み、重複辺を保つ。角度収支は EF.component_balance, EF.component_degree_sum, EF.leaf_excess_identity, EF.universal_angle_charge を利用し、CornerBalances を実 sector と degree から導く。Y は木、全rank≤1、木数m−4、不可視のrank1を許す。ExteriorBudget と SevenRigidity の実計数を完成。SevenRigidity は δの完成を待たず、任意の EndpointClasses を引数として証明できる。完了: 4 provider の全フィールド、pass/角/外周の実由来を確認。

## δ — 有限帯・境界語・ホロノミー（§5–6, §7.5）
所有: Delta/EnumerationFree/*.lean, docs/DELTA-v5.md。既存 Delta.Alternating の実パス、slot、角対応・実whole matching、Gamma.motionCoef・等長写像代数を再利用。
受取: γの SynchronizedIncidence, ExteriorData, ExteriorBudget, CornerComponents, CornerBalances。任意のこれらのデータから構築するのでγのprovider完成を待たない。
提供:
```lean
Delta.certifiedStripWords : EF.CertifiedStripWords
Delta.certifiedRegimeSplit : EF.CertifiedRegimeSplit
Delta.certifiedHalfTurns : EF.CertifiedHalfTurns
```
StripWords.lean の RibbonIncidence, EndpointClasses, ComplementBlocks, StripWords, HolonomyData の全フィールドを実旗と巡回順序から構築。N と corner/middle blocks の有限辺貼り合わせ、disk/annulus/Möbius の直接分解、c=m−4+2A+B、free group の生成と境界関係、符号と偶数abelianization、回転括弧を証明。閉 middle 帯を除外しない。N の二頂点・m本の帯と reference owner の縮約、actual motion を FreeGroup.lift で実現し、gauge alignment と回転の一致を示す。無限混合、有限有理、保存の三 regime を実 group から導く。δは EF.Heisenberg、EF.word_heis_commutator、EF.independent_bridge、EF.unique_annulus を再利用して半回転を得る。外部の面分類・群表示定理を要しない。ζには具体的 MixedInfiniteData/PreservingData/HalfTurnData を渡し、εには実有理係数と identity class の情報を渡す。完了: 3 provider と境界語・ホロノミー実現全証明。

## ε — 有限連立方程式・面積矛盾（§6.2, §7.4）
所有: Epsilon/EnumerationFree/*.lean, docs/EPSILON-v5.md。旧1750モデル評価は互換資産として停止。既存 Zeta.Field の realCyclotomic_totallyReal, equalAreaSide_not_totallyReal を再利用する。EF.separate_finite_system（有限行列の係数分離）、EF.finite_vector_completeness（有限次元の完全性）、EF.first_area_from_system と EF.second_area_from_system を共有。
受取: 任意の EF.ActualFiniteInstance、RationalMotionCoefficients、PreservingData、IdentityHolonomy、c+2=m。δ/γの実供給前に仮定引数から線形符号化を構築できる。
提供:
```lean
Epsilon.certifiedFirstArea : EF.CertifiedFirstArea
Epsilon.certifiedIdentityArea : EF.CertifiedIdentityArea
```
第一: Coordinates.lean の CoordinateColumn/CoordinateRow と coordinateMatrix を使用（実物理サイト、piece平行移動、各外周interval長さを列、affine congruence、外周差、7 tipを行とする固定構成）。CoordinateChart の実係数・向き・tip、ActualCoordinateEncoding の実解 actualSolves と任意の b0 解の decode を証明。反射で正向きを入れ替え、外周各辺を同じ直線に置く。符号付き長さ・零長さ許容、解を新たなJordan領域と主張しない。第二: identity holonomy の frame を実 endpoint class で構成。d0/d1 の零合成、非自明T-T回転と cross から単射・全射、sidePairMatrix の実解、符号付き長さから閉vector、全potential解の decode を証明。旧 Zeta.exists_projection や任意実線形射影に依存しない。完了: 上記2 provider の具体行列・実解・復号証明、両面積矛盾の接続。第一者推移依存監査に旧検査器や射影が入らないこと。

## ζ — 外周端点・6/7ペア構造排除（§6.1, §7.1/3, §8–9）
所有: Zeta/EnumerationFree/*.lean, docs/ZETA-v5.md。既存位相・円分係数・端点位相のうち列挙に依存しない補題、Delta.Alternating と実長さを再利用。EF.endpoint_type_even、EF.singleton_adjacent_pair、EF.angle_parity、EF.halfTurn_tip_parity、EF.preserving_count_middle を使用。
受取: EF.ActualFiniteInstance と MixedInfiniteData/PreservingData/HalfTurnData、SevenRigidity。実供給前から抽象引数に対する構造証明を進める。
提供:
```lean
Zeta.certifiedMixedInfinite : EF.CertifiedMixedInfinite
Zeta.certifiedPreservingCount : EF.CertifiedPreservingCount
Zeta.certifiedMaximalCountExclusion : EF.CertifiedMaximalCountExclusion
Zeta.certifiedTerminalData : EF.CertifiedTerminalData
Zeta.sixPairCases : EF.SixPairCases
Zeta.sevenPairCases : EF.SevenPairCases
```
混合無限: parity character、disk/Möbius のrank、deficit inventory、固定反射側の長さ矛盾。保存: sigma*pi の cycle count（cross を最初に取り、後のtransposition変化 ±1）、c≤m と parity、c=m の同一T側/唯一mixing/S barrier、長さと角収支による除外。半回転: singleton を強制、Y/Hで全S tipを覆えない、同一配置の二つの元のsingletonを除外。m=6は全side degree≤2/高degree T/高degree S、m=7はfull S side 0/1/2、2はcross全て/残余mateへ分岐。各構造的分岐内の証明を実装し、候補生成・網羅表・有限モデル判定・旧イベントへの還元はしない。完了: 上記6 provider、全分岐の不可能性を実長さ・クラス・角度から証明。

## η — 独立幾何：対角頂点排除と正方形外周二junction

所有: Eta.lean, Eta/*.lean, docs/ETA.md。新規 Eta/EnumerationFree/*.lean。他担当のファイルを変更しない。
既成成果（無条件）:
```lean
Eta.upper : UpperBound
Eta.jordan_dissection_volume {T S : Set Plane} {k : ℕ}
    (hT : IsClosed T) (hS : IsClosed S)
    (hT0 : volume (frontier T) = 0) (hS0 : volume (frontier S) = 0)
    (hD : JordanDissectsInto T S k) : volume T = volume S
Eta.squareSideRigidity : SquareSideRigidity
Eta.smallScaleRigidity : SmallScaleRigidity
```
外側二領域の零面積frontier以外に個々のJordan境界の零面積を仮定しない。面積剛性は新組立の証明引数から削除。
新目標（R4 §3.3,3.4,4.4）:
```lean
Eta.noOppositeSquareCorners : NoOppositeSquareCorners
-- ∀ (D : Three) (i : Fin 3) (p q : Plane),
-- p ∈ D.placed .target i → q ∈ D.placed .target i →
-- dist p q ^ 2 = 2 * equalAreaSide ^ 2 → False
Eta.squareTwoJunctionsOpposite : SquareTwoJunctionsOpposite
-- ∀ (D : Three) (I : Incidence D) (J : IncidenceGeometry I),
-- (J.junctions .target).card = 2 → ∃ x y : Plane, x ≠ y ∧
-- (↑(J.junctions .target) : Set Plane) = {x,y} ∧
-- ¬ OuterCorner .target x ∧ ¬ OuterCorner .target y ∧
-- ((x 1 = 0 ∧ y 1 = equalAreaSide) ∨
--  (y 1 = 0 ∧ x 1 = equalAreaSide) ∨
--  (x 0 = 0 ∧ y 0 = equalAreaSide) ∨
--  (y 0 = 0 ∧ x 0 = equalAreaSide))
Eta.asymmetricNormalCrossing : AsymmetricNormalCrossing
```
受取: 実IncidenceGeometry、αの唯一所有者・外周arcのowner一定補題（必要なら明示引数）。有限残余、γの角グラフ、δの有限図式、εの検査を不要とする。対角頂点排除は三角頂点と二点のcone/diameter等号、および三角頂点が一方の点と一致する特殊場合（R4 §3.3）を証明。二junctionの補弧を実ownerに割り当て、各補弧の二隅が隣接しjunctionが対向する開辺上になることを証明。非対称法線の厳密交差数値条件も独立に証明する。正方形幅の補助評価を使うときは軸平行例外と内部点条件を守る。完了条件: 三つの提供定理をγへ供給し、次の CertifiedStraightTerminal を構成。既成面積・上界を変更しない。R5でも担当を維持する。R5 §7 の f=0 高rank排除をγが追加検討する場合にも実幾何補題を提供できる。これは独立した下界幾何の実装担当であり、γの全グラフ構成を肩代わりするものではない。


追加担当（旧γから移管し、同期化担当の作業量を軽減）:
```lean
Eta.certifiedStraightTerminal : CertifiedStraightTerminal
```
§2.2: StraightCorner（同一ownerの異なる選択最大直線carrierの共通端点）から真の非平坦角、実頂点タグ・重複辺を保持する有限二部グラフを作る。均衡 modulo π を実角から導く。BadTripleは角頂点なし、残る三叉が部分直線の場合の非均衡次数1頂点を許す。均衡成分の2m−3n≡0 mod6（現に存在する頂点のみ）と l=2−2β+d3 から全三角tipを含む真正木、唯一の次数3の実三叉、全均衡を証明。T外周3・S外周2 junctionを得る。ηの独立幾何からSの二junctionが対向開辺上にあり全四隅が残り、全長aの二辺と二つのS-tip pathを得る。実junctionにstraight-throughがないことから選択最大線分の whole matching と固定点なし双方向ペアを構成（有限残余を仮定しない）。同じ二つの色 involution に対し両端点を追う。π/2と3π/2の交替、BadTriple不入・T成分不入・他全長S辺への到達、最初の非ordinary到達から二本の真の法線を抽出。異なるT辺への正規化と交差・cut割当の全ケース。完了条件: CertifiedStraightTerminal の全証明を有限実図形から構成し旧極限角・再帰コア・円弧性に依存しない。必要なら有限 C/I パスの抽象補題を Delta.Alternating から利用するが FiniteResidual や CertifiedCoverageArcs は前提にしない。R5 §7 の f=0 の高rank排除は独立の任意補助定理であり、現行検査器の完成条件には追加しない。



## 統合
`EF.Providers` の20フィールドを上記の実提供定理で満たす。RoundFive.lean の `EF.exclude_three_enumerationFree`、`EF.assemble_enumerationFree`、`EF.assemble_arbitrary_enumerationFree`、`EF.assemble_enumerationFree_with_rigidity` が新主経路。上界・任意有限個数の面積剛性は既存 Eta の無条件証明から接続する。共通基盤の成功条件は全新規/既存コードのbuild、全第一者宣言の推移公理監査、固定入力検証、新組立の型・証明依存監査。provider の実証明が残る限り無条件最小性の完成ではない。
