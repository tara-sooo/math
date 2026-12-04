# 第3巡・7担当実装仕様（共通基盤第4版、圧縮第4・5巡）

主経路は RoundFour.lean、StraightClosure.lean、ArcGeometry.lean、ArcProjection.lean、ArcVisibility.lean、Zeta/ArcPhase.lean。R4の無限残余排除とR5の実弧・端点弦有限経路を組み合わせる。旧RoundTwo/RoundThree、RetainedProvenance/TaggedProjection等は互換資産として保持するが、主経路の必須証明にはしない。監査済みStatement、固定依存、任意Jordan境界、鏡映、正面積境界、非整流可能曲線、厳密閉被覆、内部互いに素を維持。

未完成の提供名は実装の提出仕様。型定義だけでは証明完了にならない。各担当は新しい共通固定SHAから -r3-alpha 等の新枝を作る。既存r2枝を変更しない。共有型の変更は統合担当がレビューする。εは幾何から独立。δの projection/visibility は Events/FiniteClaim/CertifiedCoverageArcs/GeneratorPlan に依存しない。ζの位相は同じ実弧 witness の端点と実向きを使い、仮想図式を構築し直さない。

## α — 平面位相・局所sector・正向き

所有: Alpha.lean, Alpha/*.lean, docs/ALPHA.md。新規 Alpha/RoundThreeImpl.lean。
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
残存: actual owner/star の完全性、germ の局所一致の推移・向き、inside に沿った正向きと鏡映、共通小半径での sector 和、内部三叉の巡回二者組と外部三叉の鎖、実三角頂点の唯一所有者と局所外周区間。未マーク外周点は真の非退化直線区間上であることを証明する。一点接触の所有者に直線germを強制しない。三叉の総数上限（外部三叉も含む）は R4 §1,2.5 の実junction予算と各外周のjunction下限から導く。β・γへは局所link、直線性の実germ不変性、ζへは正向きと等長写像の符号を供給。R5: 同一実サイトの共通 SectorFamily から両隣接実弧の PlacedArcGerm・実角・鏡映符号を同定する。両flagが一つの別owner角へwhole-matchされる場合はordinary内部2者であることを局所linkから示す。人工sector/仮想点・第一退出rayと遠端弦の比例は不要。旧極限角・円弧性のための解析は不要。完了条件: 三つの提供定理と実link補題、有限枝の正向きに必要な物理的根拠を検証する。

## β — 全残余飽和の閉包と二つのBadTriple

所有: Beta.lean, Beta/*.lean, docs/BETA.md。新規 Beta/RoundThreeImpl.lean。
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
残存: αの外周区間から種・有限straight keys・選択閉包を実構成。SkeletonCertificate.outerCovered は Beta.ExteriorStraight c p のみを前提とする。全残余 R の所有者別 closure K と非孤立 support L を構成し、ordinary の実局所写像で双方の不変性を示す。反対色のmarkは局所写像を妨げない。K は選択区間の端点を含み得るため開直線区間の内部を排除し、一方の直線germを持つ点全体を排除しない。各ownerの proper K、空・singletonの処理、非例外gapの whole matching、直径固定で有限packing、同じgap/phaseへの回帰から周期的普通軌道、閉包からRの点を選び residual_misses_closed_unmarked により矛盾。有限gapから ClosureDecomposition。二独立色の partition を実構成し追加切断を other-color marked endpoint と対応させる。PortInventory の marked/added/addedTarget/addedInjective を構成、実pair involutionと2v+I_add の偶奇、I_add=0 の周期矛盾から全数式を証明。marked_positive_even を利用し active triple の寄与 0,0,1,3（外部は0/1）、総数≤3からちょうど2つのBadTripleを得る。2サイトは (Placement, Plane) で区別。R5有限側: 選択最大直線carrierを1 IDのまま残し、補区間を有限Rの点だけで分割した実Wと合わせ、WholeArcPartition を証明する。Wが直線か非直線かを問わず両配置で唯一の同じwhole W相手が存在することを証明。端点交換等長写像はslot交換として扱い、stabilizer分割や新切断点の伝播は不要。実境界の一つの巡回順序とαの外周区間をδへ渡す。完了条件: 上記providerを旧SimpleRay・phaseCore・rank2・gapChargeActual・matchingSignActualに依存せず構成する。旧回路契約の修復は主経路では不要。

## γ — 真の直線角グラフと全長辺の終端矛盾

所有: Gamma.lean, Gamma/*.lean, docs/GAMMA.md。新規 Gamma/StraightTerminalR4.lean。
既成成果: 実弧の自己等長性、有限グラフ計数、法線交差 actual_cut_normals_impossible（同一cut・異なるcutの両方）。旧 return/circularity は保存。
受取:
```lean
Alpha.localSectors : LocalSectorConstruction
Alpha.exteriorIntervals : ExteriorIntervalSupply
Eta.noOppositeSquareCorners : NoOppositeSquareCorners
Eta.squareTwoJunctionsOpposite : SquareTwoJunctionsOpposite
Eta.asymmetricNormalCrossing : AsymmetricNormalCrossing
```
提供:
```lean
Gamma.certifiedStraightTerminal : CertifiedStraightTerminal
-- ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
--   ∀ (F : Skeleton I), Beta.SkeletonCertificate F →
--     TwoBadTriples D → False
```
残存: StraightCorner（同一ownerの異なる選択最大直線carrierの共通端点）から真の非平坦角、実頂点タグ・重複辺を保持する有限二部グラフを作る。均衡 modulo π を実角から導く。BadTripleは角頂点なし、残る三叉が部分直線の場合の非均衡次数1頂点を許す。均衡成分の2m−3n≡0 mod6（現に存在する頂点のみ）と l=2−2β+d3 から全三角tipを含む真正木、唯一の次数3の実三叉、全均衡を証明。T外周3・S外周2 junctionを得る。ηの独立幾何からSの二junctionが対向開辺上にあり全四隅が残り、全長aの二辺と二つのS-tip pathを得る。実junctionにstraight-throughがないことから選択最大線分の whole matching と固定点なし双方向ペアを構成（有限残余を仮定しない）。同じ二つの色 involution に対し両端点を追う。π/2と3π/2の交替、BadTriple不入・T成分不入・他全長S辺への到達、最初の非ordinary到達から二本の真の法線を抽出。異なるT辺への正規化と交差・cut割当の全ケース。完了条件: CertifiedStraightTerminal の全証明を有限実図形から構成し旧極限角・再帰コア・円弧性に依存しない。必要なら有限 C/I パスの抽象補題を Delta.Alternating から利用するが FiniteResidual や CertifiedCoverageArcs は前提にしない。R5 §7 の f=0 の高rank排除は独立の任意補助定理であり、現行検査器の完成条件には追加しない。

## δ — 実弧・実slot・実atomと列挙網羅

所有: Delta.lean, Delta/*.lean, docs/DELTA.md。新規 Delta/ActualArcsR5.lean、Delta/TraceR5.lean、Delta/CoverageR5.lean。ArcGeometry/ArcVisibility/ArcProjectionは共有管理。
既成成果: finite partition、実whole match/first-exit、二involutionと実slot path、計量補題、component cover/namedSite、生成計画と網羅性、実raw token補題（旧経路互換）。第4版では仮想折れ線を使わない。
受取: Alpha.localSectors/ExteriorIntervalSupply、Beta.certifiedWholeArcPartition。射影の一般補題は新しいevent-free APIを使用。
```lean
Delta.certifiedArcDiagramFromPartition : CertifiedArcDiagramFromPartition
-- ∀ D I, IncidenceGeometry I → ∀ F,
-- Beta.SkeletonCertificate F → FiniteResidual F →
-- ∀ W : WholeArcPartition F, ∃ A : ArcDiagramData F,
--   Nonempty (PartitionExtension W A.boundary)
Delta.certifiedArcDiagram : CertifiedArcDiagram
Delta.arcTreeSupply {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (P : ArcDiagramProvenance B G O) : Delta.ArcTreeSupply P
Delta.arcTraceBound {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (P : ArcDiagramProvenance B G O) : Delta.ArcTraceBound O
Delta.certifiedCoverageArcs : CertifiedCoverageArcs
-- ∀ D I, IncidenceGeometry I → ∀ F,
-- Beta.SkeletonCertificate F → FiniteResidual F →
-- Nonempty (CertifiedFiniteWitnessArcs F)
Delta.passPathsArcs : Zeta.ArcPhase.PassPathProvider
```
上記 ArcTreeSupply / ArcTraceBound は実構成の証明目標。δが必要とするζの補題は以下（共通実装）。
```lean
Zeta.projection_contradiction_arcs {K : Subfield ℝ} {D : Three}
    {I : Incidence D} {F : Skeleton I} {B : FiniteBoundary F}
    {G : RetainedDiagram D} {O : Overlap G}
    {P : ArcDiagramProvenance B G O} (A : RawAtomOrder P)
    (h : Zeta.DirectionControl K G) (hK : Zeta.FieldObstruction K) : False
Delta.rank_visible_arcs {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    {P : ArcDiagramProvenance B G O} (A : RawAtomOrder P)
    (V : Delta.ArcTreeSupply P) :
    ∃ (e : Occurrence G) (b : Bool), O.twin e = e ∧
      0 < arcComponentRank G (Delta.arcSlotSite (e,b))
```
実弧: B.arcとG.edgeCountのEquiv、実owner・両端点・唯一のowner周期、実サイト同値（配置＋実座標）、非退化性、同じ端点集合を持つ異なる曲線は別ID。実whole carrier一致と別ownerでのみOverlap、端点bitは実端点一致から決める。Wの両配置でのwhole相手はW、葉は選択直線のみ。端点交換wordはbitを交換するだけで、stabilizer分割・新切断点伝播不要。弦は境界内部である必要なし。
角: 同じ共通半径・サイトのsectorから二つの実隣接germと角を同定。実passのみ省略、保持π角は除去しない。R5 §3のchi score・真pass≤2・保持π辺の偶路/偶cycle符号で passFilter。arcDegree は実corner IDの個数、arcCharge は実wedgeと全owner数から算出。名前とdegree/charge、未命名のdegree2/charge0、coverのcomponentとrankを同じ実角グラフから構成。葉のrun・row・sign・group・長さ・外周word・端点再利用、GeneratorPlan全入力とmodel membership。
実atom: FiniteBoundary.raw を選択segmentの真passでのみ分割、Wはsingleton。RawAtomOrder の実parent membership・全raw index partition・実正向きの端点chain・親の多atom→genuine pass・実直線性・splitAtPass/passSplit、raw twinの反対向き実端点、外周行の実carrierと正向きchainを構成。全raw indexを一度ずつ数える。座標一致だけからtwinを作らない。既存raw token・仮想step・BundleAllowed・TaggedRewriteは不要。
正rank可視性: multigraphの辺は intrinsic corner ID（parallel保持）。Cは角辺を渡り、非固定Iは別owner角へ移る。閉slot itineraryと同一siteに帰るleaf pathは非backtrackingなので木では不可能、これが ArcTreeSupply.periodicNotTree/treeLeafDistinct の証明。実owner外周leafから単一周期全体へ sourceReach。all-leaf-treeの下だけでzeroAlongEdgeを導く。allSelected_of_allTreeArcsでWが空と証明した後、木のcut chargeから整数π/6、実直線atomの連結graphで方向を伝播し allStraightDirections を証明。旧 allTreeDirections を任意弦図式へ仮定しない。rank_visible_arcs と実atom射影を使用。
Trace: arcTouched, arcTraceLink, ArcTraceBound のmod2注入を実双flag・doubleContactで証明。固定flagは偶数、非固定flagは対消滅。混色siteは全角のbit一致へ帰着。木の補辺bitsでcycle空間上限。実rank+1のpaletteをnamedSite/Pairingへ移し、same-site木排除・parity/capacityとAdmissibleを構成。ArcTreeSupply と ArcTraceBound はモデル生成より前に証明。正rank可視性をAdmissibleの仮定で循環させない。
完了条件: 実partition→ArcDiagramData→CertifiedFiniteWitnessArcs の全フィールドと上記provider、ζ用pass path到達を証明。旧virtual/nonflat/人工タグ/タグ束相殺/旧ProjectionProviderは要求しない。

## ε — 全1750モデルのカーネル評価

所有: Epsilon.lean, Epsilon/*.lean, docs/EPSILON.md。新規 shard は第2巡ブランチから必要なものを選択再利用する。
既成成果: 高速検査器の健全性、297種類の圧縮双対hint、fastProfiles_true_eq/false_eq、2件の by decide +kernel ベンチマーク。旧sample273も保存。全体評価の未成功shard群は第2巡担当枝に保存。実行時間とメモリは ROUND2-INTEGRATION.md。
R5では実図式の幾何だけ変更。有限モデル、生成器、Admissible、Events、PositiveMetric、FiniteClaim の意味・定義・データは第3版と完全一致。R5の35係数型、符号付き方向群、f=0解析は研究候補であり、全1750モデル評価の代替にしない。
受取: 同一 sharedModels, Admissible, FiniteClaim。幾何提供定理に依存しない。
```lean
Epsilon.fastSharedCheckerSound (h : Epsilon.fastSharedCheck = true) :
    FiniteClaim sharedModels Admissible
```
提供:
```lean
Epsilon.roundThreeChecked : Epsilon.fastSharedCheck = true
Epsilon.roundThreeFiniteClaim : FiniteClaim sharedModels Admissible
```
代替は検証済み claim_of_fastProfiles と同じ意味の全モデル閉評価（同じリスト、全網羅の証明が必須）。既存分割を用い、各shardのOLean・証明の再利用/メモリ量/heartbeat管理、全shardの証明合成を行う。外部検査の結果をLeanの証明としない。個数一致、代表例、native_decideは不可。完了条件: FiniteClaim sharedModels Admissible の無条件カーネル証明と全shard推移監査。

## ζ — 実弦位相・直接端点和射影

所有: Zeta.lean, Zeta/*.lean, docs/ZETA.md。新規 Zeta/RoundThreeArcs.lean。ArcProjection/ArcPhase の共有実装はレビューを経て修正。
既成成果: realCyclotomic obstruction、実slotRay・actual motion・rational phase、row/group・path determinant・mixed chart・actual phase labels、旧仮想経路の射影一般補題。R5では同じ汎用補題を再利用し、実弧witnessに依存する部分だけを Zeta.ArcPhase に特殊化した。
受取: αの実正向き・実接触、δの CertifiedFiniteWitnessArcs と PassPathProvider。実atomの証明はδの RawAtomOrder に含まれ、独立の旧ProjectionProviderを要求しない。
```lean
Zeta.arcPhaseGeometry : Zeta.ArcPhase.PhaseGeometryProvider
-- ∀ D I, IncidenceGeometry I → ∀ F,
-- Beta.SkeletonCertificate F → FiniteResidual F →
-- ∀ W : CertifiedFiniteWitnessArcs F,
--   Zeta.ArcPhase.OrientedIncidence W ∧ Zeta.ArcPhase.ExteriorAligned W
Zeta.certifiedPhysicalArcPhase : Zeta.ArcPhase.CertifiedPhysicalArcPhase
-- ∀ D I, IncidenceGeometry I → ∀ F,
-- Beta.SkeletonCertificate F → FiniteResidual F →
-- ∀ W : CertifiedFiniteWitnessArcs F, Events W.witness.pairing →
-- Nonempty (Zeta.ArcPhase.PhysicalArcPhaseCertificate W)
Zeta.certifiedEventArcs : CertifiedEventContradictionArcs
-- ∀ D I, IncidenceGeometry I → ∀ F,
-- Beta.SkeletonCertificate F → FiniteResidual F →
-- ∀ W : CertifiedFiniteWitnessArcs F, Events W.witness.pairing → False
certifiedEventArcs_of_geometry (H : Zeta.ArcPhase.PhaseGeometryProvider)
    (R : Zeta.ArcPhase.PassPathProvider) : CertifiedEventContradictionArcs
```
残存: 実方向での符号、反射下のpositive traversal、leaf encodeFlip、等row外周同方向、実pass carrierへのleaf pathを同じ実Wから証明。中間曲線の弦は実sector方向と一致不要。PhysicalArcPhaseCertificate に実orientation/chart/labels/passPathsを保持し、Events→実motionのK係数・passのK方向→実atom端点和矛盾を合成。ArcProjection は端点鎖 telescoping、involution cancellation、raw_to_retained/raw_to_exterior、cyclic affine orientationを直接証明する。δの可視性向けにイベント不要で供給。旧RawProjectionData/BundleAllowed/TaggedRewrite/任意ActualLeafPhases実現providerは必須ではない。完了条件: CertifiedEventContradictionArcs の実provider（δの未完成pass pathは明示引数として可）を提出。R5 §8–10 のsigned direction/odd-order/dual分析は独立任意補助研究、現在のEvents/finite claimを弱めない。

## η — 独立幾何：対角頂点排除と正方形外周二junction

所有: Eta.lean, Eta/*.lean, docs/ETA.md。新規 Eta/SquareExteriorR4.lean（法線数値補題は Eta/NormalCrossingR4.lean）。他担当のファイルを変更しない。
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
受取: 実IncidenceGeometry、αの唯一所有者・外周arcのowner一定補題（必要なら明示引数）。有限残余、γの角グラフ、δの有限図式、εの検査を不要とする。対角頂点排除は三角頂点と二点のcone/diameter等号、および三角頂点が一方の点と一致する特殊場合（R4 §3.3）を証明。二junctionの補弧を実ownerに割り当て、各補弧の二隅が隣接しjunctionが対向する開辺上になることを証明。非対称法線の厳密交差数値条件も独立に証明する。正方形幅の補助評価を使うときは軸平行例外と内部点条件を守る。完了条件: 三つの提供定理をγへ供給。既成面積・上界を変更しない。R5でも担当を維持する。R5 §7 の f=0 高rank排除をγが追加検討する場合にも実幾何補題を提供できる。これは独立した下界幾何の実装担当であり、γの全グラフ構成を肩代わりするものではない。

## 統合

RoundFour.lean の exclude_three_v5, assemble_v5, assemble_arbitrary_v5, assemble_v5_with_rigidity が主経路。7引数:
```lean
(cut : CertifiedCutExtraction)
(skeleton : CertifiedSkeletonConstruction)
(bad : CertifiedTwoBadFromInfinite)
(terminal : CertifiedStraightTerminal)
(coverage : CertifiedCoverageArcs)
(claim : FiniteClaim sharedModels Admissible)
(algebra : CertifiedEventContradictionArcs)
```
Eta.upper/SmallScaleRigidity/SquareSideRigidityは直接使用。未証明の7引数を実供給して初めて引数なしの主定理となる。第3版でCI検証された全旧資産も引き続きimport・監査し、旧経路は完成条件ではない。専用CIの固定Statement・pin・必須build・全第一者推移公理監査・source policyが成功した固定SHAを第三巡開始点とする。
