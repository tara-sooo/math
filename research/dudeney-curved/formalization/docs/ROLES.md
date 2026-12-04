# 第3巡・7担当実装仕様（圧縮第4巡）

主経路は RoundThree.lean、StraightClosure.lean、PhysicalPhaseContracts.lean。旧 RoundTwo.lean、再帰コア・円弧性・端点回路の検証済み補題は互換資産として保存するが、主経路の完成条件に含めない。紙上証明の固定参照は README.md。監査済み Statement.lean と依存固定を変更しない。正面積境界、非整流可能曲線、鏡映、厳密閉被覆と内部互いに素をすべて許す。

以下の未完成の提供名は提出仕様であり Lean の公理宣言ではない。provider は実際の構成証明を提出する。共通契約を勝手に弱めたり、実配置に由来するべき証明を新しい仮定として隠したりしない。他担当の未完成定理を必要とする部分は、以下の正確な型を引数に持つ条件付き補題として先に構成する。

## α — 平面位相・局所sector・正向き

所有: Alpha.lean, Alpha/*.lean, docs/ALPHA.md。新規 Alpha/RoundThreeImpl.lean。
既成成果: JordanDiskEquivalence、crosscut/二切断抽出補題、真のmark、局所germ・第一退出・局所角、実incidence予算、smallExclusion。第2巡 Incidence の elaboration 修復を統合側で試行した。完成済みと数えるのは統合CIに通った範囲のみ（ROUND2-INTEGRATION.md）。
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
残存: actual owner/star の完全性、germ の局所一致の推移・向き、inside に沿った正向きと鏡映、共通小半径での sector 和、内部三叉の巡回二者組と外部三叉の鎖、実三角頂点の唯一所有者と局所外周区間。未マーク外周点は真の非退化直線区間上であることを証明する。一点接触の所有者に直線germを強制しない。三叉の総数上限（外部三叉も含む）は R4 §1,2.5 の実junction予算と各外周のjunction下限から導く。β・γへは局所link、直線性の実germ不変性、ζへは正向きと等長写像の符号を供給。旧極限角・円弧性のための解析は不要。完了条件: 三つの提供定理と実link補題、有限枝の正向きに必要な物理的根拠を検証する。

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
Beta.certifiedTwoBadFromInfinite : CertifiedTwoBadFromInfinite
-- ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
--   ∀ (F : Skeleton I), Beta.SkeletonCertificate F →
--     ¬ FiniteResidual F → TwoBadTriples D
```
受取: Alpha.exteriorIntervals : ExteriorIntervalSupply、実link補題。既存 Gamma.arc_self_isometry_square は arc 上で自己等長写像の二乗が恒等であることを示す。閉包の周期点排除に利用可。ただし gap の端点近傍での有限周期語の延長は別途証明する。
残存: αの外周区間から種・有限straight keys・選択閉包を実構成。SkeletonCertificate.outerCovered は Beta.ExteriorStraight c p のみを前提とする。全残余 R の所有者別 closure K と非孤立 support L を構成し、ordinary の実局所写像で双方の不変性を示す。反対色のmarkは局所写像を妨げない。K は選択区間の端点を含み得るため開直線区間の内部を排除し、一方の直線germを持つ点全体を排除しない。各ownerの proper K、空・singletonの処理、非例外gapの whole matching、直径固定で有限packing、同じgap/phaseへの回帰から周期的普通軌道、閉包からRの点を選び residual_misses_closed_unmarked により矛盾。有限gapから ClosureDecomposition。二独立色の partition を実構成し追加切断を other-color marked endpoint と対応させる。PortInventory の marked/added/addedTarget/addedInjective を構成、実pair involutionと2v+I_add の偶奇、I_add=0 の周期矛盾から全数式を証明。marked_positive_even を利用し active triple の寄与 0,0,1,3（外部は0/1）、総数≤3からちょうど2つのBadTripleを得る。2サイトは (Placement, Plane) で区別。完了条件: 上記providerを旧SimpleRay・phaseCore・rank2・gapChargeActual・matchingSignActualに依存せず構成する。旧回路契約の修復は主経路では不要。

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
残存: StraightCorner（同一ownerの異なる選択最大直線carrierの共通端点）から真の非平坦角、実頂点タグ・重複辺を保持する有限二部グラフを作る。均衡 modulo π を実角から導く。BadTripleは角頂点なし、残る三叉が部分直線の場合の非均衡次数1頂点を許す。均衡成分の2m−3n≡0 mod6（現に存在する頂点のみ）と l=2−2β+d3 から全三角tipを含む真正木、唯一の次数3の実三叉、全均衡を証明。T外周3・S外周2 junctionを得る。ηの独立幾何からSの二junctionが対向開辺上にあり全四隅が残り、全長aの二辺と二つのS-tip pathを得る。実junctionにstraight-throughがないことから選択最大線分の whole matching と固定点なし双方向ペアを構成（有限残余を仮定しない）。同じ二つの色 involution に対し両端点を追う。π/2と3π/2の交替、BadTriple不入・T成分不入・他全長S辺への到達、最初の非ordinary到達から二本の真の法線を抽出。異なるT辺への正規化と交差・cut割当の全ケース。完了条件: CertifiedStraightTerminal の全証明を有限実図形から構成し旧極限角・再帰コア・円弧性に依存しない。必要なら有限 C/I パスの抽象補題を Delta.Alternating から利用するが FiniteResidual や CertifiedCoverage は前提にしない。

## δ — 有限図式の構成と列挙網羅

所有: Delta.lean, Delta/*.lean, docs/DELTA.md。新規 Delta/RoundThreeImpl.lean。FiniteGeometry/TaggedProjectionは共通レビュー。
既成成果: 二involution経路、有限partition、first exit・実whole match補題、人工tag、raw token反転、singleton相殺、角・charge・metric補題、生成計画と網羅性の抽象補題。Boundary/Matchingの統合修復の結果はCI記録に従う。
受取: Alpha.exteriorIntervals, Alpha.localSectors, Beta.certifiedSkeleton。event-free projectionの一般API:
```lean
projection_contradiction_certified {D : Three} {I : Incidence D}
    {F : Skeleton I} {B : FiniteBoundary F} {G : RetainedDiagram D}
    {O : Overlap G} {P : RetainedProvenance B G O}
    {K : Subfield ℝ} {h : Zeta.DirectionControl K G}
    (hK : Zeta.FieldObstruction K) (A : ProjectionProvenance P K h) : False
Zeta.realCyclotomic_obstruction : Zeta.FieldObstruction Zeta.realCyclotomic
```
提供:
```lean
Delta.certifiedCoverage : CertifiedCoverage
-- ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
-- ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
-- Nonempty (CertifiedFiniteWitness F)
Delta.projectionProvenance {D : Three} {I : Incidence D}
    {F : Skeleton I} {B : FiniteBoundary F} {G : RetainedDiagram D}
    {O : Overlap G} (P : RetainedProvenance B G O)
    (K : Subfield ℝ) (h : Zeta.DirectionControl K G) :
    Nonempty (ProjectionProvenance P K h)
Delta.passPaths : Zeta.PassPathProvider
```
残存: R3 finite branch unchanged。実有限分割・whole matching・stabilizer分割・4辺pathを実等長写像で運ぶ。人工タグは同座標で同一視しない、真の直線通過点と保持π角を区別。角和・pseudo-flat符号・charge/degree/trace/pass≤2、実外周word/run/owner/row/group/length、正rank可視性と完全 Admissible/metric。ProfileInput/GeneratorPlan の全入力を実配置から構成し共有生成器の membership を証明。BundleAllowed による複数rawタグの非空・重複なし・互いに素・実raw path端点・反転token対応・内部有効性を証明。旧 TaggedRewrite は BundledRewrite.legacy で利用でき、双方向相殺はK方向を要求しない。束の選び方が実境界に由来することは未証明義務。Events, FiniteClaim, CertifiedCoverage を raw 射影に仮定しない。ζが必要とする genuine pass carrier の leaf path 到達と実finite witnessの整合を証明する。完了条件: 三つの提供定理と実finite witnessの全フィールドを構成。

## ε — 全1750モデルのカーネル評価

所有: Epsilon.lean, Epsilon/*.lean, docs/EPSILON.md。新規 shard は第2巡ブランチから必要なものを選択再利用する。
既成成果: 高速検査器の健全性、297種類の圧縮双対hint、fastProfiles_true_eq/false_eq、2件の by decide +kernel ベンチマーク。旧sample273も保存。全体評価の未成功shard群は第2巡担当枝に保存。実行時間とメモリは ROUND2-INTEGRATION.md。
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

## ζ — 実位相を保持した円分体・射影

所有: Zeta.lean, Zeta/*.lean, docs/ZETA.md。新規 Zeta/RoundThreeImpl.lean。
既成成果: realCyclotomic obstruction、一般 projection、実slot/ray/phase/方向/行列式、chartLeafData、certifiedEvent_of_passPaths。旧任意RealizationProviderは互換用であり必須ではない。
受取: αの局所正向き、δの projectionProvenance と passPaths（上記署名）。Eventsは明示的な引数としεの実評価に依存しない。
提供:
```lean
Zeta.phaseGeometry : Zeta.PhaseGeometryProvider
-- ∀ D I, IncidenceGeometry I → ∀ F,
-- Beta.SkeletonCertificate F → FiniteResidual F →
-- ∀ W : CertifiedFiniteWitness F, OrientedIncidence W ∧ ExteriorAligned W
Zeta.certifiedPhysicalPhase : CertifiedPhysicalPhaseData
-- ∀ D I, IncidenceGeometry I → ∀ F,
-- Beta.SkeletonCertificate F → FiniteResidual F →
-- ∀ W : CertifiedFiniteWitness F, Events W.witness.pairing →
-- Nonempty (PhysicalPhaseCertificate W)
Zeta.certifiedEvent : CertifiedEventContradiction
-- ∀ D I, IncidenceGeometry I → ∀ F,
-- Beta.SkeletonCertificate F → FiniteResidual F →
-- ∀ W : CertifiedFiniteWitness F, Events W.witness.pairing → False
```
既存同名の条件付き補題がある場合は新提供名を certifiedEventR3 等にし、完成時の型は上記のままにする。PhysicalPhaseCertificate は実 orientation, mixed chart, labels, passPaths を同じWについて保持する。certifiedPhysicalPhase_of_geometry, PhysicalPhaseCertificate.direction, certifiedEvent_from_physical, certifiedEvent_v4 を用いる。抽象 ActualLeafPhases を任意に量化して実現性を要求しない。残存: 実向き・外周整列を構成し、同じWから実方向の有理性、genuine pass path、raw projectionへ接続。δへはEvents不要の射影一般補題のみを供給。完了条件: CertifiedEventContradiction を実提供定理から合成（δの独立providerを明示引数にできる形で提出）。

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
受取: 実IncidenceGeometry、αの唯一所有者・外周arcのowner一定補題（必要なら明示引数）。有限残余、γの角グラフ、δの人工図式、εの検査を不要とする。対角頂点排除は三角頂点と二点のcone/diameter等号、および三角頂点が一方の点と一致する特殊場合（R4 §3.3）を証明。二junctionの補弧を実ownerに割り当て、各補弧の二隅が隣接しjunctionが対向する開辺上になることを証明。非対称法線の厳密交差数値条件も独立に証明する。正方形幅の補助評価を使うときは軸平行例外と内部点条件を守る。完了条件: 三つの提供定理をγへ供給。既成面積・上界を変更しない。これは独立した下界幾何の実装担当であり、γの全グラフ構成を肩代わりするものではない。

## 統合

RoundThree.assemble_v4, assemble_arbitrary_v4 の証明引数は cut,skeleton,bad,terminal,coverage,claim,algebra の7つ。個別providerの提出が完了して初めて引数なしの主定理を宣言する。α/ηの補助providerはβ/γ/δ/ζの実証明に合成し、最終7引数以外の仮定を残さない。第3巡では検証済み共通固定SHAから新規 -r3-alpha 等を作成する。第2巡枝を変更しない。全宣言の推移監査を行い、旧未import候補と第2巡未成功shardは完成済みと数えない。
