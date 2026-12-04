# 第2巡・担当実装仕様

対象は固定された Statement.lean の MinimumFour と、別途 ArbitraryScaleMinimumFour。任意Jordan境界、反転を含む等長写像、厳密閉被覆、内部互いに素を維持する。一般化研究は今回の依存に入れない。圧縮第3巡と第2巡の参照節は README の固定リンクを使用。

## 共有契約と依存

第2巡は RoundTwo.lean の組立を採用する。旧 Contracts.assemble は互換性のため残すが、弱い旧 witness を用いて完成としない。名前空間は CurvedDudeney。以下の署名は既存の型を使用する提出定理の仕様（未実装の名前は新規公理ではない）。全証明フィールドの構成が必要であり、レコードを引数に取る条件付き補題と無条件の構成定理を区別する。

- IncidenceGeometry.lean → CoreCertificates.lean / RecurrentContracts.lean → Gamma/OrderedReturn.lean
- FiniteGeometry.lean は同じ I,F に実有限境界、タグ、生成計画、cover/pairing/metric を接続する。
- ProjectionAPI.lean は Zeta/Field.lean, Zeta/Projection.lean だけに依存する一般API。Delta/Visibility.lean から利用できる。Zeta.lean の Events 部分を import しない。
- TaggedProjection.lean は実有限図式から射影 rewrite を構成する契約。δの正rank可視性を証明する際は、有限生成・Admissible の構成**前**に同じ RetainedProvenance を使用する。CertifiedCoverage や Events に依存してはならない。
- ModelUniverse.lean の CurvedDudeney.sharedModels : List Model := Delta.generatedModels。εはこのリストと同じ Admissible, FiniteClaim を対象にする。
- RoundTwo.lean が両枝を合成する。未完成の他担当の定理は下記型の明示引数にする。共通ファイルは統合担当所有、担当間の変更は差分レビューを経る。

各担当の新規提出モジュールは原則として `Alpha/RoundTwoImpl.lean` 等とし、必要なら `CurvedDudeney.RoundTwo` を import する。既存の Alpha.lean 等から新規実装を逆importしない。最終組立を別モジュールにすることで、RoundTwo の契約を利用しても循環しない。ModelUniverse.lean は ε の実装を import しない。δの図式契約はεに依存しない。

## α — Jordan 位相と局所incidence
所有: Alpha.lean, Alpha/*.lean, docs/ALPHA.md。IncidenceGeometry.lean の変更提案は共通レビュー。
検証済み: Schoenflies の Jordan 曲線・領域への対応、境界延長、閉性/compact/inside/closure/frontier、jordanPieceTopology、smallExclusion (k<3)。Transport の初回候補の型エラーを統合側で修正し、必須 import に移行。最新CIで確認する。
受取: Statement.lean の Dissection/Three/Arc、上流 Schoenflies、独立の補題 `Eta.upper : UpperBound`（αの証明に不要）。
提供（既存または第2巡で証明）:
```lean
Alpha.jordanPieceTopology : JordanPieceTopology
Alpha.smallExclusion : SmallExclusion
-- 新規証明
Alpha.certifiedCutExtraction : CertifiedCutExtraction
-- CertifiedCutExtraction =
-- ∀ D : Three, ∃ I : Incidence D, Nonempty (IncidenceGeometry I)
Alpha.diskEquivalence : JordanDiskEquivalence
Alpha.smallScaleRigidity : SmallScaleRigidity
```
残存: 一般crosscutをJordanDiskへ移送し2回の切断抽出、真の接触・owner/port/triple・marksの完全対応、局所sector（共通小半径、第一退出、正向き、境界の合致、角度和、反転時 -det の符号）。βの gap/attachment のため実境界向き保存・反転を提供。全 marks が真のcorner/junction/tripleに対応すること、実接触の局所一意性を構成。面積については境界零測度を仮定せず、R2の半境界重みと有限例外を用いる。第2巡完了: certifiedCutExtraction の全フィールドを D から証明、diskEquivalence、smallScaleRigidity を独立に完成（必要ならηに分担）。旧 Incidence の数値だけでは不可。

## β — 残余飽和・再帰コア
所有: Beta.lean, Beta/*.lean, docs/BETA.md。CoreCertificates.lean と RecurrentContracts.lean の共通契約は統合管理（移動済み定義は Beta 名前空間を保持）。
検証済み: actual ordinary transport、一意性を仮定した orbit saturation / infinite ray、phase tail の閉性・compact性・非空、抽象 rank/count、端点の符号付き角度相殺、CertifiedCore.toRecurrentCore。これらは条件付き証明でありコア存在の証明ではない。
受取: `Alpha.certifiedCutExtraction : CertifiedCutExtraction` を必要なら引数とする。局所一意性は IncidenceGeometry.localUnique。
提供:
```lean
Beta.certifiedSkeleton : CertifiedSkeletonConstruction
-- ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
--   ∃ F : Skeleton I, Beta.SkeletonCertificate F
Beta.certifiedCore : CertifiedCoreConstruction
-- ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
--   ∀ (F : Skeleton I), Beta.SkeletonCertificate F →
--     ∀ R : SimpleRay F, ∃ C : Beta.CertifiedCore R, Nonempty (CoreGeometry C)
certifiedRay_from_incidence {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {F : Skeleton I}
    (S : Beta.SkeletonCertificate F) (h : ¬ FiniteResidual F) :
    Nonempty (SimpleRay F)
```
残存: 実境界上の最大直線区間と例外連結成分の有限性、有限選択閉包、両色残余マーク飽和を構成。無限rayから有限gap→最小非直線コア、owner/phaseごとの実material/attachment 被覆と順序、実transport・endpoint circuits、gap charge の注入と数え上げを証明。active triple parity・符号相殺から rank=2。CoreGeometry の ordered、matchingSignActual、matchOrdered、gapChargeActual を実配置から証明する。γから円弧性を仮定しない。第2巡完了: 両提出定理を実装し、同じ F,R,C が δ/γ で使用可能。

## γ — 円弧性と終端矛盾
所有: Gamma.lean, Gamma/*.lean（OrderedReturn.lean の共有署名変更はレビュー）, docs/GAMMA.md。
検証済み: コンパクト自己等長包含、回転座標・共通中心からの円弧性、部分弧の順序・包含、rank2の数値分類、ActualWord の実transport、RootReturn からの条件付き円弧性、終端の数値補題。
受取: βの CertifiedSkeletonConstruction/CertifiedCoreConstruction、αの IncidenceGeometry、CoreGeometry。共通API:
```lean
Gamma.circular_of_ordered_root_fixed {D : Three} {I : Incidence D}
    {F : Skeleton I} {R : SimpleRay F} (C : Beta.CertifiedCore R)
    (W : Gamma.OrderedRootReturn C) (o : Plane)
    (h : ∀ b, W.rootReturn.exchange.branchMap b o = o) : C.graph.Circular
```
提供:
```lean
Gamma.certifiedCircularity : CertifiedCircularity
Gamma.certifiedTerminal : CertifiedTerminal
-- CertifiedCircularity:
-- ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
--   ∀ (F : Skeleton I), Beta.SkeletonCertificate F →
--     ∀ (R : SimpleRay F) (C : Beta.CertifiedCore R),
--       CoreGeometry C → C.graph.Circular
-- CertifiedTerminal: 同じ引数で CoreGeometry C → C.graph.Circular → False
```
残存: 実 degree2縮約、bouquet/theta/dumbbell の分類と実 return word、順序付き分割（domain/range の index permutation を明示）、first return の phase/owner/point と trace、実motion の合成・向き、共通中心・非周期dense returnから円弧性。WholeStep の到達を実縮約から証明（必要な一般化は同一実motion合成で行う）。active triples の角度・charge、有限角度グラフ、perpendicular seam の実交差矛盾。第2巡完了: 上記二定理を βの証明の完成を待たず、同じ型の引数から構築。

## δ — 有限残余・図式と生成網羅
所有: Delta.lean, Delta/*.lean, docs/DELTA.md。FiniteGeometry.lean / TaggedProjection.lean は共通レビュー。
検証済み: 交互 path involution/slot bit、実 path の計量対応補題、有限 word/profile/run generator と relational generation completeness、rank propagation の条件付き可視性。
受取: α/βの CertifiedCutExtraction/CertifiedSkeletonConstruction の具体 witness、ζの独立射影補題:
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
--   ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
--     Nonempty (CertifiedFiniteWitness F)
-- δからζ、かつδ自身の可視性に使用する event-free raw rewrite:
Delta.projectionProvenance {D : Three} {I : Incidence D}
    {F : Skeleton I} {B : FiniteBoundary F} {G : RetainedDiagram D}
    {O : Overlap G} (P : RetainedProvenance B G O)
    (K : Subfield ℝ) (h : Zeta.DirectionControl K G) :
    Nonempty (ProjectionProvenance P K h)
```
残存: 実有限分割・全残余弧matching、端点交換stabilizer分割、first-exit 4辺path を実等長写像で運ぶ。人工タグは同座標で同一視せず、真の直線通過点と保持角πを区別。実sector/角度和から pseudo-flat sign、角度charge・degree・trace bound、真の pass≤2、外周wordと owner、run と端点再利用、正rank可視性を導く。Cover/Pairing/Admissible/PositiveMetric を同じ図式から構成。ProfileInput, GeneratorPlan の各入力条件を実配置から証明し、ProfileInput.mem/GeneratorPlan.mem を使用。モデルmembershipだけを仮定しない。ζ向け raw projection は実raw分割・タグ・方向仮定から構成し、Events/FiniteClaim/CertifiedCoverage を前提にしない。第2巡完了: 上記二定理、正rank可視性を含む全 witness フィールド、真の row/sign/group/length の同定を証明する。必要なら署名の過不足を報告し統合時に修正。

## ε — 同一生成器の検査証明
所有: Epsilon.lean, Epsilon/*.lean, docs/EPSILON.md。SharedChecker.lean は共通管理。
検証済み: dualSound、整数需要検査、cover/pairing enumeration coverage、枝刈り/接続/ラベル/支持表検査の健全性、checkerSound、sample273 の kernel decide と finite claim。全294 canonical モデルの評価は未完。
受取: `sharedModels : List Model := Delta.generatedModels`、`Admissible`、`FiniteClaim`。δの幾何証明は不要。
```lean
sharedCheckerSound (table : Model → Epsilon.CertificateTable)
    (h : sharedCheck table = true) : FiniteClaim sharedModels Admissible
```
提供:
```lean
Epsilon.roundTwoTable : Model → Epsilon.CertificateTable
Epsilon.roundTwoChecked : sharedCheck Epsilon.roundTwoTable = true
Epsilon.roundTwoFiniteClaim : FiniteClaim sharedModels Admissible
```
残存: 未還元の generator 全モデルの証明書を検査。分割した by decide 等で kernel 評価し、全リストを被覆した証明を合成。canonical 294 を利用する場合は `FiniteClaimTransport checked sharedModels` の証明（すべての Admissible/metric/event の relabel invariance と完全 coverage）を提出し、checked の全モデル評価と合成して roundTwoFiniteClaim を得る。個数一致は証明にならない。外部C++/Pythonは候補データ作成のみ。配列の巨大リテラルにより heartbeat が不足したため、小定義分割や scoped maxRecDepth/maxHeartbeats を検討。第2巡完了: sharedModels の FiniteClaim の無条件カーネル証明、Auditへの登録。個別の成功例を全体成功としない。

## ζ — 円分体・位相・射影
所有: Zeta.lean, Zeta/*.lean, docs/ZETA.md。ProjectionAPI.lean / TaggedProjection.lean は共通管理。
検証済み: 実円分体の全実性と B∉K、√3∈K、K線形射影、det と affine/isometry transport、一般射影矛盾、位相の抽象式から有理性を導く補題。ProjectionAPI は δから import 可能（イベント部分の逆依存なし）。
受取: δの `Delta.projectionProvenance`（上記正確な署名、同じ P）、実 FiniteWitness の path/slot/metric と CertifiedFiniteWitness の provenance。εの全評価を待たず、Events を明示引数とする。
提供:
```lean
Zeta.certifiedPhaseData : CertifiedPhaseData
Zeta.certifiedProjectionData : CertifiedProjectionData
-- 正確な型は RoundTwo.lean:
-- CertifiedPhaseData = ∀ D I, IncidenceGeometry I →
--   ∀ F, Beta.SkeletonCertificate F → FiniteResidual F →
--   ∀ W : CertifiedFiniteWitness F, Events W.witness.pairing →
--     Nonempty (Zeta.ActualLeafPhases W.witness)
-- CertifiedProjectionData = ∀ D I, IncidenceGeometry I →
--   ∀ F, Beta.SkeletonCertificate F → FiniteResidual F →
--   ∀ (W : CertifiedFiniteWitness F) (A : Zeta.ActualLeafPhases W.witness),
--     Zeta.RationalPhase A.steps.delta →
--     (∀ a : ℕ, a < W.witness.model.groups → Zeta.RationalPhase (A.phase a)) →
--     ∃ h : Zeta.DirectionControl Zeta.realCyclotomic W.witness.diagram,
--       Nonempty (ProjectionProvenance W.provenance Zeta.realCyclotomic h)
certifiedEvent_of_bridges (phase : CertifiedPhaseData)
    (projection : CertifiedProjectionData) : CertifiedEventContradiction
```
残存: 実 leaf path の交互 transport と方向符号から位相式、Half/Anchor/Connected の実対応、有理位相から actual motion matrix と genuine pass の K方向、raw rewrite の構成を δから証明引数として受ける。δの event-free projection を Events に依存させない。第2巡完了: 二証明（projectionProvenance は明示引数可）を供給し、CertifiedEventContradiction に合成できること。

## η — 上界完成、再配置候補
所有: Eta.lean, Eta/*.lean, docs/ETA.md。実装の blob を保存し変更不要。
提供済み: `Eta.upper : UpperBound`（無条件、標準公理のみ）。受取: なし。
第2巡の再配置推奨: αの SmallScaleRigidity（面積・半境界重み）を独立担当として分離し αは二切断/局所位相に集中。署名 `Eta.smallScaleRigidity : SmallScaleRigidity`。面積が別担当で終わった場合の第二候補は δの event-free projectionProvenance の raw incidence rewrite 部分。担当の再配置はユーザーの選択に委ねる。完了条件: 選んだ定理を他担当と重複なく証明し、元の Eta.upper を破壊しない。

## 統合条件

`assemble_v2` の cut, skeleton, core, circle, terminal, coverage, claim, algebra を実証明で供給する。SmallExclusion と UpperBound は引数不要。ArbitraryScaleMinimumFour は別途 SmallScaleRigidity を渡す。全てのフィールド・引数のうち未構成のものを担当報告に列挙。共通型を強化しただけで証明済みとしない。CI のソース禁止語・固定依存・全 import 済み第一者宣言の推移的監査を通す。未インポート候補モジュールは明記。元7枝は履歴保存し、第2巡の作業枝は本統合の検証済み固定SHAから新たに作る（例: -r2-alpha）。既存7枝の強制更新は行わない。
