# 曲線切断版Dudeney — 7担当共通基盤

証明参照: [圧縮第3巡](https://github.com/tara-sooo/math/tree/86e9ef98c57c541a31e3ab1f96f4de5295a3340d/research/dudeney-curved/proof-compression/round-03) と同じcommitの第2巡 §§1–2, 2.3, 3–8。監査済み [Statement](https://github.com/tara-sooo/math/blob/a9e560aeba72893dd021eaf1afd3978f69ba3ec5/research/dudeney-curved/statement-audit/Statement.lean) はコピー（blob 43f51a3a015e46725f7eb3f82d172f9cec7facf8）。上流 [Schoenflies](https://github.com/alonamaloh/schoenflies-lean/tree/05a43d29cde026618777db3d4e4316204ccca237) のLean v4.32.2、Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c および同manifestの全推移依存を固定。旧v4.19の多角形定理は不要。

この段階では証明義務をPropと明示引数に残す。基盤のビルド成功は問題の証明成功を意味しない。最終定理は引数なし MinimumFour（別途 ArbitraryScaleMinimumFour）。共通型は初期版であり、とくに actual-support/phase/diagram の強化が必要。弱いレコードの存在だけを本証明として用いない。

## Build
このディレクトリで elan が利用できる環境にて:
```sh
lake exe cache get
bash scripts/check.sh
```
manifestを削除したり lake update で暗黙に更新しない。CIは当該枝および担当枝のみ。Mathlib cacheは高速化であり、最終公開時には同じ固定ソースからの再構築も行う。ソース禁止語チェックと #print axioms の許可リスト検査は別々に実施。新たな公開定理、特に計算証明と最終定理を Audit.lean とスクリプトの必須リストに追加する。Audit.lean は Lean.collectAxioms でCurvedDudeneyのimport済み全宣言をモジュール索引で抽出して推移監査し、上流の代表定理を別途監査する。上流 Comparator の challenge は import しない。

## 所有権
Statement.lean / Geometry.lean / Dynamics.lean / Finite.lean / Contracts.lean は共通管理。各担当は同一基盤commitから research/dudeney-curved-formalization-{alpha,beta,gamma,delta,epsilon,zeta,eta} を分岐し、対応する CurvedDudeney/Alpha.lean 等（または同名ディレクトリ）と docs の担当ファイルを所有する。共通変更は差分と依存先の承認を付けて統合担当へ。各自は他担当の未証明定理を新規公理として宣言せず、Propの証明引数を受ける。互いの枝の変更を勝手に取り込まない。

依存: Statement → Geometry → Dynamics → Finite → Contracts。役割実装は共通型をimportし、他担当の証明なしに自身の定理を明示引数付きで構築する。α→β→γ（無限枝）、α/β→δ→ε→ζ（有限枝）。ζの場・射影補題はδの正rank可視性にも使用、循環を避けるためEventsを前提にしない一般K方向補題を先行提供。ηは独立。最終組立は Contracts.assemble / assemble_arbitrary に実際の各証明を渡す。

## インターフェース変更の基準
実配置の集合と isometry から離れた任意の witness を選択してはならない。Incidence.marks, Skeleton.residual, MaterialGraph, RetainedDiagram は現時点で carrier・タグ等を共有するデータ骨格であり、有限性・最大性・閉包・実対応・最小分割等の仕様は担当が証明フィールド又は述語として強化する。Beta.RankReduction は RecurrentCore の実ray・連結・rank・二色被覆・dense visits を保持する。Gamma.infinite はこの型から円弧性と終端矛盾を接続する。Delta.Coverage は FiniteWitness の同一 model/cover/pairing/diagram を保持し、Zeta.finite が有限検査と代数矛盾を接続する。FiniteWitness は Overlap / EdgePath により両slotが同一実pathで運ばれること、siteTag・実長と正規化metricを保持する。実局所分割・方向符号・raw determinant 等の証明フィールドは引き続き強化が必要。RawFinite.lean は PortWord/RunSpec/RawCover/RawPairing/TernaryDual と小型のカーネル評価テストを供給し、本列挙はεが実装する。具体的な責任範囲は docs/ROLES.md。

## 統合手順
1. 固定基盤をcheckoutし担当ファイル単独と lake build を成功させる。
2. 担当の証明・定義・未完了Prop・参照節・実ビルド結果・公理リストをコミット。明示仮定の一覧を提出。
3. 共通型の変更を最初に統合し、各担当をrebase/merge（他研究枝は変更しない）。ζの一般場補題→α/β→δ/ε→ζ phase→γ→η の順で依存を解消。
4. すべての実装仮定を discharge。最終 MinimumFour を引数なしで宣言し #print axioms、計算部の評価証明と網羅性も監査。必要なら maxRecDepth / maxHeartbeats を対象定理にのみ設定し、カーネルの計算を実行する。外部 checker の exit code や native 評価をLean証明と同一視しない。
