# FAST-CI — 曲線版デュードニー Lean v6 の高速反復検証

## 固定基盤・実装

- 共通基盤: `3ddf1c523f5dfb93fac3f038b72909775ff32b9e`（[完全検証 CI 47786159983](https://github.com/tara-sooo/math/actions/runs/47786159983)、7,522 宣言の公理監査、940 宣言の列挙非依存性監査）。
- 専用作業ブランチ: `research/dudeney-curved-formalization-fast-ci`。数学ソース、既存7担当ブランチ、既存共通CI、定理の型、依存ピン、警告設定、監査基準を変更しない。
- Lean v4.32.2 / Mathlib `905b95818eb32af7874a58b427f50c1711a5e96c` / Schoenflies `05a43d29cde026618777db3d4e4316204ccca237`。その他依存も既存 lake-manifest.json の全 revision を保持。
- 固定 producer 実装: `68575dc6359f35e7f031db9ad73f2648de05b7e8`。
- 固定 consumer 実装: `23893a901b1909da79b9adfc3307225732ea1ffb`。後述の4ファイルだけを導入する。検証用設定・seed生成用workflow・実験用workflowを各担当へ移植する必要はない。

## キャッシュ設計と安全性

δの既存 v6 workflow は `.lake/build` と Schoenflies のビルド結果を固定 v6 SHA・OS・arch で識別して restore/save する。この方式は同一ブランチでは有効だが、通常 push の兄弟ブランチ間では共有されない。[GitHub公式のキャッシュ参照制約](https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching#restrictions-for-accessing-a-cache) に従い、共通部分は [workflow artifact](https://docs.github.com/en/actions/tutorials/store-and-share-data#downloading-artifacts-during-a-workflow-run) を使用する。

実測した同一キーのスコープ実験: [producer 保存 47817715527](https://github.com/tara-sooo/math/actions/runs/47817715527)、[βコピー上の参照 47817887280](https://github.com/tara-sooo/math/actions/runs/47817887280)。両者とも成功。完全に同じ `dudeney-scope-68575dc6359f35e7f031db9ad73f2648de05b7e8-Linux-X64` で producer は Cache saved、兄弟ブランチは Cache not found / FAST_CI_SIBLING_CACHE_MISS。既存担当のブランチに変更はない。

### Seed producer

`.github/workflows/dudeney-fast-ci-seed.yml` → `scripts/fast-ci/seed.sh`。
固定 v6 の祖先関係・ソース差分・依存ピン・スナップショット・禁止事項を検査。Mathlib公式キャッシュ取得、RoundSixビルド、列挙非依存依存関係監査、従来の `scripts/check.sh` による全体ビルドと推移的公理監査を実施。成功後だけ Elan/Lean と `.lake`（固定依存の checkout・ビルド・第一者ビルド）を単一 zstd tar に保存する。GitHub artifact 名は `dudeney-fast-ci-v1`、保持期限30日。git clone の認証情報を保存しない（checkout persist-credentials: false、固定依存は公開URL）。公開repoのartifactに秘密・認証情報を入れない。

### Consumer

`.github/workflows/dudeney-fast-ci.yml` → `scripts/fast-ci/restore.sh` と `verify.py`。通常pushで起動でき、コネクタに workflow_dispatch 機能がなくても使える。contents:read / actions:read の GITHUB_TOKEN で `gh api` / `gh run download` を使用し、指定された producer run のブランチ・workflow名・正確なコミット・成功結論を検査する。archive 内の identity（schema、共通基盤 SHA、Lean toolchain 文字列、OS、arch、runner image、lean-toolchain/lakefile.toml/lake-manifest.json の SHA-256）が完全一致するときだけ展開結果を利用する。固定依存 revision と従来の禁止事項、監査スクリプトの同一性を検査する。実際の Lean バージョンも検査。失敗・期限切れ・不一致・キャッシュミスは `require_seed: false` で通常の依存取得へフォールバック。新しい hosted runner 内の一時ファイルだけを除去する。失敗した担当ビルドを共有artifactに保存しない。

基盤と比較した全変更・削除 Lean ファイルをログに列挙し、対応する既存 .olean/.ilean/.trace 等を明示的に削除する。対象モジュールは `lake build +Module` でビルドし、Lake がすべての必要な import と依存トレースを確認する。対象に含まれない変更を含めたリポジトリ全体の正しさは高速CIの成功だけでは保証されない。プローブは runner 内で衝突しない一時ライブラリモジュールにコピーし、同じ Lake 設定でビルドして片付ける。直接の lean に古い olean を渡す方式や警告の無効化はしない。禁止事項検査も通常どおり実行する。プローブは #check/#print、型エラー、未解決ゴールの出力を得るために使い、正式証明には組み込まない。

## 担当への導入手順

検証が成功した固定 consumer を使用する。各担当の現在のHEADから作業し、共通基盤へリセット、他担当の変更を上書き、またはこの作業ブランチ全体をmergeしない。以下の4ファイルだけをコピーする（ローカルgitが利用できる場合）:

```bash
git fetch origin research/dudeney-curved-formalization-fast-ci
git restore --source=23893a901b1909da79b9adfc3307225732ea1ffb -- \
  .github/workflows/dudeney-fast-ci.yml \
  research/dudeney-curved/formalization/scripts/fast-ci/common.sh \
  research/dudeney-curved/formalization/scripts/fast-ci/restore.sh \
  research/dudeney-curved/formalization/scripts/fast-ci/verify.py
```

GitHubコネクタの場合は固定SHAから上記4ファイルを取得し、現在の担当HEADのtreeを基に同一blobを追加して、次の設定とともに1コミットでpushする（expected_shaを指定する非force更新）。push後に exact commit の workflow runs を取得し、jobs → job logs を取得する。コネクタから手動dispatchが不要な構成。実際の検証結果が未確定の段階では導入を完了扱いしない。

プロジェクト直下 `fast-ci-request.json` の例:

```json
{
  "mode": "fast",
  "seed_run": 47816458916,
  "seed_commit": "68575dc6359f35e7f031db9ad73f2648de05b7e8",
  "require_seed": false,
  "targets": ["CurvedDudeney.Delta.EnumerationFree.HolonomyReduction"],
  "probes": [],
  "self_test": false
}
```

- `targets` に任意の現存モジュールを複数指定可能。省略・空配列の場合は基盤からの変更全モジュール、変更がなければ RoundSix。反復中は作業対象を明示し、他の変更すべてを再ビルドしない。依存モジュールは Lake が再検証する。追加・削除・改名も基盤との差分として処理する。
- 小さな検証コードは `fast-ci-probes/TypeProbe.lean` などに置き、`probes` 配列に相対パスを追加する。通常の import・#check・#print・example を記述できる。ログに元ファイルと一時モジュールの対応が出る。未解決ゴールや意図的エラーのあるファイルは、成果確定前に修正または削除する。
- `require_seed: false` は通常運用。true はキャッシュヒットを必須とする実験用（producer の完了を最大90回20秒間隔で確認するため、計測では待ち時間を除外する）。
- 基盤を変更する場合、v7の統合・完全検証後に seed を作成し直す。新しい producer run ID・commit・identityを使う。古い基盤とは混ぜない。30日後の失効時は新しい seed を生成して設定更新、または cold fallback。新しい基盤を適用する際は common.sh/verify.py の BASE、seed.sh の固定検査、restore.sh の producer branch/Lean version と workflow の対象パスを更新する。他プロジェクトは同じ producer/consumer 分離・identity・Lake検証・監査保持方式を利用する。

各担当の現行workflowと対象例（作業中の成果に合わせて変更可能）:

| 担当 | 高速CIの対象例（CurvedDudeney. 以下） | 既存の完全検証workflow |
|---|---|---|
| α | Alpha.PositiveSector | dudeney-curved-v6-alpha.yml |
| β | Beta.EnumerationFree | dudeney-curved-v6-beta.yml |
| γ | Gamma.EnumerationFree.ActualRigidity, TerminalPairing | dudeney-curved-formalization-v6-gamma.yml |
| δ | Delta.EnumerationFree.HolonomyReduction | dudeney-curved-v6-delta.yml |
| ε | Epsilon.EnumerationFree.Providers（または実際に修正した SidePaths 等） | dudeney-curved-formalization-v6-epsilon.yml |
| ζ | Zeta.EnumerationFree.LengthBudget | dudeney-curved-v6-zeta.yml |
| η | Eta.EnumerationFree.MaximalSegments | dudeney-curved-eta-v6.yml |

## 完全検証の分離

高速CIは開発用。成果確定時には従来の担当別workflowを**残したまま実行し、全監査を通過**する。既存CIの自動起動を開発pushから分離する場合、担当自身がそのworkflowの on.push.paths だけを変更し、プロジェクト直下 `full-ci-request.json`（内容は例: {"reason":"release", "revision":1}）への変更でも起動するよう設定する。Leanソース・scripts の全変更で毎回 full を起動する必要はないが、ピン関連ファイルや当該workflowの変更は引き続き full を起動する。workflow_dispatch と各担当の元の build/audit/check steps、branch条件、監査基準を保持する。成果確定時は最新の成果と full-ci-request.json を同じコミットに含めるか、その直後の同一ソースコミットに push する。正確な成果SHAに対する成功を確認する。移行直後は両workflowを起動して比較してもよい。

`fast-ci-request.json` の `mode: "full"` は追加の独立 cold 完全検証モード。基盤artifactを使わず、全変更モジュールを追加対象としてビルドし、従来の check.sh、AuditEnumerationFree.lean、変更モジュールもimportした拡張 Audit.lean を実行する。require_seed は false にする。これは担当固有の provider / dependency audit を置き換えない。共通統合時には従来の専用全体workflow（互換性/benchmark/各担当監査/全体監査）を実施する。

## 検証記録

すべての時間はログの `FAST_CI_TIME <phase> seconds=<n> exit=<code>`。対象・変更・削除した生成物・ビルドされた第一者モジュールは FAST_CI_TARGETS / FAST_CI_CHANGED / FAST_CI_INVALIDATE / FAST_CI_BUILT、診断は FAST_CI_DIAGNOSTICS と通常のLeanログ。GitHub Job Summary にも時間を出力する。seed_wait は初回共有artifact完成待ちであり通常のwarm時間から除外する。初回 cold_dependencies + cold_target と warm (restore_seed - seed_wait) + target を比較する。

| 実験 | 正確な run | 現時点 |
|---|---|---|
| cold seed・全体検証 | [47816458916](https://github.com/tara-sooo/math/actions/runs/47816458916) | 成功: 依存取得91秒、RoundSix 368秒、依存監査24秒、全体ビルドと公理監査216秒、archive生成36秒、upload約28秒 |
| warm RoundSix・型エラー/修正/増分 | [47817522634](https://github.com/tara-sooo/math/actions/runs/47817522634) | 実行中 |
| βの既存モジュール変更・型情報プローブ | [47817572004](https://github.com/tara-sooo/math/actions/runs/47817572004) | 実行中 |
| δの追加モジュール・型情報プローブ | [47817589541](https://github.com/tara-sooo/math/actions/runs/47817589541) | 実行中 |
| seed miss fallback | [47818000927](https://github.com/tara-sooo/math/actions/runs/47818000927) | 成功: seed miss、依存取得97秒、Statement 7.201秒、policy/pins成功 |

βとδは担当の成功済みコミット（β 6195f2080578c874a14c831eee29dd1594d4507e、δ 30bac90c0c3a06ef2ed9f1d7e5a87b1945e57ca8）を親にした別ブランチ fast-ci-test-beta/delta で、元の担当の数学ソースを変更せず試す。fallback は固定v6からの別ブランチ。共通ブランチと7担当ブランチには push していない。cold seed の全検証と fallback は成功。warm RoundSix、β・δのartifact再利用・型エラー検出はCI実行中。完了判定は実際のrunログに基づいて更新する。

### Seed 実測と artifact の正確な識別

- producer 68575dc6359f35e7f031db9ad73f2648de05b7e8, run 47816458916 / job 146619767238: success。V6_ROLE_SNAPSHOTS_OK、ENUMERATION_FREE_DEPENDENCY_AUDIT_OK 940、FIRST_PARTY_AXIOM_AUDIT_OK 7522、policy checks passed。cold deps + RoundSix = **459秒**。
- artifact ID **16057824341**, name dudeney-fast-ci-v1, 3,370,258,154 bytes; expires 2027-01-06 21:17 JST。zip digest sha256:3e00d134185db7128748a5a9509ca8ffae60418097805864bc4b8c937937fed4; tar.zst digest fdcee1c5ee622889eb81587684f155e0d27cb4d285eda556776f09d01b87f2b3。APIでartifactのrun ID・head SHA・未失効を確認。
- identity: Linux / x86_64 / ubuntu26 / leanprover/lean4:v4.32.2 / pinned manifest SHA-256 ef7238d28bf45b4658edd9f460dd939d51dd2f4899994e6a553f6191712fec91 / lakefile SHA-256 f42033b18f7b03dfcff02e248561b916cbd8ae70899b0257a043ab91bd1634e1 / toolchain SHA-256 2bdc48adfa58d0017e538a0ad117c5d73d35deec879978f909406a80c8037273。

