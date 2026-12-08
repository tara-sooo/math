# FAST-CI — 曲線版デュードニー Lean v6 の高速反復検証

## 2026-12-08: main 共有環境キャッシュ（v3、導入手順はこちらを優先）

デフォルトブランチが `main` であることをリポジトリAPIから確認し、固定環境のキャッシュを担当ごとに保存する旧案を変更した。mainに追加したのは [共有環境producer workflow](https://github.com/tara-sooo/math/blob/10c4e7ac86a561cc9d2b330f5eb8f54b86959979/.github/workflows/dudeney-fast-ci-shared-env.yml) 1ファイルのみ（commit `10c4e7ac86a561cc9d2b330f5eb8f54b86959979`）。数学ソースや他workflow、7担当の実作業branchは変更していない。

### 共有producer・実repo使用量

[main producer run 47993478516/job 147231066450](https://github.com/tara-sooo/math/actions/runs/47993478516/job/147231066450) **成功**。checkout は検証済み固定v2 consumer `8e0f8c2a5fbec8cf6d2db97bc640bc5eb263ddf9`、固定v6・Lean・依存pin・identityを確認。小型coreと公式キャッシュを復元、RoundSixビルド成功・policy成功後、Schoenflies build（core側で保存済み）を除いて固定環境を1回だけ保存した。

- cache ID **11755917769**、ref `refs/heads/main`、圧縮容量 **2,718,031,253 bytes**。
- key `dudeney-env-shared-v4-877389a5f282dee5c8b5c8da173c85088a800f0e63a471cec658597b7c46192f`。base/Lean/manifest/lakefile/toolchain hash/OS/arch/imageのidentityを用い、担当branch名を入れない。全担当consumerは同一キーでrestoreのみを行う。担当固有の約100MBの成功増分coreは以前と同様にbranch別に保存する。
- 実リポジトリの使用量API: 保存前17件、10,880,645,386 bytes。上限APIはHTTP 402（支払い方法の登録が必要）を返した。従って設定上限の値は未取得。保存直後のusage APIは同じ集計値を返したが、個別cache一覧では上記新しいmain cache ID、ref、bytesを確認した。課金・設定変更やcacheの削除は実施していない。
- 旧担当別の大容量環境cache 2,754,514,488 bytes × 7 = 19,281,601,416 bytesという見積りは、新構成では固定環境について2,718,031,253 bytesのみになる。増分coreを各担当1世代ずつ約100MB保存する場合は合計約3.42GB（他プロジェクトcache、古い世代等を除く）。実際のrepo全体使用量とは区別する。

### 別branchの実測

新consumer固定commit **`db03e41d06a97000e64062da5ab8833b0ad149f3`**。env_cache=trueを標準とし、明示falseも尊重。consumer側には固定環境save stepが存在しない。main cacheが消失したら小型core＋浅い固定revision checkout＋Mathlib公式cacheでフォールバックする。独自共有coreのID、pin、変更/削除/改名無効化、失敗時の保存防止、監査のコードはv2のまま。

[初回cache miss 47993612008](https://github.com/tara-sooo/math/actions/runs/47993612008) はexact consumer commitで成功。main cache発行前のmissを確認、公式取得77秒、compact_restore89秒、RoundSix 3.788秒（0再build）、cache restoreを含むwall 94秒。担当内coreのみ保存。

以下4実行は実際の通常pushの異なるrefで、`require_shared_env: true` を設定。すべてexact keyの `SHARED_ENV_CACHE_HIT=true`、identity/pins/policy成功、`FAST_CI_ENV_CACHE_HIT`、`FAST_CI_OK`。同じ2,718,031,253Bのmain cacheを復元しており、branchごとの大容量cacheは作成していない。

| 対象/run | main cache action時間（概算秒） | 内部復元 / 対象build（秒） | cache取得から検証完了まで | job全体 | 受信カウンタbytes |
|---|---:|---:|---:|---:|---:|
| β反復 [47993850636](https://github.com/tara-sooo/math/actions/runs/47993850636) | 76 | 13 / 6.767 | 106秒（probe 6.849込） | 118秒 | 5,779,940,026 |
| δ反復 [47993868141](https://github.com/tara-sooo/math/actions/runs/47993868141) | 52 | 12 / 5.128 | 77秒（probe 5.799込） | 88秒 | 2,924,870,677 |
| RoundSix反復 [47993884695](https://github.com/tara-sooo/math/actions/runs/47993884695) | 71 | 12 / 5.808 | 92秒 | 103秒 | 5,779,437,026 |
| RoundSix初回 [47994027724](https://github.com/tara-sooo/math/actions/runs/47994027724) | 71 | 15 / 5.635 | 約92秒（self_test除外）、112秒（self_test込） | 115秒 | 5,781,884,644 |

いずれも対象の共通/担当既存モジュール再ビルド0。初回RoundSixはbranch増分cacheを使用せず98.6MB core artifactを取得し、正常例7.066秒成功、型エラー6.619秒exit1、修正6.559秒成功、FAST_CI_NEGATIVE_AND_INCREMENTAL_OK。β・δは以前の成功済み担当スナップショットを親にした検証branchで型情報probeも成功。実作業branchには書き込んでいない。

同一RoundSixのwall timeはmain共有方式92秒前後の2回、v2の浅い取得＋公式方式80.568～100.194秒の3回。共有方式が常に短いという結果ではない。環境復元の内部処理12～15秒だけではなく大容量cacheの転送を含めると同程度であるが、固定依存の再取得・再構築の回避と7担当の固定環境の重複保存防止を実現したため、main共有cache優先・v2 fallbackを標準とする。

### 完全検証追加結果

前回進行中だったv2独立full [47988630744/job 147215141553](https://github.com/tara-sooo/math/actions/runs/47988630744/job/147215141553) は **成功**。固定依存cold 106秒、RoundSix 409.831秒、従来full 252.635秒、列挙非依存監査30.293秒、拡張公理監査4.720秒。FIRST_PARTY_AXIOM_AUDIT_OK: 7522（従来/拡張）、ENUMERATION_FREE_DEPENDENCY_AUDIT_OK: 940、policy checks passed、FAST_CI_OK。v3はworkflowのfast時の環境cache選択と保存のみ変更し、full時にはcache restoreせず同じ検証コードを実行する。既存の担当別full workflowも変更しない。

### 7担当への導入（v3）

以下のv2の8ファイルを **`db03e41d06a97000e64062da5ab8833b0ad149f3`** から各自の現HEADへ取得する。すでにv2導入済みならworkflowだけ更新する。設定は従来v2のJSONから `env_cache: true`、`incremental: true`、`strategy: "shallow"`、`require_seed: false`、`require_shared_env: false` を使用する。最後の設定は実験用のhit強制を無効にしてfallbackを許可する。main上のproducerはすでに導入・成功済みであり、担当branchへコピーしない。共有cacheが消失した場合にはmain producerの手動再実行（workflow_dispatch）またはproducer workflowへの最小の更新pushで再生成できる。基盤・ピンの変更時は新しい固定producer checkoutとidentityを設定する。既存の完全CIおよび数学成果をそのまま維持する。

### 以下はv2の履歴・復旧用記録


## 2026-12-08: 小型化・環境復元の高速化（v2）

本節はv2の履歴であり、現行導入は上記v3を使用する。後半のv1記録は復旧・比較用。v1 consumer `23893a901b1909da79b9adfc3307225732ea1ffb`、報告 `a401f49e6f92c9775c9c4f6e181df4c211bda758` は履歴に保存済み。固定v6 `3ddf1c523f5dfb93fac3f038b72909775ff32b9e`、Lean、依存ピン、警告設定、数学ソース、監査基準を不変とする。

### 旧artifactの実測調査

[分割producer run 47987335653/job 147210876604](https://github.com/tara-sooo/math/actions/runs/47987335653/job/147210876604)、commit `c12057fd0f6d88064cbbcd94354ec518ce69ada0` 成功。v1の成功run 47816458916 / artifact 16057824341 を取得し、既知tar SHA-256・identityを照合、展開して非重複の通常ファイルの論理byte数を集計（symlinkはたどらない）。単位は十進byte、圧縮後容量とは別。旧tarを再取得した時間34秒、展開27秒。

| 区分 | ソース | 生成物・バイナリ | Git metadata | その他 |
|---|---:|---:|---:|---:|
| Lean toolchain | 28,357,117 | 2,901,503,019 | 0 | 0 |
| Elan | 0 | 130,398,051 | 0 | 0 |
| Mathlib | 99,199,774 | 6,510,650,688 | 555,662,524 | 1,488,685 |
| その他8依存 | 2,674,336 | 329,692,067 | 44,843,793 | 9,988,176 |
| Schoenflies | 3,974,174 | 305,653,936 | 2,467,582 | 309,488 |
| 第一者 | 0 | 940,572,570 | 0 | 0 |
| その他 | 0 | 0 | 0 | 1,424,620 |

総計11,868,860,600 bytes。Mathlib生成物の内訳には .olean 1,819,127,416、.private 3,541,766,256、.ilean 280,623,568、.c 416,916,437、.ir 227,664,192、.server 100,991,832 bytes。第一者 .json 837,253,497、.olean 92,008,200、.ilean 5,537,214、.c 5,241,855 bytes、Schoenflies .json 197,885,729、.olean 97,843,856、.ilean 8,778,390 bytes。Lakeのトレース等を省略して古い証明を使用することはしない。

| artifact | ID | ZIP bytes | 内部tar.zst bytes |
|---|---:|---:|---:|
| v1 一括 | 16057824341 | 3,370,258,154 | — |
| v2 core（第一者 .lake/build + Schoenflies .lake/build） | 16135536755 | 98,622,372 | 98,622,234 |
| v2 toolchain | 16135393384 | 736,622,947 | 736,622,799 |
| v2 deps（固定依存のcheckout・生成物、Schoenflies buildを除外） | 16134638731 | 2,534,478,050 | 2,534,477,912 |

coreは独自共有artifactを97.07%削減、約34.17分の1。2027-01-07 13:34 JST頃まで保持。core tar SHA-256 `62ac3d0da8a0d0f380f8717d5e19ca33856ddf342102dc1e7cacf9863fcf469a`、deps `f3de1d3a890afe801ea196f03af07d3c60cd00ef356a56ed1bd697a833e29fbd`、toolchain `5717e22e9c56411dc5668844ab471064c06bec9ebec90cfc5334355e52904d72`。producerは検証済みv1成果の再包装であり、数学の再ビルドを省略する代わりに由来の成功run・tar digest・identityを確認する。公開された個別run/commit/identityの一致をconsumerでも検査する。

### 同一RoundSix・同一固定v6の性能比較

すべてLinux x86_64 ubuntu-latest。前回とのrunner・ネットワークの変動を区別するため、v1も今回再実行した。時間は秒。parallel処理の各時間を足し合わせず実測の復元wall time + targetを使用。GitHub job全体（セットアップ、checkout、self_test/保存を含む）は別計測。ネットワークの `FAST_CI_NET_RX_BYTES` はrunnerの非loopbackインターフェースの受信カウンタ合計であり、仮想インターフェースによる重複・プロトコル負荷を含み得る。ZIP/キャッシュサイズは実payloadの別指標。公式キャッシュのローカル保存サイズ439,159,718 bytes（転送総量ではない）。

| 方式 / run | 独自artifact DL / 展開 | Lean・依存取得 | 復元 + target | job全体 | 受信カウンタ bytes |
|---|---|---:|---:|---:|---:|
| v1 前回 [47817522634](https://github.com/tara-sooo/math/actions/runs/47817522634) | 203 / 76 | 復元に含む | 284 + 4.955 = 288.955 | 初回seed待ち別 | 未計測 |
| v1 今回 [47987335508](https://github.com/tara-sooo/math/actions/runs/47987335508) | 217 / 30 | 復元に含む | 253 + 5.496 = 258.496 | 292 | 未計測 |
| 公式+core [47987627343](https://github.com/tara-sooo/math/actions/runs/47987627343) | 4 / 1 | 121 | 134 + 3.899 = 137.899 | 166（self_test込） | 3,477,634,040 |
| 公式+core 再試行 [47987726667](https://github.com/tara-sooo/math/actions/runs/47987726667) | 3 / 1 | 94 | 106 + 3.161 = 109.161 | 114 | 3,509,008,476 |
| 分割artifact [47987686891](https://github.com/tara-sooo/math/actions/runs/47987686891) | core 4/1、toolchain 18/11、deps 118/38（並行） | — | 162 + 5.095 = 167.095 | 172 | 6,909,453,734 |
| 対象Mathlib root限定 [47987709865](https://github.com/tara-sooo/math/actions/runs/47987709865) | 3 / 1 | 93 | 103 + 3.308 = 106.308 | 111 | 3,506,541,934 |
| 浅い固定rev取得+公式+core [47988203278](https://github.com/tara-sooo/math/actions/runs/47988203278) | 5 / 1 | 84（Lean 20、浅いgit 9並行、公式64） | 96 + 4.194 = 100.194 | 129（self_test込） | 2,360,091,146 |
| 同方式 再試行 [47988243499](https://github.com/tara-sooo/math/actions/runs/47988243499) | 7 / 6 | 66（Lean16、浅いgit7並行、公式50） | 77 + 3.568 = 80.568 | 84 | 1,192,568,077 |

対象依存限定は `Statement.lean` が `import Mathlib` を含むためRoundSixではMathlib全体が根となる。固定ソース・importを変更しない。公式方式では全8,639対象を取得する。浅い取得はmanifestの全10パッケージについて、既存のURL・40桁のrevをそのまま `git fetch --depth=1 --no-tags origin REV` しcheckout、HEAD一致を確認。並列取得と公式キャッシュを使い、フル履歴を転送しない。新しい依存revや不安全なcache scopeを使わない。

**標準方式: strategy=shallow、incremental=true、env_cache=false。** 80.568–100.194秒の3回成功（最終候補97.507秒）、前回288.955秒比2.88–3.59倍（65.3–72.1%短縮）。今回の同対象v1再測定258.496秒比2.58–3.21倍。120秒目標を達成したが60秒は未達。大容量環境cacheは1回だけでは最速に見えても、次の反復で変動し、7担当分の保管量が大きいので標準にしない。

### 反復検証・担当間共有

同一branchでの小型増分cacheを導入。保存キーは固定base/Lean/pins/OS/arch/imageのidentityハッシュ、branch名、成功commit SHA。復元時はbranch ref一致・祖先commit・identityと各LeanソースのSHA-256 manifestを確認。前回キャッシュのソース状態と現在の差分から変更・削除・改名（元名と新名）を無効化し、Lakeが依存トレースを検査する。失敗時にはsaveしない。兄弟branch間は共有core artifactを取得し、担当別のcacheは共有しない。

| 実験 | run | 復元 / target（秒） | 結果 |
|---|---|---:|---|
| β初回 | [47987785001](https://github.com/tara-sooo/math/actions/runs/47987785001) | 120 / 10.901 | 既存変更1モジュールのみ、probe 6.267、99,088,179B cache保存 |
| δ初回 | [47987799423](https://github.com/tara-sooo/math/actions/runs/47987799423) | 112 / 23.227 | 追加5モジュールのみ、probe 6.525、100,409,083B cache保存 |
| β shallow反復 | [47988648066](https://github.com/tara-sooo/math/actions/runs/47988648066) | 76 / 3.466 | 以前の成功cache再利用、再ビルド0、probe 5.725 |
| δ shallow反復 | [47988662361](https://github.com/tara-sooo/math/actions/runs/47988662361) | 92 / 3.549 | 以前の成功cache再利用、再ビルド0、probe 6.626 |
| synthetic初回 | [47987742251](https://github.com/tara-sooo/math/actions/runs/47987742251) | 101 / 8.626 | 新規1モジュール、cache保存 |
| 型エラー | [47988063424](https://github.com/tara-sooo/math/actions/runs/47988063424) | 102 / 8.515 | **期待した失敗**、以前のcache hit、Type mismatch、exit1、save skipped |
| 修正後 | [47988372843](https://github.com/tara-sooo/math/actions/runs/47988372843) | 104 / 8.406 | 成功、失敗前の成功cacheから1モジュール再ビルド |
| 改名・削除 | [47988741048](https://github.com/tara-sooo/math/actions/runs/47988741048) | 105 / 8.353 | 成功、旧名の8生成ファイル削除、新名のみbuild |
| cache miss 初回 | [47988274314](https://github.com/tara-sooo/math/actions/runs/47988274314) | 184 / 7.408 | 成功、Statementのみ。初回依存取得後に再取得していたため修正 |
| cache miss 改善後 | [47989103750](https://github.com/tara-sooo/math/actions/runs/47989103750) | 70 / 8.091 | 成功、FAST_CI_REUSE_DEPENDENCIES_ON_MISS、依存再取得なし、Statementのみ |

β・δの実験はそれぞれ旧成功済み担当スナップショット（FAST-CI v1記録参照）を親とする専用コピー上。7担当の実作業branch・数学ソース不変。β/δ初回は同じcore artifactを利用し、反復は担当ごとのcacheを利用した。

### 任意の大容量依存環境cache

`env_cache: true` は任意。固定identity・branch名でElanと依存checkout/成果物を保存。成功時のみ保存、復元後にLean version・ピン・policy確認。core増分cacheは別。標準にしない理由は7担当の合計容量と再現性。

- [初回 47988259108](https://github.com/tara-sooo/math/actions/runs/47988259108): 65秒復元 + 8.348秒新規module。両cache保存成功。
- [反復 47988558983](https://github.com/tara-sooo/math/actions/runs/47988558983): fixed environment 2,754,514,488 bytes、core cache 99,029,031 bytes、両hit。復元actionを含む検証wall 69秒（内部復元14秒、変更1モジュール9.454秒）。job全体約78秒、受信カウンタ5,853,387,508 bytes。
- [同対象RoundSix再試行 47988903896](https://github.com/tara-sooo/math/actions/runs/47988903896): 両hit、内部復元15秒 + target5.494秒、再ビルド0、ただしcache restoreを含むwall 99秒、受信カウンタ5,857,642,186 bytes。内部15秒だけを全体時間と混同しない。
- 大容量cacheを7担当が独立保存すると環境cacheだけで19.28GB相当（7×実測2.75GB）。実repo cache quota・eviction状況に応じて任意利用。cacheが利用できない場合は通常の取得に戻る。

### 独立した完全検証

v1の未実施だったmode: full consumer を [47987389769](https://github.com/tara-sooo/math/actions/runs/47987389769) で起動。v2 consumerの同経路を [47988630744](https://github.com/tara-sooo/math/actions/runs/47988630744) でも起動。v1独立full runは **成功** (job 147211053732、head 5e3256bf41da901fd28f6d92c118242d49cb27aa)。cold依存102秒、RoundSix 477.134秒、全体build+既存公理監査259.747秒、列挙非依存監査34.899秒、拡張公理監査5.639秒。FIRST_PARTY_AXIOM_AUDIT_OK: 7522（従来・拡張の両方）、ENUMERATION_FREE_DEPENDENCY_AUDIT_OK: 940、policy checks passed、FAST_CI_OK。job全体890秒。v2独立full runはcold復元成功後、全build・監査を実行中。mode fullは小型artifact/担当内cacheを使用せず、既存check.sh、AuditEnumerationFree、全変更対象の拡張推移的公理監査を実行する。既存の担当別完全検証はそのまま維持する。

### v2導入手順（全7担当共通）

consumer実装 `8e0f8c2a5fbec8cf6d2db97bc640bc5eb263ddf9` はv1からの追加実装。最終検証run [47989061937](https://github.com/tara-sooo/math/actions/runs/47989061937) は **成功**（job 147216568653、exact head 8e0f8c2a5fbec8cf6d2db97bc640bc5eb263ddf9）。core download 5秒/展開1秒、固定浅いgit取得8秒・Lean21秒を並行実行、Mathlib公式cache61秒、復元94秒、同一RoundSix 3.507秒（再ビルド0）、計97.507秒。self_test initial 6.284秒/型エラー5.947秒 exit1/修正5.886秒 exit0。受信カウンタ2,361,009,886 bytes、job全体約121秒（self_test込）。改善後miss runも成功。導入時はこの固定SHAから、次の8ファイルのみ現担当HEADへ取得する。producer/実験専用workflow、実験設定、他担当の数学コードは移植しない。

- `.github/workflows/dudeney-fast-ci.yml`
- `research/dudeney-curved/formalization/scripts/fast-ci/{common.sh,restore.sh,verify.py,compact-restore.sh,source-state.py,save-incremental.sh,shallow-deps.py}`

`fast-ci-request.json`（プロジェクト直下）の例:

```json
{
  "mode": "fast",
  "seed_run": 47816458916,
  "seed_commit": "68575dc6359f35e7f031db9ad73f2648de05b7e8",
  "compact_run": 47987335653,
  "compact_commit": "c12057fd0f6d88064cbbcd94354ec518ce69ada0",
  "strategy": "shallow",
  "incremental": true,
  "env_cache": false,
  "require_seed": false,
  "targets": ["CurvedDudeney.Delta.EnumerationFree.HolonomyReduction"],
  "probes": [],
  "self_test": false
}
```

各担当は自分の現HEADから、上記ファイルを追加するだけ。対象は下記v1記録の担当別表を参照して現在の作業対象に合わせる。pushで高速CI起動、 exact SHAのworkflow run / jobログを確認。完了時は `mode: full` / require_seed=false または従来の担当別完全CIを使う（担当別固有の監査は必須）。既存ブランチのreset/merge、数学ソース・定理仮定・警告設定・依存ピンの変更は禁止。

### 以下はv1の履歴・復旧用記録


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

検証済み固定 consumer 23893a901b1909da79b9adfc3307225732ea1ffb を使用する。各担当の現在のHEADから作業し、共通基盤へリセット、他担当の変更を上書き、またはこの作業ブランチ全体をmergeしない。以下の4ファイルだけをコピーする（ローカルgitが利用できる場合）:

```bash
git fetch origin research/dudeney-curved-formalization-fast-ci
git restore --source=23893a901b1909da79b9adfc3307225732ea1ffb -- \
  .github/workflows/dudeney-fast-ci.yml \
  research/dudeney-curved/formalization/scripts/fast-ci/common.sh \
  research/dudeney-curved/formalization/scripts/fast-ci/restore.sh \
  research/dudeney-curved/formalization/scripts/fast-ci/verify.py
```

GitHubコネクタの場合は固定SHAから上記4ファイルを取得し、現在の担当HEADのtreeを基に同一blobを追加して、次の設定とともに1コミットでpushする（expected_shaを指定する非force更新）。push後に exact commit の workflow runs を取得し、jobs → job logs を取得する。コネクタから手動dispatchが不要な構成。下記の実測成功済み固定 consumer を使用する。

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
| warm RoundSix・型エラー/修正/増分 | [47817522634](https://github.com/tara-sooo/math/actions/runs/47817522634) | 成功: restore 284秒（seed_wait除外）、RoundSix 4.955秒、再ビルド0モジュール、負例 exit 1・修正 exit 0 |
| βの既存モジュール変更・型情報プローブ | [47817572004](https://github.com/tara-sooo/math/actions/runs/47817572004) | 成功: restore 255秒、対象12.279秒、変更モジュールのみ、probe 6.286秒 |
| δの追加モジュール・型情報プローブ | [47817589541](https://github.com/tara-sooo/math/actions/runs/47817589541) | 成功: restore 265秒、対象22.781秒、追加5モジュールのみ、probe 5.802秒 |
| seed miss fallback | [47818000927](https://github.com/tara-sooo/math/actions/runs/47818000927) | 成功: seed miss、依存取得97秒、Statement 7.201秒、policy/pins成功 |

βとδは担当の成功済みコミット（β 6195f2080578c874a14c831eee29dd1594d4507e、δ 30bac90c0c3a06ef2ed9f1d7e5a87b1945e57ca8）を親にした別ブランチ fast-ci-test-beta/delta で、元の担当の数学ソースを変更せず試す。fallback は固定v6からの別ブランチ。共通ブランチと7担当ブランチには push していない。全5実験とスコープ実験2件が成功。固定 consumer の導入検証が完了した。

### Seed 実測と artifact の正確な識別

- producer 68575dc6359f35e7f031db9ad73f2648de05b7e8, run 47816458916 / job 146619767238: success。V6_ROLE_SNAPSHOTS_OK、ENUMERATION_FREE_DEPENDENCY_AUDIT_OK 940、FIRST_PARTY_AXIOM_AUDIT_OK 7522、policy checks passed。cold deps + RoundSix = **459秒**。
- artifact ID **16057824341**, name dudeney-fast-ci-v1, 3,370,258,154 bytes; expires 2027-01-06 21:17 JST。zip digest sha256:3e00d134185db7128748a5a9509ca8ffae60418097805864bc4b8c937937fed4; tar.zst digest fdcee1c5ee622889eb81587684f155e0d27cb4d285eda556776f09d01b87f2b3。APIでartifactのrun ID・head SHA・未失効を確認。
- identity: Linux / x86_64 / ubuntu26 / leanprover/lean4:v4.32.2 / pinned manifest SHA-256 ef7238d28bf45b4658edd9f460dd939d51dd2f4899994e6a553f6191712fec91 / lakefile SHA-256 f42033b18f7b03dfcff02e248561b916cbd8ae70899b0257a043ab91bd1634e1 / toolchain SHA-256 2bdc48adfa58d0017e538a0ad117c5d73d35deec879978f909406a80c8037273。


### Warm 実測・比較

[共通 warm run 47817522634/job146623503688](https://github.com/tara-sooo/math/actions/runs/47817522634/job/146623503688) は head SHA 23893a901b1909da79b9adfc3307225732ea1ffb で success、FAST_CI_SEED_HIT、FAST_CI_OK。すべて同じ producer run 47816458916 と identity。計測は GitHub runner 上のログから取得。初回の artifact 発行待ちのみを除いた比較であり、queue・checkout・両側の個別pin検査の数秒は含めない。

| 処理 | cold（秒） | warm（秒） |
|---|---:|---:|
| 依存取得または共有artifact復元（検証込） | 91 | 284 |
| 同一対象 RoundSix ビルド | 368 | 4.955 |
| 計 | **459** | **288.955** |
| 第一者モジュールの再ビルド | cold build | **0** |

約7分39秒 → 約4分49秒、**37.0%短縮 / 1.59倍**。対象buildのみ約74.3倍。warmの主要コストは3.37 GB artifactのダウンロード（203秒）と展開（76秒）。この転送コストは毎回発生し、非常に小さな依存集合では cold の方が速い場合もある。今回の比較は同一のRoundSix、同一固定v6、Linux x86_64 ubuntu26。将来の最適化余地は依存別の分割artifact、公式Mathlibキャッシュと小型の基盤artifactの組合せ、成功済みブランチ内の追加増分キャッシュ。今回は共有可能性・完全固定・検証安全性を保った実測済み構成を提供し、これらの未測定最適化は採用しない。

### 変更済みモジュール・兄弟ブランチの実測

- β: run 47817572004/job146623663093, head 4c2c27fba76f3e53353aa2e88a657cb82a598ca2。FAST_CI_SEED_HIT、download 183秒・unpack 66秒・restore 620-365=255秒。基盤と異なる Beta/EnumerationFree.lean の .olean/.ilean/.trace/.hash/.c等8ファイルを削除。lake build 12.279秒で **Beta.EnumerationFree のみ**再ビルド。probe 6.286秒で FastCIProbe0 のみ、`#check CurvedDudeney.Beta.residualClosure_proper_of_exterior` の型情報を出力。FAST_CI_OK。
- δ: run 47817589541/job146623731305, head b19ce9f162aa8f8773b2e4c8072e66828a56e064。FAST_CI_SEED_HIT、download 202秒・unpack 59秒・restore 632-367=265秒。lake build 22.781秒で **BoundaryOrbits, CoherentCircuits, HolonomyReduction, NBoundary, ReturnTransport の5追加モジュールのみ**。probe 5.802秒で FastCIProbe0 のみ、`#check CurvedDudeney.Delta.ribbonCircuit_reverse_distinct` の型情報を出力。FAST_CI_OK。
- βとδは異なる通常pushのrefで、同じ共有artifactを利用した。元の担当スナップショットとのGitHub compareで、CIファイル・設定・合成probeだけが追加されたことを確認。元の7担当ブランチのHEADには書き込んでいない。

### 型エラー・増分再検証

同じ warm run 47817522634 の runner 内の合成モジュール（コミットされた数学ソースではない）で次の順に実行:

| 検証 | コード | 時間 | 結果 |
|---|---|---:|---|
| initial | example : Nat := 1 | 6.991秒 | exit 0、FastCIControl のみ |
| bad | example : Nat := True | 6.923秒 | exit 1、Type mismatch（3:17） |
| fixed | example : Nat := 2 | 6.920秒 | exit 0、FastCIControl のみ |

FAST_CI_NEGATIVE_AND_INCREMENTAL_OK。エラーを含む変更で以前の成功 olean をそのまま採用しないこと、修正後の再検証で共通基盤を再ビルドしないことを実測した。通常モードでは負例を成功扱いにしない（self_test に限り期待したエラーを確認する）。実際のエラー全文・ゴール・型情報は job logs に残る。

### 完了範囲

共通 artifact producer の完全検証、warm、β/δ別ブランチ、probe、負例・修正、fallback、キャッシュ参照制約をすべて実測確認済み。既存の担当別完全検証は維持する。追加の `mode: full` consumer 経路自体の個別runは未実施（producerで同じ従来の全体・依存・公理・禁止事項・ピン検査を実測済み）。7担当全員への直接導入は今回の範囲外であり、各担当が上記4ファイル・設定のみを自分のブランチへ導入する。v7統合・数学証明の変更は行っていない。
