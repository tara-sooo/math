# 共通基盤第4版 — 第5巡反映と検証記録

第3版固定 9edd680d0286730378f5255e9373f66936202380 は [専用CI 47393322969](https://github.com/tara-sooo/math/actions/runs/47393322969/job/145252168087) 全工程成功、8885 jobs、5149宣言の推移監査。禁止事項なし。η4定理、v4組立、εの高速検査器/297 hints/profile等価性/2例kernel benchを含む。全1750モデルの閉評価は未完成。旧担当枝・圧縮枝・一般化研究を変更しない。

第4版変更:
- 10156ceb42e1ffd131063c32f549b3358c3c9fcd: 実弧とraw atom、直接端点和射影、実弧版phase、v5組立。[CI 47408157716](https://github.com/tara-sooo/math/actions/runs/47408157716)。
- 90108e411f287e02c115f20a67edfd0e292becf6: 実multigraph rank、closed slot orbit、W空の前提を明示したvisibility、実sector/degree/charge。[CI 47408625620](https://github.com/tara-sooo/math/actions/runs/47408625620)。
- 最終採用の固定SHAは専用CI成功を確認後に記録する。現時点では新規型・証明のコンパイル候補。第3版の成功と第4版の成功を区別する。

- bffa49d88d37b2e25f703b3f77bf87790cc75f05: [CI 47410137217](https://github.com/tara-sooo/math/actions/runs/47410137217/job/145311126614) failed at required compile step. ArcGeometry built; remaining ArcProjection errors at 157,169,273,290 (tactic sequencing and non-definitional equality of source owner-filtered chord lists). The subsequent patch unfolds retainedCycle directly and fixes tactic sequencing without changing any theorem statement. Full audit was skipped; this is not the verified release.

- aab3727cae4b140220c6708efc6dda1260212a56: [CI 47413261221](https://github.com/tara-sooo/math/actions/runs/47413261221/job/145322143847) failed only on two unnecessarySeqFocus linter errors in ArcProjection.lean (170 and 263). Prior four elaboration errors no longer reported. ArcGeometry built again; subsequent modules and full audit not yet reached. Replace redundant sequencing with explicit goal handling; retain all theorem statements and lint settings.

- 1861add9da902819bf2627365038e113ca14a251: [CI 47415358002](https://github.com/tara-sooo/math/actions/runs/47415358002/job/145329491688) built ArcGeometry and ArcProjection successfully. ArcVisibility failed at 30 (local Fintype Placement missing) and 66/73 (dependent Sigma equality when rewriting overlap occurrence). ArcPhase failed at 542 (rewrite direction for genuine pass carrier membership). Fix by reusing the exact local Fintype instance from Delta.Alternating, applying congrArg to whole slot equality before dependent site evaluation, and reversing the endpoint equalities in pass membership. No theorem statements or lint policy changed. Full audit remains pending.
