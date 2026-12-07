# FAST-CI — v6 immutable seed and partial validation

Status: implementation in progress; actual Actions measurements pending. Fixed baseline: `3ddf1c523f5dfb93fac3f038b72909775ff32b9e`; successful original CI [47786159983](https://github.com/tara-sooo/math/actions/runs/47786159983). Work branch only: `research/dudeney-curved-formalization-fast-ci`.

GitHub [cache scope](https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching#restrictions-for-accessing-a-cache) prohibits sibling-branch cache reuse on ordinary push. The existing delta cache is branch-scoped. The shared seed instead uses an immutable workflow artifact from a successful, explicitly pinned producer run, downloaded with actions:read. No consumer publishes build products into the seed. All consumers must match baseline, dependency file hashes, toolchain, OS, architecture and image; Lake performs incremental dependency validation. Existing full checks remain in place.

This document will record actual benchmark runs and adoption instructions after validation.