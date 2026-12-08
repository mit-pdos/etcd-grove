# d6 point 1: certify at restart? (read-only at d6-a3 8a5ca25156, b4r-wire 305e08f651)

**Point 1 does not close as a separate route. It turns into the "weakened law", and the weakened law is the owned-`Hk` route.** The restart cannot get the image rows from what it reads. They are claims about how `D`'s buckets relate to models of the raft prefix, and only the commit can witness that relation. Restricting the law to post-hook data avoids the dirty states only if the law carries a premise that marks post-hook data. That premise is the owned `Hk`.

**1. Where the restart gets the rows today**
- The rows are not built by the restart code. The crash law `srvKeepRF_crash.law` builds them at crash time (`CrashImageKRFHolds.lean` ~590–610). It unfolds `srvKBW` → `bkPayload` → `□ bkImgAny γ B.ρo D2`, where `D2` is the data bbolt's record `dbCrashKeep` leaves. From there it goes to `bkImg` and then `imageRowsK`.
- `imageRowsK` (`CrashImageKRF.lean:146`) fills every image row of `srvCrashImageAtK` from that `bkImg`: the KV image at `crevOf`, `imageRestAt`, `imageStOk`, `bkTermRow` (and from it the `srvCIPair` row), `confAt` and `confRowW`.
- The other rows come from elsewhere: `nodeCrash`, `restartFactsK`, the WAL row, and `snapRowB2_ofK` from the counters.
- `bootstrap.wp_proofRestart` (still an axiom, `bootstrapRestart.lean:104`) and `memberRestart` take `srvCrashImageK` as given and derive none of it.
- So every image row comes from `srvICF`, through `certK_get` → `kbIcLaw` → `kbStepI` (`srvKBWF_step`).

**2. What the restart could establish from what it reads**
- **`confAt i m`:** derivable from `srvRLogLb A`, which survives the crash in `γ.cl`, plus raft's `confAt_*` lemmas, once `i = metaIdxOf D` is known. It doesn't need a commit fact, but it doesn't need one on the commit route either.
- **The pair / `bkTermRow`:** needs the saved meta's `□ srvCIPair`, minted at the save (`metaTMR`). This fact is about `S` only and is not affected by dirty states. It is already available at every `obsInX` (de-risk §2), so neither route gains anything here.
- **KV image, `imageRestAt`, `confRowW`, `crevOf`:** each relates `D`'s bucket contents to a model of `A[..ci D]`. Reading `D` gives bytes, and the WAL gives `A`. The relation between them can't be read anywhere: the restart trusts `D` and replays only entries above `ci`.
  - The determinism lemma (`imageOk_prefix_eq`) needs some image fact about `D` as input.
  - So a persistent fact recorded at each commit is necessary.
- **The minimal fact is `□ IC D` for each committed `D`.** That is `bkImgAny`'s content at committed data, which is what `srvICF` is now.
- **A standalone `□ committedImage γ D` doesn't help.** The crash law must still know that `D2` is one of the committed data. bbolt's record `dbCrashKeep Dl Dn`, with payload `KB` and step law `kbStepI`, is exactly that bookkeeping. So point 1 rebuilds today's design: mint at `certK_get`, carry the fact in the payload.
- **Is it the weakened law?** Yes: "at the hook's post state, in the committing thread". The frame at `certK_get` is `obsInX … st'.S` with `st'` fixed under the batch lock (d6-owned-hk Q-owned 1), so the data being certified really is the post-hook state.
- **Does applying it only at post-hook data avoid the dirty-state problem?** Only if the statement says so. `kbIcLaw` is `□ ∀ S X, obsInX … S X -∗ |={…}=> … ∗ □ IC S` (`InvBackend.lean:2076`), and `obsInX` holds at dirty states. The de-risk counterexample still refutes it there, whoever happens to call it.
  - Where a law is applied doesn't change what a `□ ∀` statement must prove.
  - The restriction has to be a premise in `certK`'s left disjunct, the owned `Hk S` (consumed by `certK_get`, minted by `commit_save_au`). That is d6-owned-hk.
  - Even at post-hook `S`, the proof still needs:
    - `σ.log` unchanged from the hook to `certK_get` (`token γ.pend` plus B2's link a5);
    - `mi ∈ [eff,p]` (the `consInv` flag);
    - the identity rows for skipped entries (gap i).

**3. What it needs of B4-R's K proof (Upamanyu's worker) and of b4r-wire**
- **Unchanged:** `srvICF`, `bkImg`/`bkImgAny`, `bkPayload`, `srvKBWF`, `KBStep` (`srvKBWF_step`/`_sync`), `imageRowsK`, `CrashImageKRFHolds` and `srvCrashImageAtK`. Today's `IC` is already "IC at committed data". Only the proof obligation for `kbIcLaw` changes.
- **Changes:** the shape of `kbIcLaw`, which the wiring takes as an explicit hypothesis (option (A), #50 7436498119). It becomes `obsInX … S X ∗ Hk S -∗ …`, with matching text in `certK`, `certK_get`, `BMode.crash`/`cmtInvKc`/`kbIcM` and `NewAlloc.lean`. These are backend files that b4r-wire carries and would pick up by merging lean.
- **Still open for B4-R:** 13.10.5 Q1 (a crash-mode `bootstrap` that takes the law as a premise once `consInv` is allocated) and Q2 (B4-R's `ρo` must agree with the published `nm`).
- **Not recommended:** taking point 1 literally, i.e. removing the image rows from `bkPayload`/`srvCrashImageAtK` and proving them in the restart. It is impossible without the payload, and it would reopen the preconditions of `memberRestart` and `bootstrap.wp_proofRestart`.

**4. Cost compared with the owned-`Hk` route**

| Piece | Owned-`Hk` | Restart route (point 1) |
|---|---|---|
| B2 link (a5) plus `au_end_tie`'s eighth (300–500 lines) | needed | needed: it is the only tie from `σ.log` to `kvModel A` |
| Identity rows, gap (i) (~100) | needed | needed |
| `consInv` flag / owned `Hk` (~100 + ~700 backend) | needed | needed: it is the weakened law's premise |
| Rest-bucket record `restAt` (400–600) | needed | needed: a relation between `D` and the model, which the WAL can't supply |
| `confRowW` spec change (`csInv` Ψ) plus the `consInv` row (200–300) | needed | needed: same reason |
| `crevOf` tie (~150) | needed | needed: the image must sit at `crevOf A` |
| `confAt`, pair | available (de-risk §2) | available; saves nothing |
| Gap (ii): `au_restore_tie`, `ci_swap`, `Close` | needed | needed |

Having the WAL at the restart doesn't dodge anything: `A` was never the problem, because `srvRLogLb A` already survives the crash. The cost is the same, and the restart route would add churn in B4-R.

**Recommendation**
- Tell coordinator-E that point 1 is the "weakened law" in other words. Record it in §13.10.x as "commit-time minting is necessary (the payload is the restart's only source); the law is weakened by an owned `Hk`."
- Proceed per d6-owned-hk:
  1. land a5 and the gap (i) identity rows;
  2. make the owned-`Hk` change to `certK`/`kbIcLaw`, with the `consInv` flag;
  3. prove `kbIcLaw_srvImgK`;
  4. separately, do the `restAt` record, the `confRowW` Ψ change (needs E's OK and an axiom scan) and the `crevOf` tie.
- Tell Upamanyu's worker to keep b4r-wire's payload and K proof as they are and to keep the law as a hypothesis, expecting only the `Hk` premise to appear in its shape. Q1 and Q2 of 13.10.5 stay theirs.
- Optional and small: `confAt` could be derived in the crash law from `srvRLogLb`, which would remove it from `IC`. It changes no cost on the table.

### Critical Files for Implementation
- /shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/storage/backend/InvBackend.lean
- /shared/etcd-grove-osm0/Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/CrashImageKRFHolds.lean
- /shared/etcd-grove-osm0/Proof/go_etcd_io/etcd/server/v3/etcdserver/SrvKeepPayload.lean
- /shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/etcdserver/SrvIcLaw.lean
- /shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/etcdserver/SrvLink.lean