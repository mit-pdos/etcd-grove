# The spec plan's change ledger

A spec defect that a proof (or a review, a test, a user's critique) finds in a spec of the spec plan
(`SpecPlan/Spec/`), or a divergence between a real spec (`Spec/`) and the plan's, is recorded here
**before** either spec is edited (CLAUDE.md, "The spec plan and convergence"). The ledger is how the
plan stays the target the real proofs converge toward: no silent edits.

One entry per defect, newest first, in this format:

```
## 2026-11-28: `RunLin2`'s spec -- one model for porcupine's checker and the ghost linearization (k8s-dist K8-28 finding (a))

- **Spec.** `Spec/github_com/mit_pdos/etcd_grove/examples/lib/lintest/RunLin2.lean`, `RunLin2.spec` (no SpecPlan
  counterpart).
- **Defect.** Too weak for a caller whose checker model is not the ghost model: one `ModelSpec S` serves both
  `isModel S m` (porcupine's model) and `applySpec S` (the clients' linearization). The k8s dist store's run checks
  with `AcceptAll` (every operation allowed), and `isModel S AcceptAll` forces `S.M` trivial (`stepSpec`: `ok =
  (S.M.step s io).isSome` with `Step` always true; `equalSpec`: `Equal = true -> s = t`), so the spec gives no fact
  of the ghost model `pMF` that `storeLin_shared` needs.
- **Evidence.** `notes/k8s-dist-k8-scope.md`, "Handoff K8-28", finding (a); `etcd3/AcceptAll` (`Model.spec`'s
  pieces at `acceptS`).
- **Proposed change.** A second spec beside it, `RunLin2.specChk` (`Spec/.../lintest/RunLin2Chk.lean`, proof
  `RunLin2.wp_proofChk`, linked as `RunLin2+Chk`): a checker `Sc` (`isModel Sc m`) apart from the ghost `S`
  (`applySpec S`, `libState`), premises `forall h, Linearizable S.M h -> Linearizable Sc.M h` and `S.ioOk i o |-
  Sc.ioOk i o`; post on `Ok`: `opsIoOk S lops`, the length, `Linearizable S.M (histOf lops)` (any order: `lops`
  is in porcupine's order for `Sc`, which says nothing of `S`) and `HistOk lops`. `RunLin2.spec` is unchanged, so
  its users neither change nor rebuild.
- **Decision.** Approved, etcd-grove-03, 2026-11-28. Superseded by etcd-grove-03, 2026-11-29: twin collapsed (the
  2026-11-29 entry "`RunLin2.specChk` -- a twin").

## 2026-11-28: `storeDoOk` -- states `remote.Do` of the wrong last argument (k8s-dist K8-44)

- **Spec.** `Proof/github_com/mit_pdos/etcd_grove/examples/k8s/dist/RunStoreDefs.lean`, `storeDoOk` (the contract
  `RunStore.spec` takes).
- **Defect.** Wrong: its triple is of `remote.Do(a, in, cd, #StoreAttempt)`, but `StoreAttempt` is already a `val`
  (`#(W64 30000000000)`, `Code/.../k8s/dist.lean`), and `#` on a `val` is `intoVal`, an opaque encoding, not the
  identity: the triple was about a call the closure never makes, and could not be applied.
- **Evidence.** `RunStore.wp_proof`'s `apply` closure (K8-44): `iapply Hdo` fails on `#StoreAttempt` vs
  `StoreAttempt`; `#StoreAttempt = StoreAttempt` is not `rfl`.
- **Change.** `(Val StoreAttempt)`, the code's. No discharger of `storeDoOk` exists yet; `RunStore` is its only user.
- **Decision.** K8-44, a correction (the intended statement); for coordinator review.

## 2026-11-28: `RunLin2.specChk`'s post -- says nothing of the slice when porcupine does not answer `Ok` (k8s-dist K8-43)

- **Spec.** `Spec/github_com/mit_pdos/etcd_grove/examples/lib/lintest/RunLin2Chk.lean`, `RunLin2.specChk`.
- **Defect.** Too weak: the post gives the operations slice only under `r = Ok`. `RunLin2` returns `nil` on any other
  result (`lintest.go:120`), and the k8s dist store's `RunStore` ignores `r` (`_, lops := lintest.RunLin2(...)`,
  timeout `CheckTimeout = 5m > 0`) and passes `lops` to `HistoryRevs`/`CheckShared` whatever porcupine said, so
  its proof needs `lsl ↦* lops` with `lops`' facts in every case.
- **Evidence.** `RunStore.wp_proof` after `RunLin2` (K8-43); `RunLin2.wp_proofChk`'s non-`Ok` branch returns
  `slice.nil`.
- **Change.** The post is `∃ lops, lsl ↦* lops ∗ opsIoOk S lops ∗ ⌜(r = Ok → |lops| = clients·ops + clients2·ops2)
  ∧ |lops| ≤ clients·ops + clients2·ops2 ∧ Linearizable S.M (histOf lops) ∧ HistOk lops⌝` (the non-`Ok` case:
  `lops = []`). Only `RunStore` uses `specChk`.
- **Decision.** K8-43, a completion of the approved `specChk` (post only strengthened); for coordinator review.

## 2026-11-28: `realCheck`'s spec -- asks the history linearized in its own order (k8s-dist K8-28 finding (b))

- **Spec.** `Spec/github_com/mit_pdos/etcd_grove/examples/k8s/etcd3/realCheck.lean`, `realCheck.spec` (no
  SpecPlan counterpart).
- **Defect.** A premise stronger than needed, which the dist store cannot meet: `IsLinearization (pM (kSpec g0)
  decOp) (histOf lops) (List.range lops.length)`. With `RunLin2.specChk` the history `lops` is in the checker's
  (`AcceptAll`'s) order, and only `Linearizable` of the ghost model holds of it.
- **Evidence.** `notes/k8s-dist-k8-scope.md`, "Handoff K8-28", finding (b): `realCheck_pure` uses the premise only
  through `kM_lin` (`isLinearization_map`, generic in the order) and `realReplay_ok` (which takes any order).
- **Proposed change.** The premise becomes `Linearizable (pM (kSpec g0) decOp) (histOf lops)`. A weaker premise,
  so a stronger spec; the single-process caller (`Check`) passes `<List.range _, h>`. `Seeded.RealCheck.spec`
  (`realCheck`'s at the seeded store, K8-28, no users yet) takes the same premise. `kM_lin` (`RealGlue`) becomes
  generic in the order.
- **Decision.** Approved, etcd-grove-03, 2026-11-28.
## 2026-11-29: `raft.hasUnappliedConfChanges` -- the code changed: two conf entries past `applied` also block a campaign (#63)

- **Spec.** `Spec/go_etcd_io/raft/v3/raft__hasUnappliedConfChanges.lean` and its plan,
  `SpecPlan/Spec/go_etcd_io/raft/v3/raft__hasUnappliedConfChanges.lean` (`CoreOpen.unappliedConf`, `ApiCore.lean`);
  `hup`'s guard `HupCampaigns` (`SpecResults.lean`) and the plan's `CampaignGuard` follow.
- **Defect.** Not a spec defect: the verified code changed. The upstream raft fix for campaigning in a stale
  configuration after losing the commit index (cherry-picked onto both raft forks, #63) makes `hasUnappliedConfChanges`
  scan `(applied, lastIndex]` rather than `(applied, committed]` and answer `count > 1 || count == 1 && first <=
  committed`: a leader appends a conf entry only after applying the earlier ones, so of two conf entries the first is
  committed even when the node's `committed` was set back by a crash. The old post, `b ↔ ∃ e ∈ unappliedEnts, IsConfEnt
  e`, is false of the new code.
- **Evidence.** The fork's new Go test `TestCampaignWithUnappliedConfChangesAboveCommit` (fails before the fix);
  the retranslated body.
- **Proposed change.** The post is `b ↔ ConfUnapplied s.logst`: the old answer, or `2 ≤` the count of conf entries in
  `unappliedLogEnts` (the log from `applied + 1` to its end); the `DisableConfChangeValidation` branch is dead
  (`ownRaftPhysCV`'s `HnoCCV`). `HupCampaigns`' last conjunct is `¬ ConfUnapplied`, stronger than before, so the
  model's campaign guard (`NoConfIn` at `[applied, committed)`) still follows (`HupCampaigns.noUnapplied`). The plan's
  `unappliedConf` takes the same second disjunct over `range (applied + 1) (lastIndex + 1)`.
- **Decision.** Applied with the fix (#63, raft-stalecc/2026-11-29). Untrusted; no axiom, `sorry` or statement of a
  top-level result changes.
## 2026-11-29: the consistent index's meta reads -- `ReadTx` reads, `RLock`/`RUnlock` with no token, reads after `Close` (trusted bootstrap posts)

- **Spec.** `Proof/go_etcd_io/etcd/server/v3/etcdserver/InvCindex.lean`: `metaRangeSpec`, `metaReader`,
  `metaReadTx`, `isMetaBackend`; `InvServer.lean`: `applyBackend` (through the new `metaSlot`, `applyMetaAt`,
  `applyMeta`); `schema.UnsafeReadConsistentIndex.spec`, `schema.ReadConsistentIndex.spec`,
  `consistentIndex.ConsistentIndex.spec`, `consistentIndex.UnsafeConsistentIndex.spec`. Also the rows of
  `bootOk`/`bootOkR` that the four trusted axioms `bootstrap.wp_proofOne`/`wp_proofRestart`/`wp_proofUnserved`/
  `wp_proof_dist` assert, `#Hmeta` and `#HmetaSnap`. The same text appears in `bootBackendRows`, in
  `BootBackendLaws`' `bootstrapBackend.metaSnap.law` (an open hypothesis of the server's link), in
  `srvMetaSnap`, `snapOpenK`, and the `applyAll`/`applySnapshot` premises. SpecPlan's
  `Schema.ReadConsistentIndex.spec` (`rdSect`, the caller's tokens) already had the shape the fix takes.
- **Defect.** Two holes in `lean`'s text before the fix, both false of the real `*backend` and asserted in
  the posts of four axioms:
  1. **The fatal unpaired `RUnlock`.** `metaReadTx` gave persistent `{{True}} RLock {{True}}` and
     `{{True}} RUnlock {{True}}`, and `metaReader`'s reads were callable with no token. `be.ReadTx().RUnlock()`
     without `RLock` is Go's `fatal error: sync: RUnlock of unlocked RWMutex` (measured on the pinned fork).
     2^30 held `RLock`s, a commit's `Lock` and one `RUnlock` are fatal as well (`rUnlockSlow`). An unlocked
     `UnsafeRange` of `readTx` races the batch lock holder's write-back into `readTx.buf`.
  2. **The use-after-`Close` nil-pointer panic.** Nothing tied the meta reads to the backend being open.
     `bootOk`'s `Hnew`/`bootLeft` meet `Close`'s precondition and `Close` left `#Hmeta` in place, so
     `ci.ConsistentIndex()` or `ci.UnsafeConsistentIndex()` was derivable after `be.Close()`. In Go both
     panic: the stop commit's `readTx.reset()` sets `rt.tx = nil`, and `UnsafeRange` then calls `Bucket` on a
     nil `*bolt.Tx` (`TestLockedReadAfterClose`, `TestUnlockedReadAfterClose`, review of 2026-11-29). With
     `BL = token γ.pend` alone (the first form of this fix) the unlocked path stayed open, since `Close`'s
     `bStopView` returns the lock's resource.
- **Evidence.** The adversarial review of 2026-11-29 and its Go tests (`rev-meta/cx/cx_test.go`). Also the
  real readTx's contract: mvcc's `metaReadTx rt RT` and its bridge (`BackendBridge.lean`, `readTx.RLock` from
  `bkRTx`).
- **Change (applied).**
  - **Reads take tokens.** `metaRangeSpec … Acc Tok` lends `Tok` and gives it back; the value is readable
    under `Acc m ∗ Tok`.
  - `metaReadTx rt E View RT := □ {{RT}} RLock {{∃ Tok, Tok ∗ metaReader … Tok ∗ □ {{Tok}} RUnlock {{RT}}}}`.
  - `isMetaBackend b E View RT BL`: `ReadTx()` (token-free; it returns `b.readTx`) gives
    `metaReadTx … RT ∗ metaReader … BL`.
  - **RT is a concrete reader slot.** `metaSlot γB P bl := rdTok γB P bl ∗ bOpen γB rdOpen` (`mvcc.bkRTx` by
    definition). `applyMetaAt γ γB P bl b` owns the slot, with `isMetaBackend` at `RT := metaSlot …` and
    `BL := token γ.pend ∗ metaSlot …`. `applyMeta γ b := ∃ γB P bl, ⌜γB.opn = γ.ph.bopn ∧ γB.cls = γ.ph.bcls⌝ ∗
    applyMetaAt …`, and `applyBackend := ciOwner ∗ applyMeta` (its text in `Results.lean` is unchanged).
  - **Where the slots come from.** The boot backend's meta slot is the second counted slot the store's open
    gives back (`boot_storage`/`boot_storageR`, until then dropped). A snapshot backend's is its pool's spare
    (`newPostK_poolM`: the pool from `rdPoolN − 1`, within the existing `threadBound ≤ rdPoolN`). The open
    share comes from `bkRPool`, which now holds `rdPoolN + authRdN − 1` shares (`bkRPool_intro` returns the
    freed one; `bkRPool_shares` takes it back for `Close`).
  - **Every `Close` returns the slot's share** (`applyMeta_share`): `StopShutdown`'s, `applySnapshot`'s
    close of the old backend (`SnapApplyWalk`), and `NewServer`/`NewServerR`'s error paths (the slot is not
    yet paid there).
  - `rdStockN − 2` and the mvcc API are untouched.
  - `ReadConsistentIndex`/`ConsistentIndex` take `RT` and give it back; `UnsafeReadConsistentIndex` takes
    `Tok`; `UnsafeConsistentIndex` takes `BL` (the post-lock hook's `token γ.pend`, with the slot from
    `applyMeta`).
  - `metaWriter` reads at `True` (its reads take `TM`, which only the lock holder owns).
  - **Trusted rows.** `bootOk`/`bootOkR`/`bootBackendRows`: `"#Hmeta" ∷ isMetaBackend bk.be' (⊤ \ ↑applyN)
    (readView γA)` becomes `"HmetaB" ∷ (metaSlot d.γB d.P d.be -∗ applyMeta γA bk.be')`. `#HmetaSnap`'s inner
    `□ ∀ W b, isBackend … b -∗ isMetaBackend …` becomes `∀ W b, isBackend … b -∗ metaSlot γB P b -∗
    applyMetaAt (γA.withPh π) γB P b …`: a wand that consumes a slot, with no box that duplicates slots.
  - `ApplyPhys` gains the field `bcls` (the backend's `cls` name), set by `futPhys π0 γB` beside
    `bwb`/`bopn`. The applier invariant `srvBeHooked` carries `γ.ph.bopn = B.γB.opn ∧ γ.ph.bcls = B.γB.cls`
    beside the `E.Pk` link.
- **The trusted additions** (approved: coordinator-E, #34 7253865189):
  1. **`bootOk`/`bootOkR` gain the pure row `"%HγB" ∷ ⌜γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls⌝`.**
     Justification: `bootstrap` builds `γA = γ0.withPh (futPhys π0 γB)` (`bootstrapBackend.lean`, `π' :=
     futPhys π0 γB`), and `futPhys` sets `bopn`/`bcls` from `γB`. `bootstrapBackend.wp_proof` proves the row
     by `rfl` in `bootBackendRows`.
  2. The approved second addition, `π.bnm = γB` in `#HmetaSnap`'s pure premise, **was not needed and not
     added.** The inner wand returns `applyMetaAt` at the slot's own names `γB P b`. The snapshot path's
     `π' = futPhys π0 d'.γB` gives the names' equality by `rfl` when `SnapApplyWalk` packs it into `applyMeta`.
  3. **Departures from the approved form, forced by the Lean.**
     - The field is `bcls : GName`, not `bnm : backend.BNames`: `ApplyPhys` must stay `Pos.Countable`, and
       `BNames` is not. Only `opn`/`cls` are needed: `bOpen` reads only them, and `Close` drops the slot's
       `rdTok` as it does every reader's.
     - So the row is `γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls`, not `γA.ph.bnm = d.γB`.
     - `#HmetaSnap`'s output is `applyMetaAt` at explicit names, not `applyMeta`.
- **Decision.** Accepted and applied (coordinator-E, 2026-11-29), uncommitted on branch
  `lean-metaread-fix/2026-11-29`. No axiom, `sorry`, exported or top-level statement text changed.

## 2026-11-27: the interval tree's specs -- the tree's shape hidden, `visit` under a query premise (nomode X-a2)

- **Spec.** `Spec/go_etcd_io/etcd/pkg/v3/adt/`: `intervalTree.insertFixup.spec`, `intervalTree.Insert_gen.spec`,
  `intervalNode.visit.spec`, `intervalTree.Visit_gen.spec`, `intervalTree.Contains_gen.spec` (no SpecPlan
  counterpart states the shape).
- **Defect.** The specs gave the tree's entries only (`ownIvtK K t L`), and `visit`/`Visit`/`Contains` their result
  only for a query that is not empty-and-finite (`b = "" ∨ b < e`), some sublist/boolean otherwise. etcd's auth
  check calls `Contains` on any range Go accepts, inverted ones included, whose answer depends on the tree's
  shape (`visit` prunes on the subtrees' `max`): with the shape hidden, the verdict cannot be a function of the
  auth state (design X).
- **Evidence.** `issues/etcd-auth-perm-order-go-version.md`; the D2 tests (`d2_shape_test.go`).
- **Proposed change.** `ownIvtT K t T dq` (`Defs.lean`): the tree is exactly `T`; `ownIvtK` unchanged, equivalent to
  `∃ T, ownIvtT K t T dq ∗ ⌜T.inorder = L⌝` (`ownIvtK_T`, `ownIvtT_K`; an empty tree is `.leaf`, `ownIvtK_nil`, so
  `NewIntervalTree`'s spec stays). `insertFixup`: the tree is also `C.fixup tz` (`RbCtx.fixup`, the loop as a
  function). `Insert_gen`: on `ownIvtT`, the result `T.insertRB z` (descent, red leaf, fixup), with its entries
  `ivtInsert z T.inorder`. `visit`/`Visit_gen`: no query premise, no `IvSorted`; the visited entries are
  `T.visitL q` when no visitor stopped, a non-empty prefix of it else; the visitor is told a prefix. `Contains_gen`:
  `r = containsT q T` (the scan over `visitL`) for every query. The entry-level forms follow
  (`VisitL.lean`: `Visit_gen_L`, `Insert_gen_L`; `containsT_eq`), so the string- and bytes-affine instance specs
  (`Insert`, `Insert_bytes`, `Visit`, `Contains`, `Contains_bytes`, `Stab`, `Union`) and the clients (mvcc's watcher
  groups, v3rpc, auth) are unchanged.
- **Decision.** Accepted (coordinator, design X, 2026-11-27: "visit/Visit: visited entries = a prefix of T.visitL q,
  with NO query premise; Contains: result = containsT q T; NewIntervalTree: T = leaf").

## 2026-11-27: the auth model's roles -- a role's record matches the state only up to order (nomode X-a1)

- **Spec.** `auth.grantPerms` (`Proof/.../auth/Steps.lean`, in `roleGrantPermissionR`: the step of
  `authStore.RoleGrantPermission.spec`), `auth.roleOut`/`roleOutX` (`Buckets.lean`: the reads of
  `Spec/.../storage/schema/{unsafeGetRole,authBackend__GetRole,authReadTx__UnsafeGetRole,authBatchTx__UnsafeGetRole}.lean`),
  `auth.roleGetOut` (`Reads.lean`: `authStore.RoleGet.spec`), the batch contract's `UnsafePutRole` (`authBatchTxLk`,
  `InvAuth.lean`), and the backend's `schema.rolesAt`/`authBucketsAre` (`InvAuthBackend.lean`).
- **Defect.** `permSlice.Less` compared keys only, so a role's record kept same-key permissions in grant-history
  order; the model appended (`grantPerms`) and every read promised the state's permissions up to order
  (`rr.toRole.Perm ps`). The permission cache's interval tree is built from the record in record order, so
  with the record's order unknown the cache's shape (and the verdict on an inverted range, which depends on it:
  `issues/etcd-auth-perm-order-go-version.md`) is not a function of the state.
- **Evidence.** The D2 tests (`d2_shape_test.go`): two grant orders of one permission set give two records and
  two verdicts on `[d, c)`.
- **Proposed change.** The fork sorts by (key, range end) (`goose-lean-permsort`, local, unpushed). `grantPerms`
  inserts at the sorted place (`permInsert`, order `permLt`); `roleOut`/`roleOutX`/`rolesAt`/`authBucketsAre`/
  `UnsafePutRole`'s premise say the record's model role **is** the state's (`rr.toRole = ps`) and is strictly sorted
  (`ps.Pairwise permLt`: distinct ranges), as the users' records already are (`roles.Pairwise GoStringLt`);
  `roleGetOut` gives the state's permissions in order. Strengthening only; no axiom or top-level premise moves.
- **Decision.** Accepted (coordinator, design X, 2026-11-27: "roleOut uses equality instead of permutation").

## <date>: <spec> -- <one-line defect>

- **Spec.** The file and the declaration (`SpecPlan/Spec/<pkg>/<fn>.lean`, `<fn>.spec`; or a law,
  `<pred>_<law>.spec`), and the real spec it corresponds to (`Spec/<pkg>/<fn>.lean`), if any.
- **Defect.** What is wrong: unprovable (false of the Go code), too weak for a user, too strong (a
  premise no caller can meet), not local, vacuous, ...
- **Evidence.** What shows it: the proof step that fails (file:line, the goal), the Go path (a
  panic, an error the post omits), the user or snippet (`examples/specreq/<alias>/`) it breaks, a
  failing test.
- **Proposed change.** The new statement (or its delta), and what else it moves: the snippets, the
  callers' and callees' specs and proof sketches, the open questions it touches.
- **Decision.** Pending / accepted (by whom, date; the commit that applied it) / rejected (why).
```

A change that needs the user's approval (a spec's statement at the client boundary, new
client-visible ghost state, a trust-boundary spec) says so in **Decision** and waits for it.


## 2026-11-29: `RunStore` without Kubernetes' checker; `realCheck_of_shared` (k8s-dist K12a-8, D1/D3 of `/shared/tmp/k12/CHECKER-GAP.md`)

- **Spec.** `RunStore.spec` (`Spec/.../k8s/dist/RunStore.lean`), `RunStore.wp_proof`'s callee hypotheses, the header of
  `k8s_robust_nocrash.spec` (`Spec/.../k8s/dist/TopLevelRobustness.lean`, comment only).
- **Defect.** Not a defect of a triple: the program's last check, Kubernetes' checker (`Seeded.RealCheck`) on a
  failure-free, foreign-free history without a compacted error, is dead code (its `Illegal` was provably unreachable
  after `CheckShared`, `RunStore.lean`'s `storeLin_real` step) and almost always skipped on one shared cluster (K12-NV:
  0/30 seeds at TestDist's sizes).
- **Evidence.** CHECKER-GAP.md §§1-2: every property of Kubernetes' checker is checked, equal or stricter, by porcupine on
  `SharedModel` and the compacted-error check (density of revisions excepted, false on a shared cluster).
- **Change.** Go: `RunStore`'s branch running Kubernetes' checker removed (`examples/k8s/dist/store.go`), retranslated.
  Lean: `RunStore.wp_proof` loses `wp_FailureFree`, `wp_NoForeign`, `wp_RealCheck` and the arms using them;
  `RunStore.spec`'s triple unchanged (post `True`), its docstring now names two panics; `k8s_robust_nocrash.spec`'s Lean text
  unchanged, its "What panics" header without the checker. The implication kept as an exported theorem,
  `k8s_dist.realCheck_of_shared` (`Proof/.../k8s/dist/Results.lean`): on a history the store's semantic model accepts,
  failure-free and foreign-free, `Seeded.RealCheck` never answers `Illegal`. No axiom or `sorry` added or removed.
  Supersedes K8-8's second half (`notes/k8s-dist-k8-scope.md`) and the Raw rationale of T1 for the checker (D2,
  the wire without `Raw`, awaits Upamanyu).
- **Decision.** The user, 2026-11-29 (drop Kubernetes' checker, rely on our own), via etcd-grove-03. The Go change is
  trusted text (the program): for coordinator-E's re-review for Upamanyu.
## 2026-11-29: `Client.*.specKv` -- twins of `Client.*.spec`; one spec per method `Client.*.specV` over a client view (k8s-dist K8-60)

- **Spec.** `Spec/go_etcd_io/etcd/client/v3/kubernetes/Client__{Get,List,OptimisticPut,OptimisticDelete}Kv.lean`
  (K8-24), beside the in-process `Client__*.lean` (on lean): the same Go methods, the same post, only the client
  handle, the KV names of the update and the error-soundness premise differ.
- **Defect.** Two proofs of each method (in process vs single-KV, ~same text), against "One spec per function".
- **Change** (the design `/shared/tmp/k8-59/client-design.md`, approved by the user 2026-11-29 via etcd-grove-03).
  `ClientView` (`Proof/.../kubernetes/View.lean`: `kvs`, `live`, `handle`, `kvAt`, `txnAt`) with laws `kvField`,
  `rangeLaw` (`kvGetFuture.law` with `[γ]` generalised to `kvs`, its error clause under `live`; the context-error
  disjunct of `client_range_any`'s outcome is folded in `inProc_rangeLaw`: that error has no `Is` and is no
  `EtcdError`) and `txnLaws` (K8-61: `K8sEtcd.Laws`' `kvTxn`/`txnIf`/`txnThen`/`txnElse` over the view, and
  `commit`: linkvtxn's `txn_Commit_st.law` with `txnAt` for the members' builder, registrations and `txnWriteOnce`;
  `inProc_txnLaws` at the view with `clientWriteOnce`, `kv_txnLaws` from `txnCommitKv_of`); the write specs take
  `□ W.handle` (the proof reads the `KV` field and then starts the transaction from the handle; both handles are
  persistent); `Client.*.specV` the one spec per method, with the laws as premises;
  `Client.*.wp_proofV` the one proof (from the `wp_proofKv`); `Client.*.spec` its instance at `inProcView`,
  textually unchanged (the Link's `Client.wp_*` keep their statements; callee lists change: `Client__Get:
  Client__Get+V =client.client_range_any_law_holds`); the dist `K`'s laws from `specV` at its single-KV view
  (`kv_rangeLaw` from `kvGetFuture.law`); `specKv`, their proofs and `KvLinked.lean` deleted. Untrusted; no axiom,
  sorry, exported or top-level statement changes.
- **Decision.** Approved by the user, 2026-11-29, via etcd-grove-03. Done: `Get` (K8-60); `List`, `OptimisticPut`,
  `OptimisticDelete` and the dist side (K8-61: `distEtcd_laws` from the four `specV` at `K8sEtcd.view (distEtcd …)`,
  its `kvField`/`kvTxn`/`txnIf`/`txnThen`/`txnElse` from the view's laws; `kvClientIs` deleted with the `specKv`;
  `kvGetFuture_law_holds` now in `EtcdClientDistLinked.lean`) (`notes/k8s-dist-k8-scope.md`, "Handoff K8-61").

## 2026-11-29: `callD.spec` -- a twin of `call.spec`; one general spec `call.specG`, proved once (k8s-dist K8-59)

- **Spec.** `Spec/github_com/mit_pdos/etcd_grove/examples/k8s/etcd3/callD.lean`, `callD.spec` (K8-17), beside
  `call.lean`'s `call.spec`: the same Go function `call` (`k8setcd3.go`; there is no Go `callD`), the same premises
  and post, only the write updates differ (`callPreD`'s dist families `k8sAu1D`/`k8sAuRWD` for `callPre`'s
  `k8sAu1`/`k8sAuRW`).
- **Defect.** Two proofs of one function (`call.wp_proof` 1071 lines, `callD.wp_proof` 1086, identical up to the
  families and their laws), against "One spec per function".
- **Change.** New `call.specG` (`Spec/.../etcd3/callG.lean`, as the `store.*G` specs): the write updates abstract
  families `UC` (one-shot), `UD`, `UU` (persistent) in `callPreG` (`Calls.lean`), given the laws the store's
  generic writes need (`store.CreateG.spec`'s at the driver's key and object, `RWLaws` at its delete and update
  steps); premises and post otherwise `call.spec`'s. `call.wp_proofG` (`Proof/.../callG.lean`, the former
  `callD.lean` proof with the families abstract) is the one proof; `call.wp_proof` (in process: `callPre_eq`,
  `k8sAu1_kvAu1`, `k8sAuRW_laws`) and `callD.wp_proof` (`k8s_dist.callPreD_eq`, `k8sAu1D_optPut`, `k8sAuRWD_laws`)
  are its instances, each taking `call.specG` as its one callee. `call.spec` and `callD.spec` unchanged
  (textually); `Link` (`etc/gen-link.py --k8setcd3`): `wp_call := call.wp_proof wp_callG`, `wp_callD := callD.wp_proof
  wp_callG`. Net about -1000 lines.
- **Decision.** The user (2026-11-29, via etcd-grove-03): the K8 branch's twins collapse before it lands.

## 2026-11-29: `kv.Get.specO` -- a twin of `kv.Get.spec`; collapsed to one proof (k8s-dist K8-58)

- **Spec.** `Spec/go_etcd_io/etcd/client/v3/kv__GetO.lean`, `kv.Get.specO` (K8-25), beside `kv__Get.lean`'s
  `kv.Get.spec`.
- **Defect.** A second proof `kv.Get.wp_proofO` (`Proof/.../kv__GetO.lean`) beside `kv.Get.wp_proof`, against "One
  spec per function". `specO` is the stronger (the reply owned, `rangeRespMsgO`; `spec` persists it).
- **Change.** No statement changes. `kv.Get.wp_proofO` (moved into `Proof/.../kv__Get.lean`) is the one proof;
  `kv.Get.wp_proof` is `kv.Get.spec_of_specO (kv.Get.wp_proofO ...)`, the corollary (`Spec/.../kv__GetO.lean`:
  `rangeRespMsgO_persist` under `wp_fupd`), same callees, so `Link`s are unchanged; `Proof/.../kv__GetO.lean` deleted.
- **Decision.** K8-58 on the coordinator's instruction (twin audit).

## 2026-11-29: `RunLin2.specChk` -- a twin of `RunLin2.spec`; collapsed to one proof (k8s-dist K8-58)

- **Spec.** `Spec/github_com/mit_pdos/etcd_grove/examples/lib/lintest/RunLin2Chk.lean`, `RunLin2.specChk`, and
  `RunLin2.lean`, `RunLin2.spec` (no SpecPlan counterpart).
- **Defect.** Against the rule "One spec per function; special cases are instances" (`.claude/skills/spec/
  PRINCIPLES.md`): the 2026-11-28 entry (K8-28 finding (a)) added `specChk` with a second proof
  `RunLin2.wp_proofChk` beside `RunLin2.wp_proof` (two copies of the clients' and porcupine's proof). And
  `specChk`'s post, at `Sc := S`, did not give `RunLin2.spec`'s: it said only `Linearizable S.M (histOf lops)`,
  losing that porcupine's order linearizes the history (`IsLinearization S.M (histOf lops) (List.range _)`).
- **Evidence.** `RunLin2.wp_proofChk` dropped `isLinearization_order`'s third conjunct (porcupine's order, for `Sc`).
- **Change.** `specChk`'s post on `Ok` also gives `IsLinearization Sc.M (histOf lops) (List.range lops.length)`
  (a stronger post; `RunStore`, its only direct user, reads the other conjuncts only). `RunLin2.wp_proofChk` is the
  one proof; `RunLin2.spec` is unchanged and is its corollary at `Sc := S`, `RunLin2.spec_of_specChk` (in
  `RunLin2Chk.lean`); the old `RunLin2.wp_proof` (`Proof/.../lintest/RunLin2.lean`) is deleted. `RunLin.wp_proof`
  and `k8s_etcd3.Check.wp_proof` take `RunLin2.specChk` and apply the corollary (their statements unchanged); the
  Links link `RunLin2+Chk` only (`etc/link-lean-first-{lintest,k8setcd3}.txt`).
- **Decision.** Supersedes the 2026-11-28 decision on `RunLin2.specChk` (superseded by etcd-grove-03, 2026-11-29:
  twin collapsed); done by K8-58 on the coordinator's instruction.

## 2026-11-29: the examples' server configurations' token provider, the simple one only with auth (nomode N3, milestone 2)

- **Spec.** `memberCfg` (`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/server/MemberDefs.lean`), the value
  `etcd_dist.server.serverConfig.spec`'s post names; the programs `examples/lib/etcdstart`'s `newServerMode` and
  `examples/etcd/dist/server`'s `serverConfig`. No SpecPlan counterpart.
- **Defect.** Not a false statement: the examples configured etcd's simple token provider only when the deployment
  enabled auth (`""`, the no-op provider, otherwise), so a single `NewServer.spec` (N3's milestone 5) would have to keep
  a mode-split token premise, or give auth-off callers a premise their configuration does not meet.
- **Evidence.** etcd's defaults at the pin (`server/embed/config.go:73,538-540`: `simple`, 300 s); the Go witness
  `examples/premisefix/simpletoken` (no goroutine, the same results and auth revisions with either provider while auth
  is disabled; a control that sees the keeper once enabled).
- **Change.** Both configurations set `AuthToken: "simple"`, `TokenTTL: 300` unconditionally; `memberCfg` the literal with
  them (its `if c.Auth'` gone): `serverConfig.spec`'s post claims more (proved). No axiom or exported statement reaches
  `memberCfg`; the programs of seven top-level statements change, their texts do not (`notes/nomode-n3.md`, milestone 2).
- **Decision.** coordinator-E (2026-11-28, N3 plan (1)): AuthToken simple and TTL 300 in the examples' configurations,
  with the embed citation, the Go witness and the program diff.

## 2026-11-29: the auth-on stack's start auth state `st₀`, always `srvAuthSt0` (nomode N3, milestone 1)

- **Spec.** Every declaration of the auth-on stack with the binder `(st₀ : auth.AuthState)` (140: `kvInvOn`,
  `kvInvM`, `srvKVInvsOn`, `kvCertInvOn`/`M`, `kvAppliedOn`/`LOn`/`M`, `kvNxOn`, `admStates`, `admRec`, `writeGrantG`,
  `histAu`, `authHistTie`, `grantedAt`, `grantedRes`, `reqPropOkOn`, `adminPropOk`/`Res`, `adminRecRes`, `dbImageOn`,
  `imageRestAtOn`, `certMapOkOn`, `kvRunOn`/`AtOn`, their lemmas, ...), and the four auth-on names of the KV fold's
  components, `kvModelOn`, `kvLeasesOn` (`KVAuthModel.lean`), `srvAuthAtLog` (`ProposeOn.lean`), `kvStOn`; through
  them the specs that named them (`EtcdServer.apply.specAt`, `applyEntries.specBatchAt`, `applyAll.specBatch`/`specSnapM`,
  `applyEntryNormal.spec`/`specOn`, `applySnapshot.specSnapM`, `NewServer.specG`/`specGAt`/`specGAtA`/`specR`/`specG_dist`,
  `EtcdServer.{Put,Txn,DeleteRange}.spec`, the authwork and dist examples' specs and axioms: `notes/nomode-n3.md`). No
  SpecPlan counterpart names the start state.
- **Defect.** A parameter with one value: every instance of `st₀` is `srvAuthSt0` (`auth.bump auth.bootState`), which
  N1b-2 made the fold's start (`kvFold`), so `kvModelOn γk srvAuthSt0` is `kvModel γk` (N2's (a)-2, deferred to N3).
- **Evidence.** The rewrite is mechanical (`notes/nomode-n3/drop_st0.py`: it deletes an application's argument only
  when it is `st₀`, `srvAuthSt0`, `(auth.bump auth.bootState)` or `_`, and reported none other); each changed
  definition is its old body at `st₀ := srvAuthSt0`; the four renamed ones are the fold's components by `rfl`
  (`kvModelOn_merged`, `kvLeasesOn_merged`, `srvAuthAtLog_merged`, `kvStOn_merged`, `KVAuthModel.lean`).
- **Change.** `st₀` dropped; `kvModelOn γk st₀` → `kvModel γk`, `kvLeasesOn γk st₀` → `kvLeases γk`, `srvAuthAtLog γk st₀`
  → `kvAuth γk`, `kvStOn γk st₀` → `kvModelSt γk`. Every statement claims the same (the trusted-visible ones, with the
  axioms that reach them: `notes/nomode-n3.md`, milestone 1).
- **Decision.** coordinator-E (2026-11-29, #24): N2's (a)-2 folded into N3; vocabulary `Serve_dist` reaches moves only
  claim-the-same, with the equivalence stated.
- **Narrowed statement.** `apply_kv_entry_pre_on` (`etcdserver/Results.lean`, an exported restatement with no callers)
  was stated `∀ (st₀ : auth.AuthState)`; its vocabulary no longer takes a start state, so it is now stated at
  `st₀ = srvAuthSt0` only, the one instance anything used. Weaker by the letter; approved by coordinator-E under
  Upamanyu's delegation (2026-11-29, #24: an exported `Results` lemma, no top-level statement involved, the pattern of
  the N1b narrowings).

## 2026-11-29: `kvModelM` -- the auth mode's KV model, two names for one model since N1b-2 (nomode N2)

- **Spec.** `kvModelM` (`KVModelM.lean`) and the definitions written in it: `kvLogsOkM` (`ServerOnDefs.lean`), `kvLogAtM`,
  `kvNx` and the store laws (`KVStoreApi.lean`), the read side (`rangeReadOkM`, `txnReadOkM`, `rangeErrAt`,
  `rangeReadOkA`, `srvRevLbA`, `rangeAnsOkM`, `txnReadAnsM`), the snapshot path (`snapWalkPost`, `srvSnapAppliedG`,
  `SnapImageFactsOn`, `EtcdServer.applySnapshot.specSnapM`). No SpecPlan counterpart names the mode's model.
- **Defect.** A mode-indexed twin with no content: `kvModelM on γk L` is `kvModel γk L` at `false` and
  `kvModelOn γk srvAuthSt0 L` at `true`, which N1b-2 made `kvModel γk L` by definition.
- **Evidence.** `kvModelM_merged` (both cases `rfl`, kept in `KVModelM.lean`). Trusted reach: `kvModelM`/`kvLogsOkM`
  are reached by six axioms, `EtcdServer.monitorClusterVersions.wp_proof`, `EtcdServer.monitorStorageVersion.wp_proof`,
  `EtcdServer.rangeStream.wp_proof`, `EtcdServer.leaseTimeToLive.wp_proof`, `etcd_noOtherRefusal`,
  `etcd_dist.Serve_dist.wp_proof`: each claims the same (the definitions are equal at every mode).
- **Change.** `kvModelM` deleted; every use names `kvModel` (`kvLogsOkM`: `L = kvModel γr.kv A`). No
  `Results`/`*Linked`/`TopLevel*` statement changed but the client's `readQ_of_ansM`, where `kvModelM on` appeared
  literally (`notes/nomode-n2.md`).
- **Decision.** coordinator-E (2026-11-29, #24): N2 is this item alone. Deferred by the same decision: the 193 renames
  and dropping `st₀` from the auth-on stack ((a)-2: equivalent, but reached by the same axioms, `Serve_dist` among
  them) and the one lease table over the fold (`appliedTableM`/`srvRest*M`/`imageLeasesAtM`, item 5: equal only on
  logs with no `AuthEnable`; eleven `etcdserver` Results reach it) to N3; `kvStM` (item 3: auth off has no lease
  table; `isServerReadM` and the client's `readQ_of_ansM`) and `logShapeM` (item 4: auth off excludes admin entries)
  to N3/N4.

## 2026-11-28: a comparison's unused operand and a request permission's unknown fields left free by the heap predicates (nomode N1b-4, axiom review)

- **Spec.** `compareUnionAt` (`Proof/go_etcd_io/etcd/client/v3/InvCmp.lean`, in `compareAt`/`cmpAt` and the
  server's `txn.compareIs`, so in `txnRequestIs`, `internalRaftRequestIs`, `txnReqAt`, `txnObjAt`); `auth.ownPermW`
  (`Proof/go_etcd_io/etcd/server/v3/auth/Buckets.lean`, in `roleGrantPermissionReqIs`, so in
  `internalRaftRequestIs`); through them `proto.MarshalIRR.spec` and `pbutil.MustUnmarshalMessage.spec`.
- **Defect.** `compareUnionAt` fixed only the operand the target reads (`val` for VALUE, `num` otherwise), so one
  heap held two models differing in the other; `MarshalIRR`'s exact decoding (`irrDecode bs = some rq`) then gave
  `False` (two Marshals of one heap are equal bytes). Pre-existing on `lean` (no range end involved). `ownPermW` let
  a permission's `unknownFields` hold any bytes, which `Marshal` copies verbatim: a record of field 2 re-decodes as
  the key, invalid bytes fail the decode the axiom promises (condition C1).
- **Evidence.** `notes/axiom-review/n1b4-marshalirr.md` and `n1b4-marshalirr-gotest/` (Go: equal bytes for two
  models; `SetUnknown` attacks).
- **Proposed change.** `compareUnionAt` pins the unused operand (`.value`: `⌜m.num = W64 0⌝ ∗ …`; numeric targets:
  `⌜m.val = []⌝ ∗ …`; `CmpModel.wireNorm`); `ownPermW` gains `⌜ufWire permSchema ub⌝` (valid wire format, no record
  the schema consumes: what protobuf-go's decoder leaves; a nil premise instead would make `MustUnmarshalMessage`'s
  post claim no unknown fields, false of Go). Producers prove both: the client builders (`cmpKeyM`, `compareM`
  zero the unused operand), the gRPC stores (from the sender's `send`, `comparesAt_wireNorm`; `ufWire_nil`),
  `ownPermS_W`. Fifteen Results/linked statements get a stronger premise, a **representation pin, no semantic
  change** (a heap meeting the old premise at a model meets the new one at that model with its unused operands
  zeroed, which no evaluation reads): `client_txn_end_to_end`, `client_txn_any` (`client/v3/Results.lean`),
  `client_txn_on` (`client/v3/ResultsOn.lean`), `reqOp_of_requestOp`, `txnReq_of_requestIs`
  (`client/v3/Results.lean`), `txn_applied`, `txn_readonly` (`etcdserver/Results.lean`), `txn.txn_runTxn`,
  `txn.txn_serializable_iff`, `txn.compareToPath_txnPath` (`etcdserver/txn/Results.lean`), `v3rpc.txn_end_to_end`,
  `v3rpc.txn_end_to_endM` (`api/v3rpc/Results.lean`), `work_commit`, `then_commit_nested_refused`
  (`examples/lib/authwork/WorkCallsLinked.lean`), `txn_Commit_st` (`examples/lib/txnwork/CallsLinked.lean`). No
  `TopLevelRobustness` statement reaches either predicate; no Results text changes. Before/after:
  `notes/nomode-n1b.md`, "N1b-4", "The axiom review's fix".
- **Decision.** Option 1 (the pin) and C1 as `ufWire` approved by coordinator-E (2026-11-28, #24; delegated by
  Upamanyu for the fifteen statements); a fresh axiom re-review follows.

## 2026-11-28: a one-byte `"\x00"` range end excluded from every KV spec (`noZeroEnds`, `irrNoZeroEnd`, `txnNoZeroEnd`) (nomode N1b-4)

- **Spec.** `Spec/google_golang_org/protobuf/proto/MarshalIRR.lean` (`proto.MarshalIRR.spec`'s post: the decoded
  request is the request only under `irrNoZeroEnd`, via `irrWireOf`); the request predicates
  (`Proof/.../etcdserver/txn/Requests.lean`: `rangeRequestIs`, `deleteRangeRequestIs`, `compareIs`); the auth
  checks' range end (`apply/AuthClass.lean`: `authEndOf`); the model's log (`KVAuthModel.lean`: `plainEntryOn`'s
  `noZeroEnds`; `KVAuthModelDefs.lean`: `noZeroEnds`); the proposers and server rows (`ReqOn.lean`,
  `ProposeOn.lean`, `InvRequest.lean`, `ServerKV.lean`, `ServerKVOn.lean`: `irrNoZeroEnd`, `txnNoZeroEnd`); the
  server specs `EtcdServer.DeleteRange.spec` (`irrNoZeroEnd → op' = op`), the gRPC layer's
  `txnShape_of_check`/`txnKeysNodup_of_check` (`txnOpsNoZeroEnd`); the client specs `kv.Delete.spec`
  (`rangeEnd ≠ [W8 0]`), `kv.Do.spec` (`doRunOk`'s delete arm), `txn.Commit.spec` (`txnNoZeroEnd`).
- **Defect.** The model read a non-`nil` empty `RangeEnd` and the one byte `"\x00"` as the same value `[0]`
  (`txn.rangeEndOf`), and the auth checks' end as either (`authEndOf`: `e = m ∨ (e = [] ∧ m = [0])`). protobuf-go
  turns the former into `nil` on the wire, and the auth checks read it as a point, so a request whose model end is
  `[0]` neither survives the wire (`irrNoZeroEnd`) nor has a determined verdict (`noZeroEnds`): every spec excluded
  the range end `"\x00"`, which Go accepts and treats as from-key everywhere (`mkGteRange`, `isOpenEnded`,
  `watch.go`). A proof-only premise on requests Go accepts (D2), and the client's `WithFromKey` deletes and
  transactions with from-key operations were out of every spec.
- **Evidence.** `notes/axiom-review/n1b4-gotest/` (protobuf-go v1.36.12, the fork's `etcdserverpb`): every
  `RangeEnd` of an `InternalRaftRequest` (its `Range`, `DeleteRange`, a transaction's compares, operations and a
  nested transaction's) round-trips, an empty one (`nil` or `[]byte{}`) to `nil`, `"\x00"` to itself; an explicit
  zero-length `range_end` field decodes to `nil`. SpecPlan's `endsOk` (`SpecPlan/.../etcdserverpb/Api.lean`,
  `apply/Api.lean`: the request predicates carry `es = slice.nil ∨ ebs ≠ []`).
- **Proposed change.** The three request predicates carry `esl = slice.nil ∨ e ≠ []` (`txn.endOk`), which the
  decode boundaries give (the gRPC stores' `treeWp_bytes`: an empty slice is `nil`; `pbutil.MustUnmarshalMessage`'s
  `internalRaftRequestIs`, whose meaning grows by it: true of protobuf-go, the witness above); a request the program
  allocates itself (`restart*`'s `rangeRequestIs_alloc`) shows it (its `RangeEnd` is `nil`). Then the model's end is
  the slice's contents, `authEndOf` is equality for every in-process check, and `proto.MarshalIRR.spec`'s post
  decodes to the request itself (`irrDecode bs = some rq`, no `irrWireOf`). `noZeroEnds`, and the premises
  `irrNoZeroEnd`/`txnNoZeroEnd`/`rangeEnd ≠ [W8 0]` of every proved statement, are deleted; the gRPC layer's
  `txnShape_of_check`/`txnKeysNodup_of_check` lose `txnOpsNoZeroEnd` (`check_gives_nodup` without
  `noFromKeyDelL`: the fork carries etcd-io/etcd#22395, `delIvl` reads a from-key delete as `[k, +∞)`).
  Exceptions: `irrNoZeroEnd`, `txnOpNoZeroEnd`, `txnOpsNoZeroEnd`, `txnNoZeroEnd`, `irrWireOf` and `authEndOf`'s
  disjunction stay as definitions for the etcd_safe lead's `_dist` axioms (`TxnCommitOnDist`'s `txnNoZeroEnd`,
  `KVDeleteOnDist`'s `≠ [W8 0]`, the admin `_dist` posts' `adminRepliedD` and `KV_GetOn_dist`'s `readAuthedD`),
  moved out of the trusted file. Strengthening everywhere; one trusted text change (`MarshalIRR`'s post, stronger,
  and `MustUnmarshalMessage`'s through the predicates), no new axiom or top-level premise. Before/after:
  `notes/nomode-n1b.md`, "N1b-4".
- **Narrowed conclusion.** `apply_kv_entry_pre_on` (`etcdserver/Results.lean`, restating `kv_entry_pre_on`) no
  longer concludes `noZeroEnds rq`: the log no longer keeps it. An exported Results lemma, not a top-level theorem;
  the only premise that consumed it is gone; the same as N1b-1's `kvShapeAll rq` drop there.
- **Decision.** Decided by Upamanyu (D2, 2026-11-27: no premise that only simplifies proofs); staged by the
  coordinator as N1b-4 (2026-11-28). Three decisions of the finished stage, by coordinator-E (2026-11-28, #24):
  (1) the trusted text (`proto.MarshalIRR.spec`'s post; `pbutil.MustUnmarshalMessage.spec`'s, through the request
  predicates) approved, conditional on an independent axiom review; (2) `apply_kv_entry_pre_on`'s narrowed
  conclusion (above) approved; (3) `txn.Count.spec`'s added premise (the end `nil` or non-empty) approved: `Count`
  has no caller.

## 2026-11-28: the auth-on KV model's verdict (`kvGranted`, `leaseOk`) is the coverage, exact only on `reqShape`; the log and every auth-on spec ask the shape (nomode N1b-1)

- **Spec.** The model (`Proof/.../etcdserver/KVAuthModelDefs.lean`: `kvGranted`, `leaseOk`, `kvDet`;
  `KVAuthModel.lean`: `plainEntryOn`, `entryDetOn`, so `kvInvOn`'s `plainLogOn`/`detLogOn`); the apply thread's
  latest-state specs (`apply/AuthLatest.lean`: `granted1`, `shapedL`, `leaseShapedL`; `apply.*.specL` of `Range`,
  `DeleteRange`, `Put`, `Txn`, `LeaseRevoke`, `checkLeasePuts*`, `checkPutAuth`, `checkTxnPermission`,
  `CheckTxnAuth`, `dispatch.kvSpecL`, `uberApplier.Apply.kvSpecL`, `Apply.kvSpecL`, `applierKVL`, `uberKVC`:
  `kvShapedL`, `shapedMay`); the proposers' permits (`ReqOn.lean`: `reqPropOkOn`, `putPermitOn`'s non-empty key,
  `deletePermitOn`, `txnPermitOn`, `txnPermitM`); the server's request rows (`ServerKVOn.lean`: `kvReqShape` in
  `kvDepPreOn`/`kvDepPreM`/`kvDepPreML`); the client's gRPC specs with auth on (`KVServiceOn.lean`:
  `etcdDeleteSpecOnW`, `etcdTxnSpecOnW`, `etcdDeleteSpecMW`, `etcdTxnSpecMW`; `client_delete_on`'s `key ≠ []`,
  `client_txn_on`'s `hsh`, `etcdDeleteSpecV_M`'s `hsh`); the watch registration (`InvWatchStream.lean`:
  `watchAuthed`'s `reqShape`).
- **Defect.** The model's verdict was the coverage `auth.covers`, which is Go's verdict (`auth.coversX`, X-a3)
  only on `auth.reqShape` (non-empty key; point, open-ended or proper range) in a state with valid ranges. So the
  mode-`on` log had to keep every check of that shape (`plainEntryOn`'s `kvShapeAll`, `detLogOn`'s `kvDet`), and
  every proposer and client spec with auth on asked it of the request: a proof-only premise on requests Go
  accepts (an empty or inverted range, an empty key), against D2 (Upamanyu, 2026-11-27: no shape premise; the
  model correct for every request Go accepts).
- **Evidence.** X-a3 (`notes/nomode-x.md`): `coversX` is a function of the auth state for every request; the
  bridges `coversX_iff_covers`, `coversX_emptyKey`, `coversX_point_of_not_lt`.
- **Proposed change.** `kvGranted` and `leaseOk` over `auth.coversX … = true` (Go's verdict, every request);
  `granted1` likewise; `permVerdictL_granted` without its `reqShape` premise (`permVerdictL_iff`'s exactness);
  `kvDet` deleted and `entryDetOn` only the admin determinacy; `plainEntryOn` without `kvShapeAll`; `shapedL`,
  `leaseShapedL`, `shapedMay`, `kvShapedL` and every premise of them deleted; the permits, rows, gRPC specs and
  client results above without the shape (`kvShapeAll`, `reqShape`, and `putPermitOn`'s/`client_delete_on`'s
  non-empty key, which only the shape needed); `watchAuthed` without `reqShape` (`watch_permitted_covers` through
  the new `granted_covers`: Go's verdict covers every key of the range, for every request). Exceptions:
  `reqShape`/`kvShapeAll` stay as definitions for the etcd_safe lead's `KV_DeleteOn_dist`/`Txn_CommitOn_dist`
  axioms (their premises, removed at N5) and the authwork example's dist path that discharges them. Strengthening
  everywhere but `apply_kv_entry_pre_on` (`etcdserver/Results.lean`), whose conclusion loses `kvShapeAll rq`: the
  log no longer carries it. No axiom, no top-level premise added. Before/after: `notes/nomode-n1b.md`.
- **Decision.** Decided by Upamanyu (D2, 2026-11-27); staged by the coordinator as N1b-1 (2026-11-28).

## 2026-11-27: `kvEntryOn` (the auth-aware KV model) -- an admin field beside a KV field drops the KV op (D1)

- **Spec.** `Proof/go_etcd_io/etcd/server/v3/etcdserver/KVAuthModelDefs.lean`, `kvEntryOn` (and its
  relational twin `outcomeOn`, `KVApplyOn.lean`; the recorded-entry predicate `admEntry`): the model
  `kvInvOn`, `writeAuD` and the `*On_dist` axioms are written over.
- **Defect.** A request with an admin field and a KV field (`needAdminPermission = true`, `dispatchKind
  = .put`, ...) takes the admin branch, so the model drops the put. Go (`authApplierV3.Apply`,
  `server/etcdserver/apply/auth.go:43-58`) checks `IsAdminPermitted`, then dispatches the first set
  field: the put is applied. Today's log premises (`adminKindOk`) exclude such entries, so no proof is
  wrong, but the model is not Go's for every request Go accepts.
- **Evidence.** `apply.dispatchKind` (`apply/InvRequest.lean:276`) vs `apply.needAdminPermission`
  (`:319`); the scoping `~/coordinator-notes/plans/nomode-packet.md`, section 2.
- **Proposed change.** `kvEntryOn`: refuse (state kept) when `needAdminPermission ∧ ¬ adminOk`, at
  any index (the check runs before `dispatch`, whatever `shouldApplyV3`); take the admin step only above
  `c₀` and for a kind `dispatch` applies as an admin step (`adminDispatchKind`); otherwise the KV
  branches as today. `outcomeOn` and `admEntry` follow (`admEntry`'s `needAdminPermission rq = true`
  becomes `adminDispatchKind (dispatchKind rq) = true`). On every log today's premises admit the model's
  value is unchanged (an admitted admin entry is of an admin kind, `adminDispatchKind_of_adminKindOk`;
  a refused one kept the state through `adminNext_refused`). No top-level statement changes.
  Before/after text: `notes/nomode-n1.md`.
- **Decision.** Accepted (the user, through the coordinator, 2026-11-27: D1); independent review of
  the before/after pending.
## 2026-11-28: `walFiles` / `walRecs` -- admit histories with a saved commit above the last index, where Go's `ReadAll` differs from the model (C1)

- **Spec.** `walRecs` and `walFiles` (`Proof/go_etcd_io/etcd/server/v3/storage/WalRecs.lean`), through `srvFiles`
  the pre of `bootstrapRestartContract` (`etcdserver/InvRestart.lean`), the statement of the interim axiom
  `bootstrap.wp_proofRestart` (`Spec/.../etcdserver/bootstrapRestart.lean`) on branch `etcd-safe-rule41rm/2026-11-27`.
- **Defect.** `walRecs`' `Save` law (`walRecs_saveAU`) takes any hard state, so `walRecs`, and from it `walFiles`
  (`walRecs_closeAU`), admit WAL histories where some prefix has its commit above its last index (`walCommitLe`
  false). On those the eager fold and `walRead` agree and `walReadFacts σ` holds, yet Go's restart read
  (`ValidSnapshotEntries`, the newest record, `Open`, `ReadAll`) returns other entries than `σ`, so `bootOkR`'s
  `σ` (`wal.restartOk`'s `walRecs h σ`) is false of Go there. Not reachable: in the verified programs the only
  writer is raft's node loop through `isWalStorage`'s `Save`/`SaveSnap` laws, and raft keeps
  `committed ≤ lastIndex` in every `Ready`; `walFiles`/`walRecs` are `@[no_expose]`, and Go's `bootstrap` is
  unexported. The axiom's soundness rests on that invariant of the producer, which no statement records.
- **Evidence.** The fresh review of `bootstrap.wp_proofRestart` after walfiles-fold
  (`~/coordinator-notes/plans/review-bootstrap-restart-postDELTA8.md`, verdict sound with condition C1). Its
  differential test `TestBrrDifferential` (copy: `~/coordinator-notes/plans/review-bootstrap-restart-postDELTA8.walread_diff_test.go.txt`,
  run in a scratch copy of the fork's `server/storage/wal`): of 100000 random histories the Lean write laws admit,
  29036 kept (eager fold = `walRead`, `walReadFacts`), 4 mismatches, every one with `walCommitLe` false; with only
  `walCommitLe` histories, 7350 kept, 0 mismatches. Minimal counterexample (`TestBrrMinimal`):
  1. `Save(hs{T1,C1}, ents 1..6)`;
  2. `SaveSnapshot(3)` (above commit 1: the model clears the entries);
  3. `Save(hs{T1,C4}, [])` (commit 4 above the last index 3);
  4. `SaveSnapshot(4)`.
  The model and `walRead` give base 4, no entries, commit 4; Go reads `err = nil`, commit 4, entries `[5 6]` (it
  clears entries only at the start record 4, not at the earlier record 3). Not an etcd history: raft never
  persists step 3. It is our spec gap, not a Go bug (no `issues/` or `nonissues/` file).
- **Proposed change.** `walRecs` carries `walCommitLe` (or `WalEnc.walReadsBack`, the premise of the proved
  real-WAL read `readAllFold_zero_eq`), and `walFiles` with it through `walRecs_closeAU`; WAL `Save`'s spec
  (`walRecs_saveAU`) requires the hard state empty or its commit ≤ the last index after the save, which the raft
  driver supplies (raft's `Ready` invariant). The constraint goes on the producer, not into a new law.
- **Decision.** Land rule41rm with C1 recorded (`bootstrap.wp_proofRestart`'s docstring, `notes/audit.md`;
  approved by the etcd_safe lead under Upamanyu's delegation, 2026-11-28); the follow-up is owned on the walfiles line.

## 2026-11-28: etcd's table `etcdSvc`, the KV `_dist` contracts and `isKv`'s dup clause -- a remote member cannot supply `noRefusalAt`; the table is opaque (stage B′)

- **Spec.** `etcd_dist.etcdSvc` (`Proof/.../examples/etcd/dist/S2Interim.lean`, trusted), `Serve_dist.spec`
  (`Spec/.../dist/ServeDist.lean`, meaning only), the axioms `KV_{Put,Get,Delete,Compact}_dist`,
  `Txn_Commit_dist` and the theorems `Client_{Put,Get}_dist` (`Spec/.../dist/*.lean`), the client's `isKv`
  (`Proof/go_etcd_io/etcd/client/v3/KVService.lean`, the vocabulary of `kv.Put.spec`, ...) and its write path
  (`kvReqPre`, `txnReqPre`, `reqPre`, `modePre`: `InvKVConn.lean`, `InvTxnBuilder.lean`), and the internal specs
  `checkCompactRev.spec`, `watchShare` (`RunWatch.spec`, `RunCache.spec`), `client_{Get,List}_dist.law`.
- **Defect.** Across machines the client's KV calls were five interim axioms, because `etcdSvc` had no law and
  `isKv`'s at-most-once clause asked for `noRefusalAt` (opaque; only the in-process `etcd_noRefusal` gives it).
- **Evidence.** `notes/etcdsvc-plan` (coordinator, stage B′), `notes/grpc-nr-e.md` (E: `GrpcEntry.nr`,
  `isGrpcRpcsNR`); the users of the five axioms (`notes/etcdsvc-b.md`).
- **Proposed change.** `etcdSvc` defined: with `Γ.auth = false`, the KV methods at stage A's view specs, flagged
  `nr`; every other entry the new opaque `etcdSvcRest` (no law). `isKv`'s clause becomes `kvDupNR dup addrs`
  (`noRefusalAt` at every endpoint, or flagged `Put`/`DeleteRange`/`Txn` entries at every endpoint), carried by
  the write path to the interceptor's proof. `isKv_of_kvClientAt` proves `kvClientAt ⊢ isKv api Γ.kv false` for
  an auth-off view; the five axioms and two theorems are deleted, their users re-proved over the client specs.
  `checkCompactRev.spec`, `watchShare` and the Get/List laws gain `Γ.auth = false` (their users had `KV_Get_dist`/
  `KV_Compact_dist`, which took no auth premise; every start's view has auth off). `Serve_dist`'s statement is
  unchanged; it now claims an auth-off member's KV handlers never refuse (`grpcRunNRMd`): the auth store stays
  disabled, the member is a voter (`notes/etcdsvc-b.md`). No top-level statement changes. Net −5 axioms.
- **Decision.** Approved design B′ (coordinator, 2026-11-27; the guard `Γ.auth = false` approved as interim,
  removed at N4). Trusted text drafted on `etcdsvc-b/2026-11-27`; landing waits for Upamanyu's review.
## 2026-11-28: `walFiles` (hence `srvFiles` and `bootstrapRestartContract`) -- the files' records are only what a restart reads, not the history's eager fold

- **Spec.** `walFiles` (`Proof/go_etcd_io/etcd/server/v3/storage/WalRecs.lean`), the WAL part of `srvFiles`
  (`etcdserver/InvRestart.lean`), the pre of the trusted premise `bootstrapRestartContract` of
  `etcd_robust_single_process` (`etcd_restartN.premises`, `etcd_restart1.premises`).
- **Defect.** Vacuous premise (false statement). The pre fixes `σ` by `walRead (walSrvHist d.H) = some σ` (the
  snapshot records above the saved commit dropped); the post (`bootOkR` → `wal.restartOk` → `walOpened` →
  `walRecs h σ`) asks for the eager fold `walFoldChkFrom walFresh (walSrvHist d.H) = some σ`. They differ on a
  WAL ending with a synced snapshot record above the commit: `Save(commit 5, entries 1..5)`, `SaveSnapshot(3)`,
  `SaveSnapshot(10)`, `Close`; `bootstrap` returns `nil` on it and no post state exists, so the premise is
  false and the theorem vacuous.
- **Evidence.** `notes/axiom-review/bootstrap-restart-eagerfold.md`; the review `/shared/tmp/efr/report.md`
  (2026-11-28); Go: `examples/axiomcx/restarteagerfold` (the WAL read, `err = nil`, commit 5, entries `[4 5]`)
  and `examples/axiomcx/restarteagerfoldboot` (a real member's files with such a record, restarted by
  `embed.StartEtcd`: ready).
- **Proposed change.** `walFiles`' pure fact gains the conjunct `walFoldChkFrom walFresh (walSrvHist d.H) =
  some σ` (only that: not DELTA-8's `σ.b ≤ σ.commit` variant). The producer `walRecs_closeAU` already has it
  (its `hf.1`); no consumer unfolds `walFiles`. etcd's graceful runs never write the excluded files (the note's
  (d)). No axiom or `sorry` moves; the statement of `etcd_robust_single_process` changes only through
  `walFiles`.
- **Decision.** Accepted (coordinator-E, #50, 2026-11-28 01:31Z, under Upamanyu's delegation); applied on
  branch `walfiles-fold/2026-11-28`.

## 2026-11-27: grpc's service table -- no way to say "this method never refuses" except the opaque `noRefusalAt`

- **Spec.** `GrpcEntry` (`Proof/google_golang_org/grpc/InvGrpcWire.lean`), `grpcServesEnt` (`InvGrpcRun.lean`),
  `grpcInvokerOk` (`InvGrpc.lean`; `ClientConn.Invoke`'s axiom), `grpcDecOk` (`InvGrpcBase.lean`; `Server.Serve`'s).
- **Defect.** Too weak for a user: the only route from a server to the client's "not a refusal" is the per-address
  opaque `noRefusalAt` (with `etcd_noRefusal`, `grpcSrvAtLis`), so a table that is a definition (`etcdSvc`, stage B′)
  cannot carry the fact, and its five KV `_dist` axioms stay.
- **Evidence.** `notes/grpc-nr-e.md`; the packet `etcdsvc-grpc-nr-packet` (option E).
- **Proposed change.** `GrpcEntry.nr : Bool`; `grpcSvcNRAt`/`isGrpcRpcNR`/`isGrpcRpcsNR`; `grpcServesEnt`'s unary clause
  gives `grpcRunNRMd` (the run contract plus "nil or not a refusal") for a flagged entry; `grpcInvokerOk`'s error arm
  gains `isGrpcRpcsNR addrs method -∗ ⌜d ∉ refusalDescs⌝`; `grpcDecOk`'s error arm gains `notDescIn refusalDescs`.
  Every existing entry unflagged. No top-level statement changes.
- **Decision.** Accepted (the user, option E, 2026-11-27); trusted text, lands after the coordinator's check.

## 2026-11-25: the antithesis harness's `CfgOk` -- `0 ≤ MaxDelay` goes with the delay (#33 S4)

- **Spec.** `Proof/.../raft/antithesis/HarnessDefs.lean` (`CfgOk`, `defaultCfg`, `clusterRO`), the premise
  of `Spec/.../raft/antithesis/RunCluster.lean`; `Cluster__isolate.lean`, `Cluster__isolatedNow.lean`
  (removed); the headers of `Cluster__send.lean`, `DefaultConfig.lean`, `RunCluster.lean`.
- **Defect.** None in the spec: the Go program lost the knobs it was about (the robustness review's items
  4, 5, 7, 8: no per-message delay, drops or isolator; an unbounded proposer).
- **Evidence.** `send` no longer calls `below(uint64(MaxDelay) + 1)`; `Config` has no `MaxDelay`,
  `Cluster` no `isoMu`/`isolated`.
- **Proposed change.** `CfgOk cfg := cfg.Nodes' = W64 3 ∧ 0 < sint.Z cfg.Tick'`; `clusterRO` without the
  mutex; `defaultCfg` the three remaining fields. `RunCluster.spec`, `Main.spec`, `Cluster.send.spec`
  unchanged but for their headers. No SpecPlan counterpart.
- **Decision.** Applied (the S4 lead's brief: spec changes that only drop what the removed knobs needed).
## 2026-11-27: `bootstrap.specDist` and the dist member specs -- the 64-member cap is below the single-process theorems' 1000

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapDist.lean` (`bootstrap.specDist`, the interim axiom
  `bootstrap.wp_proof_dist`'s statement); `Spec/.../examples/etcd/dist/server/ConfigOf.lean` (`ConfigOf.spec`),
  `Spec/.../examples/etcd/dist/client/NodeMain.lean` (`NodeMain.spec`); the deployment bound `typed.maxMembers`
  (now in `Proof/.../examples/etcd/dist/MaxMembers.lean`) and Go's `deployment.MaxMembers`. No SpecPlan counterpart.
- **Defect.** Too weak for rule 41 (the multi-machine `etcd_safe_nocrash` subsumes the single-process theorems, which
  reach 1000 members): the axiom's premise `GMap.size U.initMap ≤ 64` capped every deployment at 64 members.
- **Evidence.** `bootstrap.spec` (#34) allows `2 ^ 58` entries (`bootGo.initMapOk`), and
  `etcd_dist.bootstrap.specDist_of_spec` derives `specDist` without the cap; every other bound is arithmetic at 1000
  (`initMapOk`'s joined-URL total 1000 * 300 < 2 ^ 61, `peersMax = 2 ^ 20`, `clusterAllocN`'s receipts, `ConfigOf`'s
  `append`); Go: `TestWellFormedMaxMembers` (`examples/etcd/dist/dist_test.go`).
- **Proposed change.** The premise becomes `GMap.size U.initMap ≤ etcd_dist.typed.maxMembers`, `typed.maxMembers = 1000`
  (= `deployment.MaxMembers`); `ConfigOf.spec`'s and `NodeMain.spec`'s literal 64 become `typed.maxMembers`.
- **Decision.** Accepted (Upamanyu, 2026-11-27, rule 41 item 2, via the etcd_safe lead); applied on
  `etcd-safe-rule41/2026-11-27`; the axiom's delta review survives (`notes/axiom-review/bootstrap-dist.md`, 2026-11-27).

## 2026-11-26: `EtcdServer.leaseTimeToLive`'s contract owns no reply keys (F7 fork, SPECULATIVE)

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__leaseTimeToLive.lean`
  (`EtcdServer.leaseTimeToLive.spec`, the trust-base contract `axiom EtcdServer.leaseTimeToLive.wp_proof`);
  no SpecPlan counterpart (the plan's `LeaseTimeToLive` is the entry point's). Branch
  `etcd-safe-f7-fork/2026-11-26` only.
- **Defect.** Too weak for its caller at the fork `d26dd5da6` (`notes/etcd-dist-f7-fork.md`): the success arm owns
  `resp ↦ w` and the header but nothing of `w.Keys'`, and `LeaseTimeToLive` now passes `resp.Keys` to
  `checkLeaseTimeToLiveKeys`, which hands each key to `IsRangePermitted` (pre `key ↦*{dk} k ∗ ⌜sint.Z key.len
  < 2 ^ 63 - 1⌝`). No proved callee gives the bytes: `leaseTimeToLive` and `leasehttp.TimeToLiveHTTP` (the
  follower's decode) are names-only, and no other fact in scope mentions `w.Keys'`.
- **Evidence.** The fork's body (`v3_server.go:719-725, 733-757`); `EtcdServer.LeaseTimeToLive.wp_proof` cannot
  take the keys' ownership at the call. Go: the leader's reply builds `kbs := make([][]byte, len(ks))`,
  `kbs[i] = []byte(ks[i])` (fresh); a follower's is decoded by protobuf-go v1.36.12's `consumeBytesSlice`
  (`internal/impl/codec_gen.go:5568-5580`, `append(emptyBuf[:], v...)`: a copy, no `AliasBuffer` case), checked
  by `notes/etcd-dist-f7-fork/unmarshal_alias_test.go` (PASS at the fork).
- **Proposed change.** The success arm gains one conjunct, ownership only (nothing about which keys):
  `(∃ kbs : List GoSlice, w.Keys' ↦* kbs ∗ [∗list] kb ∈ kbs, ∃ k : List w8, kb ↦* k ∗ ⌜sint.Z kb.len < 2 ^ 63 - 1⌝)`.
  `EtcdServer.LeaseTimeToLive.spec` (proved) then gains, with `v.Keys'`, the keys' ownership and a second
  `leaseCheckFrom` over the returned keys; its callers keep their proofs (a stronger post).
- **Decision.** Approved speculatively by the lead and the coordinator (2026-11-26) for this branch only, with
  a delta review (`notes/axiom-review/f7fork-leasettl-keys-contract.md`); pending Upamanyu's decision on F7.

## 2026-11-26: F7 dist client dispatch (`NodeMain`, `MainReady`, `MainDeployment`, `Orchestrator`) -- W-6's contract gaps (rotation, instances)

- **Spec.** `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/NodeMain.lean` (`NodeMain.spec`),
  `.../client/MainReady.lean` (`MainReady.spec`), `.../client/MainDeployment.lean` (`MainDeployment.spec`),
  `.../client/Orchestrator.lean` (`Orchestrator.spec`). No `SpecPlan/` counterpart (Lean-first dist harness).
- **Defect.** (Gap 2, rotation) `NodeMain.spec` gave the client machine's share at the endpoints rotated by `c`
  (`wlNodeShare w c addr (rotateL epsL c)`, `plainEndpoints (rotateL epsL c)`), but `NodeMain`'s auth arm hands
  `principalOp` the endpoints unrotated, so the auth arm's share (`authNodePre addr eps`) could not be stated at the
  endpoints it is used at. (Gap 3, instances) `MainReady.spec`, `MainDeployment.spec`, `Orchestrator.spec` did not
  bind the `errors`/`fmt`/`rpctypes` `Assumptions` instances that the auth arm's callees (`MainReadyAuth.spec`,
  `RunAuth.spec`) bind, so the auth arm could not be linked under them.
- **Evidence.** `notes/etcd-dist-f7.md`, "Handoff W-6" (the three contract gaps) and "Handoff RL-1".
- **Proposed change.** (Gap 2) `NodeMain.spec`'s share is `wlNodeShare w c addr epsL` and its pure premise
  `plainEndpoints epsL` (endpoints unrotated); `wlNodeShare` rotates by `c` in its kv and writer arms and its kind-5
  arm is `authNodePre addr eps` (`NodeMain.wp_proof` takes `NodeMainAuth.spec`, linked in `DispatchLinked` by
  `wp_NodeMainAuth`). (Gap 3) the three specs bind `[errors.Assumptions] [fmt.Assumptions] [rpctypes.Assumptions]`
  after `[ρ]`; `AdequacyClient.orchBoot` binds them, discharged from `EtcdBootNCAt`'s. `etcd_safe_nocrash` and
  `etcd_robust_nocrash.spec` unchanged.
- **Decision.** Accepted: approved by lead 2026-11-26 (branch `etcd-safe-f7-rlog`).

## 2026-11-26: F7 auth-on dist drafts -- free auth names `A` let a caller refute every member-local success arm

- **Spec.** `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/AuthViewDist.lean`: `New_user_dist.spec`,
  `KV_GetOn_dist.spec`, `Txn_CommitOn_dist.spec` (read-only branch), `Lease_{GrantOn,RevokeOn,TimeToLiveKeysOn,
  LeasesOn}_dist.spec` (drafts, `.spec` only, no axiom); `AuthServeProposed.lean`, `Serve_dist_proposed.spec`.
  No `SpecPlan/` counterpart.
- **Defect.** Unsound (reviews A and C). Each draft quantified `A : w64 → auth.AuthNames` with only
  `∀ a b, A a = A b → a = b`, and its success arm stated facts at `A mid` (`passwordChecked`, `enabledVerdict`,
  `authFloorD`, `rangeClassFrom`, `txnClassFrom`, `leaseCheckD`). Injectivity is over the whole record, so a
  caller can share one `hist` name it owns across all members and refute every success arm.
- **Evidence.** `notes/axiom-review/f7-a.md` (a `New` with a real user and password that panics on success;
  the same for `Get` and a read-only `Txn`), `notes/axiom-review/f7-c.md` F1 (the lease reads).
- **Proposed change.** `DistView` gains `au : w64 → auth.AuthNames` (`S2Interim.lean`; `ofKV` sets a constant
  until P-A1's start). The binder `A` is dropped and every `A mid` becomes `Γ.au mid`; the distinct-names
  premises are kept, now over `Γ.au`. `Serve_dist_proposed` takes no `A` and requires, with auth on,
  `etcdstart.memberUpOnL … (Γ.au mid) …` (`memberUpOn`'s body, `E.authMode = .on (Γ.au mid)`), so the
  member's exclusive resources tie `Γ.au mid` to the real member. `etcdAddr_set` mints address facts for any
  `Γ`, so Serve's premise is the only possible tie.
- **Decision.** Accepted (the coordinator, 2026-11-26), applied on `etcd-safe-f7`. Re-review with the S2 batch.

## 2026-11-26: F7 proposed `Serve_dist` -- `Γ.ls mid` not tied to the serving member's lessor

- **Spec.** `AuthServeProposed.lean`, `Serve_dist_proposed.spec`; `AuthViewDist.lean`,
  `Lease_TimeToLiveKeysOn_dist.spec`.
- **Defect.** Unsound (review C, F2). A start could publish a `Γ` whose `ls` names it owns. The proposed Serve's
  `memberUpOn` used lease mode `.none` and said nothing of `Γ.ls`. The TTL draft also had no `Γ.kv.lm` premise.
- **Evidence.** `notes/axiom-review/f7-c.md`, F2: Grant, Put with that lease, and `TimeToLive(WithAttachedKeys)`
  as root, then a panic on success, with every disjunct of the success arm refuted.
- **Proposed change.** `Serve_dist_proposed` requires `etcdstart.memberUpOnL … (Γ.au mid) Γ.kv.lm (Γ.ls mid)` with
  auth on, and F2's `etcdstart.memberUpL … Γ.kv.lm (Γ.ls mid)` with auth off. Both say `mvccLeases E.γ = Γ.ls mid`
  at the lease mode `Γ.kv.lm`. `MemberLessor.lean` is copied verbatim from `etcd-safe-f2`. F2 owns P-L1, and its
  `Serve_dist.spec_proposed` has the same lessor part, so the two are reviewed together.
  `Lease_TimeToLiveKeysOn_dist` gains `Γ.kv.lm = .revocable`, as `Lease_LeasesOn_dist` has.
- **Decision.** Accepted (the coordinator, 2026-11-26), applied on `etcd-safe-f7`.

## 2026-11-26: F7 `Auth_UserAdd_dist` -- the server's name bound dropped

- **Spec.** `AuthViewDist.lean`, `Auth_UserAdd_dist.spec`; it mirrors `etcdUserAddSpecW`
  (`v3rpc/AuthService.lean:121`).
- **Defect.** The precondition is too weak. It omitted `name.length ≤ backend.maxKeySize`, which the mirror and
  the three sibling drafts ask for. With a longer name every member that applies the entry calls `lg.Fatal`
  (bbolt's `ErrKeyTooLarge`, `batch_tx.go:183`), yet the history model counts the entry as an applied `UserAdd`.
  The update was `∀ um, ⌜…⌝ -∗ …` where the mirror has `□ (∀ um, ⌜…⌝ → …)`. The two are equivalent, so this is
  only style.
- **Evidence.** `notes/axiom-review/f7-b.md`; `issues/etcd-auth-useradd-long-name-fatal.md`.
- **Proposed change.** The pure precondition is now `⌜strsSizeOk [name, pw] ∧ name.length ≤ backend.maxKeySize⌝`,
  and the update is `□ (∀ um, ⌜um.name = name ∧ um.noPassword = false⌝ → histAu …)`. The driver meets the bound
  ("root", "u", "v").
- **Decision.** Accepted (the coordinator, 2026-11-26), applied on `etcd-safe-f7`.
## 2026-11-26: the four lessor axioms (`Lease_Grant_dist`, `Lease_GrantLive_dist`, `Lease_LeasesGranted_dist`, `Lease_LeasesLive_dist`) -- names shared across members

- **Spec.** `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/{LeaseGrantDist,LeaseGrantLiveDist,
  LeaseLeasesGrantedDist,LeaseLeasesLiveDist}.lean` (interim trust-boundary axioms, not linked). No `SpecPlan/` counterpart.
- **Defect.** The statements quantify over every view `Γ`; the start's view `DistView.ofKV` has `ls := fun _ => 0`, so
  every member has the same lessor name, and a grant's fact at member A (`leaseGrantedAt (Γ.ls A) i id`) meets
  `Lease_LeasesGranted_dist`'s premise at member B. Go's `LeaseLeases` reads B's own lessor with no read index: a
  lagging B does not list it. `Lease_LeasesGranted_dist` is unsound with `Lease_Grant_dist`; the revocable pair the same
  once a slot is held.
- **Evidence.** `notes/axiom-review/f2-lease-axioms.md` (the independent `axiom` review, 2026-11-26; the program there).
- **Proposed change (applied, F2).** A premise `(∀ a b : w64, Γ.ls a = Γ.ls b → a = b)` on all four (the view has no
  member set: over every id); `ofKV` fails it. Carried by the wrappers (`leaseGrant`, `leaseList`, `gone`) and the Run
  specs. P-L1 must discharge it: the start allocates a distinct lessor name per member (and an injective `ls`), and
  `NewServer` makes that member's lessor at exactly that name. The docstrings also say monotone mode needs
  `lease.leasesNoExpiry` from the member's start.
- **Decision.** Accepted (the coordinator, 2026-11-26); a fresh review follows.
- **Follow-up (the auth-lease review's F2, 2026-11-26):** distinct names are not enough: a start could serve a `Γ`
  whose lessor names it allocated and owns (`etcdAddr_set` takes any `Γ`). Proposed (for review with F7's P-A1):
  `Serve_dist.spec_proposed` requires the serving member's lessor at `Γ.ls mid` and its lease mode `Γ.kv.lm`
  (`etcdstart.memberUpL`); `NewServer.specG_dist_proposed` gives `mvccLeases E.γ = γl`. The distinct-names premise is
  then redundant; kept.

## 2026-11-26: `lessorAbsentStays_dist.law` (N9b's draft law) -- a premise no client can hold; proved over a heap-free lessor slot

- **Spec.** `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/LeaseDefs.lean`,
  `lessorAbsentStays_dist.law` (a callee hypothesis of `RunLeaseExpiry.wp_proof` on `etcd-safe-n9b`), and its
  single-process form `lease.lessorAt_absent_stays` (`Proof/go_etcd_io/etcd/server/v3/lease/LessorHist.lean`).
  No `SpecPlan/` counterpart (the dist workloads are not in the spec plan). Not a trust-boundary spec: untrusted
  proof design (the lead, #50 2026-11-26T01:14:58Z: "decide it yourselves ... record it in the ledger").
- **Defect.** The draft law took only the address fact `etcdAddrAt a Γ mid` and three `lessorAt (Γ.ls mid)`
  snapshots. The address fact is over the opaque table `etcdSvc` (no law), so nothing could prove the law from
  it: it would have had to become an axiom. Its single-process form takes `lessorRdInv γl`, which is over the
  member's heap (`lessorRdBody`'s `lsF … ↦□`, `ttlTie`), so it cannot appear in a statement about another
  machine's client.
- **Evidence.** `notes/etcd-dist-n9b.md` §10 ("What the lead's drafts lack", item 1); leaseexpiryN's `run.lean:452`.
- **Proposed change (applied, F2).** A heap-free history slot, allocated by the start for each member's lessor
  name `Γ.ls mid` (P-L1), `lease.lessorSlot γl := inv lessorSlotN (ghostMapAuth γl ½ ∅ ∨ lessorHistOk γl)`
  (`Proof/go_etcd_io/etcd/server/v3/lease/LessorSlot.lean`), where `lessorHistOk γl` is the law itself over
  `lessorAt` alone (`□ ∀ i k j σ ρ τ id, ⌜…⌝ -∗ lessorAt … -∗ … ={⊤ ∖ lessorSlotN}=∗ ⌜τ.1.lookup id = none⌝`):
  persistent and heap-free, so any machine can hold it. (A first try put `∃ L : GooseLocalGS GF,
  lessorRdInv (hG := ⟨Gg, L⟩) γl` there; it does not elaborate, `lessorRdInv`'s `go.Semantics` instance is at
  the member's local context.) Until the member's `NewLessor` runs, the slot holds half of `γl`'s ghost-map
  authority at `∅`; the member holds the other half. P-L1's `NewLessor` variant (`newLessor_alloc` at a given
  `γl`) opens the slot in its one allocation step. The right disjunct is excluded there, because the member's
  half at `∅` contradicts the pin it holds (`lessorAt_not_empty`). The variant joins the halves, inserts the
  lessor's two keys (`lessorGhost`), allocates `lessorRdInv` as today, proves `lessorHistOk γl` from it
  (`lessorAt_absent_stays` at `⊤ ∖ lessorSlotN`) and closes the slot with it. A client holding the slot and
  any `lessorAt γl i σ` (which holds a pin of `γl`) is in the second case. So the law, restated with
  `lessorSlot (Γ.ls mid)` in place of the address fact, is a theorem (`lessorAbsentStays_dist.law_holds`, via
  `lease.lessorSlot_absent_stays`).
  The clients' `leaseMember`/`memberCli` carry the slot of the member's lessor name; the orchestrator's share at
  the start carries it for every member.
  - *Moves:* the start allocates, for each member `mid`, `γl := Γ.ls mid` as a ghost map
    `GMap Bool LessorGV` at `∅` (two halves) and the slot (`ClusterNames.ls`, replacing `DistView.ofKV`'s
    constant). The member's boot passes its half to `NewServer.specG` (P-L1), down to `NewLessor`'s variant.
    No interim axiom's text changes: the lease drafts already read `Γ.ls mid`, and `etcdAddrAt`/`etcdSvc` are
    untouched.
  - *Not taken:* (b) the law as an interim axiom (trust where a proof exists); (c) a stronger
    `Lease_LeasesLive_dist` post (an axiom's text change); a real split of `lessorRdBody` with a fraction of
    the history's authority in a heap-free invariant (every append in the lessor package, Grant, Revoke,
    Recover, Attach and Detach, would have to open it; the slot needs only the allocation step).
  - *Crash (D6, not this line):* a restarted member's lessor would need a slot that survives the restart. The
    one-shot slot is for `etcd_safe_nocrash`.
- **Decision.** Accepted (etcd-grove-03, under the lead's delegation of 2026-11-26T01:14:58Z). The slot and the
  law's proof are on `etcd-safe-f2`; P-L1 (the `NewLessor`/`NewServer` variants and the start's allocation) is
  F2's item 4.

## 2026-11-25: `statusErrOk` -- an error's value is of its dynamic type (`stTypedErr`) (#45)

- **Spec.** `statusErrOk` (`Proof/go_etcd_io/etcd/cache/v3/Base.lean`), the predicate of the errors
  grpc's `status` accepts. It is posted by the axiom `status.Error.wp_proof` and by grpc's client
  contracts (`InvGrpc`, `InvGrpcStream`, `InvKVConn`), and proved by the other producers. No
  spec-plan counterpart.
- **Defect.** Too weak for `errors.IsStatusErr`'s proof. Perennial's `errors.Is` compares the target
  with the tree's errors of its type (`errors.ComparableErr`), and that needs those errors to hold
  values of the target's Lean type. The model does not type interface values, so an error of
  dynamic type `EtcdError`, `deadlineExceededError` or a pointer type may hold any value.
- **Evidence.** `statusErr_comparableTarget` (`Proof/errors/IsStatusErr.lean`), for its three
  target kinds: `etcdError_comparable`, `comparableErr_pointer` (`TreeTyped`) and
  `deadlineExceededError_comparable`.
- **Proposed change.** The non-nil conjunct gains `⌜stTypedErr e⌝`: of type `EtcdError` the error
  holds an `EtcdError`, of type `deadlineExceededError` it holds `deadlineExceededError{}`, and of a
  pointer type it holds a `Loc`. Go guarantees this by typing, since an interface value holds a
  value of its dynamic type. The proved producers discharge it: `stTypedErr_ptr`,
  `stTypedErr_etcdError`, `stTypedErr_deadline`, and `stTypedErr_of_valKey` for `togRPCError`'s
  non-pointer keys. The leaf lemmas `clientErr_statusErrOk_of_leaf` and `statusErrOk_of_leafMsg`
  take it as a hypothesis, which their callers give. Where `statusErrOk` is in an axiom's or a
  contract's post, the trusted statement asserts more:
  - `status.Error`'s, a `*status.Error`, a pointer;
  - the grpc client contracts', the errors grpc returns.
- **Decision.** Accepted by coordinator-E, 2026-11-25 (#45 7179030298: Go's own typing, which the
  model makes true), as one change to `statusErrOk` with `status-bodies`' `grpcStatusIs` (the entry
  below with "`GRPCStatus` case"); the two branches merged on `prove-isstatuserr/2026-11-25`, one
  fresh review of the combined posts: `notes/axiom-review/statuserr-combined.md` (survives).

## 2026-11-25: `errors.IsStatusErr.spec` takes the target's description (#45)

- **Spec.** `errors.IsStatusErr.spec` (`Spec/errors/IsStatusErr.lean`); no spec-plan counterpart.
- **Defect.** Unprovable once it stops being an axiom. When `err` has an `Is(error) bool` method
  (grpc's `*status.Error`), Go's `errors.Is` calls `err.Is(target)`. The only spec of that call is
  `grpcErrMethodsOk`'s `Is` clause, which takes `descIs target m'`. With `dm = none` the precondition
  gives no description of a pointer target, so the walk cannot make the call.
- **Evidence.** The proof over Perennial's `errors.wp_Is` builds the leaf's `errorWalkNode`, whose
  `Is` branch needs that clause's `descIs (GoInterface.ok e) m -∗ descIs target m' -∗ ...`.
- **Proposed change.** The precondition gains `∃ m', descIs target m'`. Every caller meets it with
  existing lemmas: `descIs_etcdError` for an `EtcdError` target; `errorMsgIs_errorString` or
  `errorMsgIs_deadline` with `descIs_of_msg`, or `ctxErr_descIs`, for the context errors. The
  `dm = some` callers already hold it. The callers whose proofs change: `EtcdServer.LeaseRenew`,
  `EtcdServer.PromoteMember`, `watchServer.Watch`, `canceledByCaller`, `watcher.Close`,
  `lessor.recvKeepAliveLoop`, `watchGRPCStream.run`, `Client.getToken`. No statement other than
  this spec's changes. The rejected alternative was to weaken `grpcErrMethodsOk`'s `Is` clause to
  any target, which changes a trust-boundary contract and `status.Error`'s axiom.
- **Decision.** Accepted by coordinator-E, 2026-11-25 (#45): the spec becomes a theorem, so the
  narrower precondition adds no trust.

## 2026-11-24: the watch and lease clients' stream specs fix the stream's member and metadata at open (SW1's users, R2)

- **Spec.** `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/watchClient__Watch.lean`,
  `Spec/go_etcd_io/etcd/client/v3/watchGRPCStream__{openWatchClient,newWatchClient,serveWatchClient}.lean`
  (the watch client), `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/leaseClient__LeaseKeepAlive.lean`,
  `Spec/go_etcd_io/etcd/client/v3/{retryLeaseClient__LeaseKeepAlive,lessor__resetRecv,lessor__sendKeepAliveLoop}.lean`
  (the lease client). SpecPlan: `SpecPlan/Spec/go_etcd_io/etcd/client/v3/watchGRPCStream__*.lean`,
  `.../etcdserverpb/watchClient__Watch.lean` (same shape as the old real specs).
- **Defect.** Too strong, inherited from `NewStream`'s (the entry below): each fixes, when the stream is
  returned, its address (the member `i`, the content `watchUp (V.mem i).2`) and its metadata `md`
  (`clientAttemptMd`, the token `auth.mdTokenOf md`, which `run`'s epoch recorded, `EpInfo`).
- **Evidence.** SW1's `NewStream` (`phase7-switch`, commit 5): one content `Up` for every address, the
  dispatch learned with each response (`streamDispIs γ a md`, `Md a md`, `Dn a md`).
- **Proposed change (applied on `phase7-switch-ab`).** The watch client: the requests' content is one for
  every member (`client.watchUpW V`: a create's bound published at every member's auth store, which
  `wsBdOk` already holds; `watchConnFacts`' per-member registration gives it, `isGrpcStreamMd_mono`,
  `watchConnFacts_regW`); the specs return `cliWatchStreamIs … (watchUpW V) (watchMdW V om) Dn` and
  `□ ∀ a md, watchMdW V om a md -∗ watchSpec (V.memOf a) (V.memWOf a) (auth.mdTokenOf md) γs (Dn a md)`;
  `EpInfo` drops the member and the token; `respcE` carries each response's dispatch; `run`'s epoch
  (`epochAt`) learns its member and token with its first response (until then no substream's state reads
  them: `wsElem_atIdx_nil`). The callers' guarantees (`watcher.Watch.spec`, `watchCheckOk`'s statement
  but its `clientAttemptMd` conjunct, now SW1's `IProp` `clientAttemptMdI`) are unchanged. The lease
  client: an existential dispatch family `Md` and a dispatch-indexed `Dn` (it never reads the content).
- **Decision.** Applied with SW1 (branch `phase7-switch-ab`), pending the user's review of SW1.
## 2026-11-25: dist `Watch`/`RequestProgress` (N3) -- SW1's `.stream` entry cannot carry etcd's watch contract across machines yet; per-function interim contracts instead

- **Spec.** The cross-machine contract of `(*clientv3.watcher).Watch`/`RequestProgress`. Drafts:
  `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/WatchDist.lean` (`Watch_dist.spec`,
  `RequestProgress_dist.spec`, `watchClientAt`), which mirror `Spec/go_etcd_io/etcd/client/v3/watcher__Watch.lean`
  and `watcher__RequestProgress.lean` at the cluster view's KV names `Γ.kv`, without the auth row. The axiom
  texts are in `Proof/.../etcd/dist/WatchDist.lean` (not declared). The alternative is a `Watch` stream entry in
  the dist table `etcd_dist.etcdSvc Γ mid` (A1, `Proof/.../etcd/dist/S2Interim.lean`), over SW1's `GrpcSvcEntry.stream`
  (on `lean` since `5c036beb77`). Design: `notes/etcd-dist-plan.md` §22, §22.6.
- **Defect.** Route (a), the watch over SW1's `.stream` entries, cannot be stated now, even in the no-crash
  theorems where no member restarts. The proved stream contract `v3rpc.watchMethod pw R W` (up `watchUp R`,
  dn `watchDn γs R W tok`, spec `watchStreamSpec γs R W tok`) names member values that no start can fix:
  - `R : v3rpc.WSrv` holds the member's server `s`, the watch server's lock `wsl` and logger `lg`: heap
    locations its machine allocates at run time (`NewServer`, `v3rpc.Server`). It also holds the whole apply
    environment `E : apply.AEnv`, which is `NewServer.specG`'s existential.
  - `W : v3rpc.SrvW` holds the store handle (heap), the mvcc name `γm = E.γ`, and `histLb`/`crevOk`.
  - `watchUp R` reads `R.E.authMode`, and `watchDn` fixes its run's `r.srv = R ∧ r.W = W`.
  - The client watcher fixes its environment `V` at `New` (`WEnv.mem`/`memW` list each member's `WSrv`/`SrvW`;
    the lock invariant's `isWGS` keeps `watchSrvFacts V`). The workloads call `New` before any RPC, so a client
    cannot learn the values before it must name them, not even through a publication (option A, rejected by O1).

  The transport is not the gap. `grpc.ClientConn.NewStream.wp_proof` with `Server.Serve`'s model reads the
  stream's registration off the dialed address's table (`isGrpcStreamMd_of_addr`), as `grpcdriver_robust` does
  across machines. The gap is a table entry that both machines can state: heap-free and a function of `(Γ, mid)`.
- **Evidence.** `v3rpc/InvWatch.lean` (`WSrv`, `watchUp`, `watchDn`, `watchStreamSpec`; section over
  `hG : HeapGS`), `v3rpc/Results.lean` (`watchMethod`), `v3rpc/WatchApi.lean` (`SrvW`), `client/v3/InvWatch.lean`
  (`WEnv`, `isWGS`, `watcherMu`), `client/v3/InvClientNewResult.lean` (`isNewClient`, `isNewClient_watcher_of`),
  `etcdstart/ServedLeaseLinked.lean` (the in-process start's `∃ Svc, grpcServeTok …` with the `Watch` entry at
  `watchMethod pw R W`). On `lean`, 47 files (about 28k lines) mention `WSrv`/`SrvW`/`watchDn`/`watchStreamSpec`,
  and 147 mention `WEnv`.
- **Proposed change.**
  - **Now (b):** two per-function interim axioms at clientv3's interface, `Watch_dist.wp_proof` and
    `RequestProgress_dist.wp_proof` (the drafts above: posts at `Γ.kv` only; reconnection and resumption at
    another member are inside `Watch_dist`, as in the proved single-process spec). Trust: +2 axioms, each with a
    fresh `axiom`-skill review. No existing trusted statement changes, so M1's line is untouched.
  - **Later (a), the retirement path, after M1 lands:** a restated A1, with `etcdSvc`'s `Watch` entry defined
    at `Γ` and its unary part opaque. A full definition would need the unary entries as heap-free wire specs
    (S2's etcd side). A partial definition (`Watch` only) would refute the KV contracts, since a registration
    with no entry is unconstrained by `grpcServes`. The restatement needs:
    - etcd's watch contract restated heap-free and `Γ`-indexed: either `Γ` gains start-allocated watch-server
      ghost names (a P-L1-like change to `NewServer`/`v3rpc.Server`), with the heap locations existential, or a
      client-level entry at `Γ.kv` with an agreement mechanism `streamAuxIs` does not give;
    - the client's `WEnv` no longer listing members' `WSrv`/`SrvW`;
    - `Serve_dist`'s `grpcServes` obligation for the entry (from `etcd_watch_served_chain`).

    Its trusted cost: A1 restated, and `Serve_dist` and the five `KV_*_dist` re-reviewed (their "who answers"
    argument rests on the opaque, lawless table). All of these are on M1's line. Its size is several thousand
    lines over 2-3 weeks: most of S2's etcd-side stream work. When it is done, it retires (b)'s two axioms.
  - **Restart (the crash theorem):**
    - (b)'s statements read only `Γ.kv` (`kvCongr` keeps it), so they are restart-stable. Retiring them for
      every `V` needs the client watcher's environment refactor (`watchSrvFacts` out of `isWGS`, taken per
      stream from the table), and `etcd_safe` needs that refactor anyway: a `V` fixed at `New` lists member
      values that a restart changes.
    - Under (a) with start-allocated ghost names, a restarted member's `E` and mvcc names are new, so it needs a
      D6-style continuation, as P-L1 does for the lessor.
    - Under (a) with a client-level entry, the entry is restart-stable but needs the same `WEnv` refactor.
- **Decision.** (b) now; (a) over SW1's `.stream` entries is the retirement path, after M1 lands (the
  etcd_safe coordinator, 2026-11-25). The two axioms still need their `axiom`-skill reviews and the user's
  approval in the etcd_safe packet before they are declared (trust-boundary specs).

## 2026-11-24: `wal.bootRes` (bootstrap's WAL slot) -- `dataDirFresh` redundant with `dataAreaFresh`

- **Spec.** `Proof/go_etcd_io/etcd/server/v3/etcdserver/WalApi.lean`, `wal.bootRes` (the trusted `bootstrapContract`'s
  precondition, `InvBoot.lean`), and the start bundles `memberStartRes`/`memberFreshRes` (`lib/etcdstart/StartRes.lean`).
- **Defect.** The slot took the axiomatized token `dataDirFresh d` besides `dataAreaFresh d`, which already claims every
  name of `d`, none naming an entry; `putget_safe` had no source for the token on a distributed machine.
- **Evidence.** `dataAreaFresh`'s definition (`storage/WalAreaFresh.lean`): the whole names claim on `d`'s root, none
  naming an entry, coherent with the tree through the shared mode's invariant.
- **Proposed change.** Delete the token from `wal.bootRes` (a deletion of trust) and from the start bundles.
- **Decision.** Accepted (Upamanyu, 2026-11-24, via coordinator-E); applied on `dist-putget-interim/2026-11-24`.

## 2026-11-24: interim putget axioms over the S2 interface switch (A1 restated, A2 retired)

- **Spec.** `etcd_dist.etcdAddrAt` (`Proof/.../examples/etcd/dist/S2Interim.lean`): was `□ etcdAddrRaw a γE mid`
  (an axiomatized predicate, produced only by the axiom `etcdAddr_set`); now `∃ σ, grpcAddrAt a (etcdSvc γE mid)`
  over the axiomatized heap-free table `etcd_dist.etcdSvc`; `etcdAddr_set` (statement unchanged) a theorem.
- **Defect.** None in the old statement; the S2 interface switch (`6d5a98fb3d`) put `grpcAddrAt`/`grpc_addr_set`
  on `lean`, so the interim trust can be stated in its vocabulary, one axiom fewer.
- **Evidence.** `notes/putget-dist-plan.md` §12, "Over the S2 interface switch"; adversarial review of the four
  remaining axioms (the `axiom` skill, 2026-11-24, `notes/audit.md`).
- **Proposed change.** As above; A3-A5 (`Serve_dist`, `Client_Put_dist`, `Client_Get_dist`) unchanged (their
  narrowing needs S2's etcd side: O1, O2, a listen at a set address). Interim, retired by S2's `etcdSvc` and proofs.
- **Decision.** Pending (the owner reviews the axioms' text before landing). Review 4 found A4/A5 false with
  `bridge.New` in both forms (`notes/putget-dist-plan.md` §12, "Review 4"); proposed fix on `bridge.New`.

## 2026-11-24: interim: S2 interface for putget; retired by #24's switch and S2 proofs

- **Spec.** New trust-boundary specs (no SpecPlan counterpart): `Spec/.../examples/etcd/dist/ServeDist.lean`
  (`etcd_dist.Serve_dist.spec`), `ClientPutDist.lean` (`etcd_dist.Client_Put_dist.spec`), `ClientGetDist.lean`
  (`etcd_dist.Client_Get_dist.spec`), over the axiomatized address fact `etcd_dist.etcdAddrRaw`/`etcdAddr_set`
  (`Proof/.../etcd/dist/S2Interim.lean`); and the changed client-construction specs `clientv3.New.spec`,
  `newClient.spec`, `Client.dialWithBalancer.spec`, `Client.dial.spec` (the configuration's dial options may be
  `grpc.WithNoProxy()`'s, `noProxyOptsAt`; `New`/`newClient` give the client's `cfg` field), new
  `grpc.WithNoProxy.spec` (proved), `etcdstart.NewClients.spec`/`NewClient.spec` (post: `clientNoProxy cl`).
- **Defect.** `putget_safe` needs cross-machine gRPC (phase 7 S2, #24, unfinished): the in-process specs' `Invoke`
  registration (`kvRegsAt`) is one heap's. And the review of the first design (`s2-interim/review.md`, F1) found
  that without `WithNoProxy` a client's calls follow `HTTPS_PROXY`, so the cross-machine client axioms were false.
- **Evidence.** `notes/putget-dist-plan.md` §12; `TestProxyRogue` / `TestWithNoProxyFix` (`review-go/proxyrogue/`).
- **Proposed change.** The five interim axioms A1-A5 (`notes/putget-dist-plan.md` §12), A4/A5 restricted to clients
  with no proxy dial path (`clientNoProxy`, from `etcdstart.NewClient`'s post), `etcdstart.NewClients` passing
  `grpc.WithNoProxy()`. Retired by #24's switch (`etcdAddrAt` defined from `grpcAddrAt`) and S2's proofs (`Serve`,
  the pub-form put `client_Put_pub`): the statements then become theorems unchanged.
- **Decision.** Accepted (the owner, 2026-11-24: interim axioms for `putget_safe`, F1's option (a)); applied on
  `dist-putget-interim/2026-11-24`, not landed (the owner reviews the trusted delta: the five axioms and
  `grpc.NewClient`'s axiom now covering dials with `WithNoProxy`).
## 2026-11-25: bootCfgOk -- `bootstrap`'s contracts covered `UnsafeNoFsync = true`, false of Go

- **Spec.** `bootCfgOk` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/InvBoot.lean`), the configuration
  condition of the trusted `bootstrapContract` (inside the examples' `bootPremise`) and
  `bootstrapRestartContract` (`InvRestart.lean`), and a premise of `NewServer.spec`, `NewServerR.spec`,
  `bootstrap.spec`, `bootstrapBackend.spec`, `bootstrapRaft.spec`, `bootstrapRaftFromCluster.spec`. No
  SpecPlan counterpart changes (the SpecPlan's `bootstrap.lean` names `bootCfgOk` only).
- **Defect.** The trusted contract promised `bootOk` (an open WAL whose `Sync`s fsync, `wal.bootOk`) at every
  configuration, including `UnsafeNoFsync = true`, where `bootstrapNewWAL` calls `SetUnsafeNoFsync` (the entry
  "bootstrapStorage -- without `cfg.UnsafeNoFsync = false`" below; `notes/STATUS.md`, stage 4's section). No
  theorem was known wrong: every example sets it `false`.
- **Proposed change.** A sixth conjunct `cfg.UnsafeNoFsync' = false` of `bootCfgOk` (narrows both trusted
  contracts to where they are true); `etcdstart.bootCfgOk_of` takes `hnf : cfg.UnsafeNoFsync' = false`, and its
  five call sites (`newServerMode` twice, `StartMemberAuth`, `auth/startServer`, `auth3/startMember`) pass `rfl`
  (the configuration literal's zero value). `etcdstart.bootstrapContract_of_spec` reads `bootstrap.spec`'s
  premise `cfg.UnsafeNoFsync' = false` off the contract's precondition, so `bootPremise_of_spec` loses its
  hypothesis `hnf`. No top-level statement's text changes; its premise `bootPremise` asks less.
- **Decision.** Accepted (coordinator-E on #34, 7144914007, 2026-11-25); applied on
  `bootstrap-final/2026-11-25` (claim #34's final stage).

## 2026-11-24: `net.UDPConn.ReadFromUDP`'s result nested the wrong way (kvraft-udp, `udpNet.receive`)
## 2026-11-25: errors.IsStatusErr -- the comparable-target case is dead (a `SafeMapKey` only `nil` and pointers are)

- **Spec.** `Spec/errors/IsStatusErr.lean`, `errors.IsStatusErr.spec` (the axiom `errors.IsStatusErr.wp_proof`).
- **Defect.** Its third target case, "a non-nil `SafeMapKey go.error target`", added for
  `canceledByCaller`'s comparison with `context.DeadlineExceeded`, has since Perennial's P8c admitted
  only pointers (already the second case), so the one caller that needed it took the unsatisfiable
  `client.ctxErrTargets` (`notes/axiom-review/ctx-readerrs-vacuity.md`).
- **Evidence.** Perennial `Golang/Theory/Map.lean` (`mapKeys_interface`, `SafeMapKey.key_ok`);
  go1.27.3 `src/errors/wrap.go:44-70` (`Is` compares `err == target`, which for different dynamic
  types is `false` and for `deadlineExceededError`, an empty struct, does not panic).
- **Proposed change.** The case becomes `target = deadlineExceededError{}`; `ctxErrTargets` states
  that value (proved from `context.isInit`, `ctxErrTargets_of`).
- **Decision.** Applied (branch `hctx-vacuity/2026-11-25`): a trust-boundary spec covering one more
  target, true of Go; for the coordinator's review before landing.

## 2026-11-25: bcrypt.GenerateFromPassword -- the non-pointer error branch is `False` (a `SafeMapKey` no non-pointer is)

- **Spec.** `Spec/golang_org/x/crypto/bcrypt/GenerateFromPassword.lean`, `bcrypt.GenerateFromPassword.spec`
  (the axiom `bcrypt.GenerateFromPassword.wp_proof`); the plan's `SpecPlan/Spec/golang_org/x/crypto/bcrypt/GenerateFromPassword.lean`
  does not state the error's shape.
- **Defect.** False of the Go code: the post's non-pointer branch asks `SafeMapKey go.error err`, which
  since Perennial's P8c (`293bcbdd8`) no non-pointer, non-nil interface meets, so the axiom says bcrypt
  never returns a non-pointer error; v0.57.0 returns `InvalidCostError(cost)` (an `int`) for
  `cost > MaxCost`. (`notes/bcrypt-invalidcost-false.md`.)
- **Evidence.** `bcrypt.go:95-102, 139-150, 299-303`; Perennial `Golang/Theory/Map.lean`
  (`mapKeys_interface`, `SafeMapKey.key_ok`); the review's Lean check (`ctxDeadline_pure_false`, the
  same contradiction).
- **Proposed change.** The branch becomes `ei.ty = bcrypt.InvalidCostError.ty ∧ ∃ c : w64, ei.v = #c`
  (Go's typing of the value bcrypt returns; it implies the old branch's non-pointer and
  not-`deadlineExceededError` conjuncts). The caller `EtcdServer.UserAdd`'s proof derives what it used
  (`errKeyOk_invalidCost`); the gRPC layer looks the error up under its own map keys (`errKeyOk`,
  `v3rpc.errKeys`) instead of `SafeMapKey`. No other caller.
- **Decision.** Applied (ctx-leaf-fix, 2026-11-25, branch `hctx-vacuity/2026-11-25`): a trust-boundary
  axiom restated more weakly than its false form, for the coordinator's review before landing.

## 2026-11-24: `net.UDPConn.ReadFromUDP`'s result nested the wrong way (kvudp, `udpNet.receive`)

- **Spec.** `Net/Spec/net/UDPConn__ReadFromUDP.lean`, `UDPConn.ReadFromUDP.spec` (its part copy
  `KvRaft/Spec/net/UDPConn__ReadFromUDP.lean`, `etc/copy-part.py`). A trust-boundary spec, with no SpecPlan
  counterpart.
- **Defect.** Unprovable, and it leaves every caller stuck: the post said `RET (PairV #n (PairV #addr #err))`,
  but goose's 3-tuples are left-nested (`Perennial/GooseLang/Notation.lean`, `leftNest`). The model
  `UDPConn.ReadFromUDP.impl` (`Net/TrustedCode/net.lean`) returns `((n, addr), err)`, and the caller's
  translation reads `Fst (Fst __p)`, `Snd (Fst __p)`, `Snd __p`.
- **Evidence.** `udpNet.receive`'s proof (`KvRaft/Proof/.../kvraft/udpNet__receive.lean`): after `wp_apply` of
  the spec, the code was stuck at `(#k).Fst`. Branch `udp-net/2026-11-24` (`7399eb8204`) had found and fixed it
  already, and it proves the corrected spec (`Net/Proof/net/UDPConn__ReadFromUDP.lean`). No proof of the
  mis-nested statement existed.
- **Proposed change.** `RET (PairV (PairV #n #addr) #err)`. The failure case also gets `addr = null`, as in
  `7399eb8204`'s statement (the model returns `#(null : Loc)`), which is a stronger post. The file is taken whole
  from `7399eb8204`, so the two branches' versions are the same.
- **Decision.** Accepted (the kvraft-udp coordinator, 2026-11-24); applied on `kvudp/2026-11-24`.
## 2026-11-25: computeMemberID, URLsMap.String -- Perennial's real `strings.Join` needs the joined string shorter than `2^61` bytes

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/computeMemberID.lean`
  (`membership.computeMemberID.spec`), `.../membership/NewMember.lean` (`membership.NewMember.spec`),
  `.../membership/NewClusterFromURLsMap.lean` (`membership.NewClusterFromURLsMap.spec`),
  `Spec/go_etcd_io/etcd/client/pkg/v3/types/URLsMap__String.lean` (`types.URLsMap.String.spec`),
  `Spec/go_etcd_io/etcd/server/v3/config/ServerConfig__VerifyBootstrap.lean` (`config.ServerConfig.VerifyBootstrap.spec`),
  and the configuration fact `bootGo.initMapOk` (`Proof/.../etcdserver/BootValues.lean`) that
  `bootstrapNewClusterNoWAL.spec`, `bootstrapCluster.spec`, `bootstrap.spec` and `Finalize.spec` take (claim #34,
  stage 2's internal specs). No `SpecPlan/` counterpart states the bound; no top-level statement, no `bootPremise`.
- **Defect.** Unprovable after lean `622264bf5e` (Perennial `d9c8c1d97`): Perennial `8e9f1ee59` replaced the
  trusted `strings.Join` by the real one, whose spec takes `⌜(sep.intercalate xs).length < 2^61⌝` (Go panics when
  the result's length overflows). `computeMemberID` joins the peer URLs' strings, `URLsMap.String` joins the
  entries' `name=url` strings; nothing bounded their bytes. `URLsMap.String`'s URL strings came from
  `http.URLStringAny_spec` without its plain-URL clause (any string), so no bound was derivable there at all.
- **Evidence.** VM build of `bootstrap-stage2/2026-11-25` after merging lean (`49010f75d7`): `computeMemberID.lean`
  (~line 71, the `strings.Join` precondition) and `URLsMap__String.lean` (the same precondition; also
  `fmt.Sprintf.argsWf`, removed by lean's fmt rework).
- **Proposed change.** (Decided by the stage's lead, 2026-11-24.) `computeMemberID.spec` and `NewMember.spec` take
  `((us.map urlStrOf).map List.length).sum < 2^61`; `NewClusterFromURLsMap.spec` takes it for each entry.
  `URLsMap.String.spec` switches to plain URLs (`∀ k u, http.urlRootPlain u`, so `URL.String()` is exactly
  `http://host`) and takes `types.urlsMapStrLen m urls < 2^61` (each entry `k` and URL `u` count
  `|k| + |http://host| + 2`: the piece `k=url` and its `,`), formats with `fmt.wp_Sprintf_pure` (exact output);
  `VerifyBootstrap.spec` takes the same two premises and passes them down. `bootGo.initMapOk` gains the conjunct
  `Σ_k Σ_{u ∈ initURLs k} (|k| + |urlStr u| + 2) < 2^61`, which gives both (`bootstrapNewClusterNoWAL`'s proof
  derives each entry's bound); it is decidable and settled per example by evaluation, like its other conjuncts.
  Alternatives considered: (a) per-URL `< 2^56` with a count bound: `initMapOk`'s `≤ 2^62` URLs is far too loose
  for a product bound, and a tighter count is a second new conjunct for no gain; the one total sum bounds both
  joins directly. (b) `URLsMap.String` as a pending hypothesis (`?`): rejected by the lead (it only feeds
  `VerifyBootstrap`'s error text and its `== ""` test, but a hypothesis would stay in the trust report).
  (c) A Perennial `strings.Join` spec without the bound: false of Go.
- **Decision.** Applied (claim #34 stage 2, branch `bootstrap-stage2/2026-11-25`); internal specs only, no axiom,
  no top-level statement or `bootPremise` changed.

## 2026-11-25: bootstrappedCluster.Finalize -- the lock invariant's bound on the members needs the initial cluster's size

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrappedCluster__Finalize.lean`,
  `bootstrappedCluster.Finalize.spec` (claim #34's stage-3 spec, stage 2 proves it); and the law
  `Spec/.../etcdserver/bootClusterRows.lean` (`bootClusterRows.spec`, new this stage, a hypothesis of the proof).
- **Defect.** Unprovable as stated: `Finalize` makes the cluster's lock (`membership.isRaftCluster`, the
  post's `Hrc`), whose invariant `rcLockInv` carries `GMap.size ms ≤ 2^62`; nothing in the premises bounds
  the initial cluster's members (`bootGo.membersOk` says they are distinct, not how many).
- **Evidence.** `Proof/.../etcdserver/bootstrappedCluster__Finalize.lean`, the `rcLockInv_boot` step
  (`membership.rcLockInv_boot`'s `hsz`).
- **Proposed change.** `Finalize.spec` takes `bootGo.initMapOk U cfg.InitialClusterToken'` (at most `2^58`
  entries, the premise `bootstrapCluster.spec` already takes since this stage); `bootstrap.wp_proof` passes
  it. `bootClusterRows.spec` loses its `c ≠ null` premise (the proof has no fact giving it; the law is open,
  not trust, and `clusterApplyRest` it gives states it).
- **Decision.** Applied (claim #34 stage 2, branch `bootstrap-stage2/2026-11-25`).

## 2026-11-25: bootstrapCluster, bootstrap -- two premises the new cluster's construction needs

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapCluster.lean`, `bootstrapCluster.spec`, and
  `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrap.lean`, `bootstrap.spec` (claim #34's stage-3 specs, which
  stage 2 proves the first of). No `SpecPlan/` counterpart states the ids.
- **Defect.** Too strong (false of Go at some configurations the premises admit): (1) `NewMember`'s
  `computeMemberID` and `genID` call `crypto/sha1.Sum`, which panics when the run's `fips140` GODEBUG setting is
  `only` (`fips140only.Enforced()`); (2) `NewClusterFromURLsMap` answers two entries of one id with
  `fmt.Errorf("member exists with identical ID %v", m)`, formatting a `*Member` by reflection (`printValue`),
  which Perennial's `fmt` model does not cover (the error itself is fine Go; the model is stuck there); and
  `genID`'s `make([]byte, 8*len(ids))` and `sort.Sort` need a bound on the entries.
- **Evidence.** `Perennial/Spec/crypto/sha1/Sum.lean` (its premise `crypto.fips140.GodebugFips140Off`);
  `cluster.go:81-95` (the `%v` of `m`); `Perennial/Proof/fmt/Args.lean`'s `argOk` (no reflection).
- **Proposed change.** Both specs take `crypto.fips140.GodebugFips140Off` (the owner's decision on SHA-1, plan
  §7.7: an environment premise visible in the top-level statements) and `bootGo.initMapOk U token` (new,
  `BootValues.lean`: the entries' `memberOf` ids distinct and not `0` (Go errors on `0`; excluded so that the
  construction's loop has no return path), at most `2^58` entries and `2^62` URLs in all (`sort.Strings`' bound); a fact of the configuration,
  decided by evaluation). `bootstrap.wp_proof` passes them on. The final stage's `bootPremise` bridge takes the
  two facts per example.
- **Decision.** Applied (claim #34 stage 2, branch `bootstrap-stage2/2026-11-25`; the owner's SHA-1 decision
  covers (1); (2) is a fact of each example's configuration, no trust).
## 2026-11-25: bootstrapStorage -- without `cfg.UnsafeNoFsync = false`, false of Go

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapStorage.lean`, `bootstrapStorage.spec` (claim #34
  stage 3), and `bootstrap.spec` through it; no SpecPlan counterpart.
- **Defect.** Unprovable at `cfg.UnsafeNoFsync = true`: `bootstrapNewWAL` then calls `w.SetUnsafeNoFsync()`
  (`bootstrap.go:728-730` at the pin), which sets the WAL's `unsafeNoSync`, and the post's open WAL (`wal.bootOk`:
  `walOpened`, whose shared handle holds `unsafeNoSync ↦ false`, so that `Sync` fsyncs) is not the WAL Go has.
- **Evidence.** `bootstrapNewWAL.wp_proof` (claim #34 stage 4): the branch `if cfg.UnsafeNoFsync` has no spec to
  call that keeps `walOpened`; `Handle.lean`'s `walHandleIn` pins `unsafeNoSync ↦ false`.
- **Proposed change.** The premise `cfg.UnsafeNoFsync' = false` on `bootstrapStorage.spec`, `bootstrapNewWAL.spec`
  and `bootstrap.spec`. `bootstrapContract` (trusted, `InvBoot.lean`) has the same defect (its docstring says
  `UnsafeNoFsync` makes `bootstrap` do what `bootOk` says): recorded in `notes/STATUS.md`, its fix (a conjunct
  of `bootCfgOk`, which the examples' `bootCfgOk_of` proves by `rfl`) is the final stage's, with the owner.
- **Decision.** Applied to the three specs (branch `bootstrap-stage4/2026-11-25`); the contract's fix pending the
  owner.

## 2026-11-25: bootstrapRaftFromCluster -- a member with no peer URL

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapRaftFromCluster.lean` (new, claim #34 stage 4),
  `bootstrapRaft.spec`, `bootstrap.spec`; no SpecPlan counterpart.
- **Defect.** Not provable over the cluster's specs when an initial-cluster entry has no peer URL: the
  peers' contexts `bootGo.ctxs` (`bootGo.memberJSON`) write the member's `peerURLs` as an array, which Go
  writes only when the member's peer-URL slice is not nil, and `membership.memberAt` (the cluster's model)
  keeps no slice's nil-ness (a non-empty slice is not nil).
- **Evidence.** `bootstrapRaftFromCluster.wp_proof`'s loop: `bootGo.memberJSON_eq` needs
  `PeerURLs ≠ nil`, from the clone's `PeerURLs ↦* mm.peerURLs` with `mm.peerURLs ≠ []`.
- **Proposed change.** The pure premise `bootGo.urlsNe U` (every entry has a peer URL; Go's
  `types.NewURLsMap` makes no empty entry) on the three specs, proved per example by evaluation.
- **Decision.** Applied (branch `bootstrap-stage4/2026-11-25`).

## 2026-11-25: bootstrapRaft -- an id raft refuses: `membersOk` excludes only `0`

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapRaft.lean`, `bootstrapRaft.spec`, and
  `bootstrap.spec`; no SpecPlan counterpart.
- **Defect.** Unprovable when this member's id (`bootGo.id`, a SHA-1 of its peer URLs and the token) is
  `math.MaxUint64` or `math.MaxUint64 - 1`: the post's `bootRaftBuilt` holds `rnStartCfg`, whose `ConfigValid`
  excludes both (raft v3.7's `Config.validate` refuses an id `IsLocalMsgTarget` names, and `StartNode` panics), but
  `bootGo.membersOk` excludes only `0` (`NewClusterFromURLsMap`'s check), and `bootstrap` checks neither.
- **Evidence.** `rnStartCfg.valid` (`InvNodeStart.lean`), `ConfigValid` (`ApiVocab.lean`).
- **Proposed change.** The pure premise `bootGo.idRaftOk cfg U` (`BootValues.lean`: the id is neither) on
  `bootstrapRaft.spec`, `bootstrapRaftFromCluster.spec` and `bootstrap.spec`; the final stage proves it of each
  example's URLs by evaluation, as it does `bootGo.membersOk`'s. `bootstrapContract`'s `bootOk` has the same gap
  at an arbitrary `id` (it is false there anyway, plan §0).
- **Decision.** Applied (branch `bootstrap-stage4/2026-11-25`).

## 2026-11-23: rafthttp.NewRoundTripper -- the post doesn't say the round tripper is a `*http.Transport`, which `bootOk`'s Hprt needs

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/NewRoundTripper.lean`,
  `rafthttp.NewRoundTripper.spec` (plan: `SpecPlan/Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/NewRoundTripper.lean`).
- **Defect.** Too weak for a user: on success the post gives only `http.roundTripperOk H rt`, not the
  round tripper's dynamic type, so `bootstrap`'s proof cannot establish `bootOk`'s
  `"%Hprt" ∷ ⌜∃ t : Loc, bs.prt' = GoInterface.ok ⟨PointerType http.Transport.ty, #t⟩⌝`
  (`Proof/go_etcd_io/etcd/server/v3/etcdserver/InvBoot.lean`), which `NewServer`/`LeaseRenew` use.
- **Evidence.** `server/etcdserver/api/rafthttp/util.go:47-51` (pin `edc800c6f`):
  `func NewRoundTripper(...) (http.RoundTripper, error) { return transport.NewTimeoutTransport(tlsInfo, dialTimeout, 0, 0) }`;
  `client/pkg/transport/timeout_transport.go:27`: `func NewTimeoutTransport(...) (*http.Transport, error)`.
  `bootstrap.go:72` sets `prt` from it. `transport.NewTimeoutTransport.spec` already returns `tr : Loc`
  with `roundTripperOk H (interface.mkOk (PointerType http.Transport.ty) #tr)`, so no callee spec moves.
- **Proposed change.** The success disjunct becomes `⌜err = GoInterface.nil⌝ ∗ http.roundTripperOk H rt ∗
  ⌜∃ t : Loc, rt = GoInterface.ok ⟨go.GoType.PointerType http.Transport.ty, #t⟩⌝` (everything it gave
  kept). Re-proved in `Proof/.../rafthttp/NewRoundTripper.lean` over `NewTimeoutTransport`'s unchanged
  spec (no new axiom, no trusted file). Consumer updated: `Proof/.../rafthttp/TransportStart.lean`
  (drops the new conjunct); `TransportState`, `TransportSpecs`, `Transport__Start`, `Link` pass the spec
  through unchanged.
- **Decision.** Approved for claim #34 by the coordinator (2026-11-23); applied on branch
  `bootstrap-proof/2026-11-23`.
## 2026-11-24: `NewStream` fixes the stream's metadata when it returns; a transparent retry recomputes it (phase 7 S3, R2)

- **Spec.** `Spec/google_golang_org/grpc/ClientConn__NewStream.lean`, `grpc.ClientConn.NewStream.spec` (the
  axiom `grpc.ClientConn.NewStream.wp_proof`): its post's `md` with `⌜clientAttemptMd conn om md⌝` and
  `Spec a md γ Dn`. SpecPlan: `SpecPlan/Spec/google_golang_org/grpc/Api.lean`, `streamerOk_call.spec`
  (`:657-667`: `md` fixed in the post, and `cliSend`/`cliRecv` indexed by it).
- **Defect.** Too strong (false of grpc-go v1.84 and of the model): the metadata the handler sees is the
  dispatched attempt's, which is not known when `NewStream` returns. The client holds `Spec md γ Dn` while
  the server may run at another attempt's `md'` with the same `Dn`; for the watch's token-indexed spec that
  equates `watchDn tok` and `watchDn tok'`.
- **Evidence.** A transparent retry of an unprocessed first attempt recomputes the head
  (`createHeaderFields` per attempt, the per-RPC credentials called again: `models/grpc/model_transport.go:239-245`,
  from `stream.go:482-505`, kept verbatim from grpc-go v1.84); etcd's token can be refreshed between the
  attempts. The spec's docstring rests on "grpc sends the headers once", true of one attempt only.
- **Proposed change.** `notes/phase7-endstate.md` §1.2 and §2: the post gives no `md`;
  `cliStreamIs` takes the attempts' metadata family `Md` (`clientAttemptMdI conn om`) and an `md`-indexed
  `Dn`; the post gives `□ ∀ md, clientAttemptMdI conn om md -∗ Spec a md γ (Dn md)`; each received message
  gives `Md md ∗ streamMdIs γ md` with `Dn md j m` (`streamMdIs_agree`: one `md` per stream). SpecPlan:
  `streamerOk_call` returns no `md`, `cliSend`/`cliRecv` lose the index, and `cliRecv_recv`'s message arm
  gives the dispatched `md` (`mdIs g md ∗ ⌜mdSeen (mdc ++ md0) md⌝`) beside `S.dn g md n c`. Users: the
  two generated stubs (`watchClient__Watch`, `leaseClient__LeaseKeepAlive`, mechanical), the lease client
  (drops it), the watch client (its epoch's token learned from the first response: `watchGRPCStream__run`,
  `WatchRun`, `serveWatchClient`, `WatchEpoch`; not mechanical). Branch `phase7-switch` (SW1).
- **Decision.** Pending (a trust-boundary spec: the user's review; taken overnight as
  `notes/phase7-endstate.md` §3, decision C).

## 2026-11-24: a client stream's clean end (`io.EOF`) need not follow a handler run (phase 7 S3, R1)

- **Spec.** `Proof/google_golang_org/grpc/InvGrpcStream.lean`, `cliStreamIs`'s `RecvMsg` (`:638-639`) and
  `cliBidiStreamIs`'s `Recv` (`:679-680`), as `grpc.ClientConn.NewStream.spec`'s post gives them (the axiom
  `grpc.ClientConn.NewStream.wp_proof`). SpecPlan: `SpecPlan/Spec/google_golang_org/grpc/Api.lean`,
  `cliRecv_recv.spec` (`:691-699`: `io.EOF` with `S.fin g md n none`).
- **Defect.** Too strong (false of grpc-go v1.84 and of the model): at `io.EOF` the spec gives
  `downClosed γ L` (the handler returned after `L`), but `io.EOF` also comes, before any message, after a
  transparent retry whose replay failed, with no handler run.
- **Evidence.** `nonissues/grpc-transparent-retry-spurious-eof.md` (found by `models/internal/grpcdifftest`'s
  `TestAtMostOnce` with random choices; grpc/grpc-go#9443, #9447): `retryLocked` returns the replay's bare
  `io.EOF` through `shouldRetry`. A retry happens only before the stream is committed, and receiving a
  message commits it.
- **Proposed change.** The `io.EOF` arms give `downClosed γ L ∨ ⌜L = []⌝`; SpecPlan's,
  `S.fin g md n none ∨ ⌜n = 0⌝`. No user changes: `serveWatchClient` and `recvKeepAliveLoop` drop
  `downClosed`. Branch `phase7-switch` (SW1).
- **Decision.** Pending (a trust-boundary spec: the user's review).

## 2026-11-24: `etcd_wal_crash_safety_bounded` -- its program `bootWal` ran raft's initializer, not the tester's; `Hinit_wp` unprovable

- **Spec.** `WalTester/Proof/github_com/mit_pdos/etcd_grove/examples/etcd/wal/Adequacy.lean`: `bootWal` (the
  program the theorem is about) and the hypothesis `Hinit_wp` of `etcd_wal_crash_safety_bounded`.
- **Defect.** `bootWal` was `initialize' #() ;; Main(area, orDir)` with a bare `initialize'`, which, under the
  file's `open go_etcd_io.raft.v3`, is raft's package initializer: the program never initialized the tester's
  package. `Hinit_wp` asked raft's initializer for the tester's `isPkgInit`, which nothing can prove (it is the
  ghost fact of another package), so the theorem was a statement about the wrong program under a hypothesis no
  proof could discharge.
- **Evidence.** Discharging `Hinit_wp` (branch `wal-open`): `wp_apply` of the tester's generated
  `wp_initialize'` failed on the goal `Seq (initialize' #()) ...`, whose `initialize'` is
  `go_etcd_io.raft.v3.initialize'`.
- **Proposed change.** `bootWal` calls `github_com.mit_pdos.etcd_grove.examples.etcd.wal.initialize'` (the
  tester's, which initializes raft among its imports); `Hinit_wp` removed (proved: per-generation registration
  rights, `tRegQsOk`, and the generated `wp_initialize'`); the theorem gains the instance premise
  `[log.NewModel]` (raft's `log.New`, a semantics assumption the etcd examples' closed theorems take too).
- **Decision.** Applied on branch `wal-open` (not landed), for the coordinator's (#15) and the user's review:
  it changes the program of the statement (a fix) and adds the `log.NewModel` premise.
## 2026-11-23: zap's `nopLogger` holds its `name` and `clock`, `zapEntry` owns its slices; zap's `pool.New` returns its pool (zap Z2, #40)

- **Spec.** `Spec/go_uber_org/zap/Defs.lean`: `zap.nopLogger` (what `zapLoggerOk` holds), `zapcore.zapEntry` and
  `zap.nopLoggerVal`; `Spec/go_uber_org/zap/internal/pool/New.lean`, `zap.internal.pool.New.spec`. No
  SpecPlan counterpart (zap's internals are below the plan).
- **Defect.** Too weak for the proofs of `Logger.Panic` and `Logger.Fatal` over zap's code: at
  `PanicLevel`/`FatalLevel`, `check` skips the level test and builds the entry, reading `log.name` and
  `log.clock` (`log.clock.Now()`), which `nopLogger` did not own; and `pool.New`'s post (`True`) gave no
  handle on the pool, so `getCheckedEntry`/`putCheckedEntry` (`_cePool.Get`/`Put`) had nothing to stand on.
- **Evidence.** `zap/logger.go:337-343` (`check`'s entry), `zapcore/entry.go:42-53` (the pool);
  `zap.NewNop` sets `clock: zapcore.DefaultClock` (a `systemClock`) and leaves `name` empty.
- **Proposed change.** `nopLogger l` adds `∃ n, l.name ↦□ n` and `∃ c : systemClock, l.clock ↦□
  interface.mkOk systemClock.ty #c` (and `nopLoggerVal` the clock), which `NewNop` gives (its proof persists
  the two fields); no caller's statement changes. `pool.New[T](fn)` (now also `[go.NotInterface T]`)
  returns `ownPool T p fn` (`Spec/go_uber_org/zap/internal/pool/Defs.lean`: the pool's `sync.Pool`, not
  used yet, whose `New` meets `sync.newSpec` for any `Q` that `fn`'s results satisfy), which
  `ownPool_init` turns into `isPool T p Q`; `Pool.Get`/`Pool.Put` get specs over it. zapcore's package fact
  gains `_cePool` as an `isPool` of owned entries (`zapcore.pooledEntry`: the entry with its `before` and
  `cores` slices owned). `zapcore.zapEntry` (no producer: `check` returns `nil` below `DPanicLevel`) owns its
  two slices, empty (`↦* []`), where it said their lengths were 0: `Write` returns the entry to `_cePool`,
  whose elements `reset` (in `getCheckedEntry`) writes through. `pool.Pool[T].Get`/`Put` are specified for
  `T = *E` (each of zap's pools holds pointers; the conversion of a generic `T` to `any` steps only once its
  underlying type is known).
- **Decision.** Applied (branch `zap-z2`), within #40's Z2 (the coordinator's go-ahead, 2026-11-23).
## 2026-11-24: `bootMarshal`/`peersCtx` (raft's `Bootstrap` vocabulary) -- empty contexts excluded, which made the trace check's premise false

- **Spec.** `Proof/go_etcd_io/raft/v3/ApiVocab.lean` (`bootMarshal`, `bootConfChange`, `peersCtx`), the
  vocabulary of `RawNode.Bootstrap.spec`, `setupNode.spec` and `StartNode.spec` (`Spec/go_etcd_io/raft/v3/`)
  and of the closed theorems' premise `bootMarshal`; no counterpart in `SpecPlan/`.
- **Defect.** Vacuous at a real caller: `bootMarshal` required `⌜∀ c ∈ ctxs, c ≠ []⌝`, and the trace
  check's peers have no context (`Peer{ID: i}`), so its premise `bootMarshal _ [[], [], []] _` was false and
  `raft_tracecheck_safe`/`_robust` held vacuously (since `bcfa65fe6d`, 2026-11-12).
- **Evidence.** `examples/raft/tracecheck/sim.go:163`, `concurrent.go:155`; `tracecheck.premises`
  (`RaftTla/Proof/.../tracecheck/Defs.lean:52`). The conjunct's reason (`00e0cbcf74`): `Context` is a proto2
  `bytes` field, so an empty context's bytes depend on whether the slice is `nil`.
- **Proposed change.** State presence instead of excluding it: `peersCtx` says an empty context's slice is
  `nil`, `bootConfChange` likewise, `bootMarshal` loses the conjunct. Callers: `Bootstrap`'s proof (the `nil`
  fact from `peersCtx`), the trace check (`tcPeers_ctx`); the etcd side's `peersCtx` (in `bootOk`) only
  passes through. Weaker premises for every etcd example (non-empty contexts), a true one for the trace check.
- **Decision.** Applied (branch `tracecheck-nonvacuous/2026-11-24`, `notes/trace-check-design.md`,
  "Non-vacuity").

## 2026-11-24: `roundTripperOk` (`SpecPlan/Spec/net/http/Api.lean`) -- a length-framed body's completion fact comes too late

- **Spec.** `SpecPlan/Spec/net/http/Api.lean`, `roundTripperOk` (the body premise
  `□ (∀ B, Φb B -∗ P.body R τ B)`) and `reqOwn r R bd`; the main tree's `Proof/net/http/Boundary.lean`
  does not have the defect (its fixed body's bytes are `HReq.body`).
- **Defect.** Unprovable over Go's Transport for a body of declared length. `NewRequest` of a
  `*bytes.Buffer`/`*bytes.Reader`/`*strings.Reader` sets `ContentLength = n`, and the Transport writes
  `Content-Length: n`, then copies `n` bytes of the body, and only then reads on to `EOF`
  (`transferWriter.writeBody`: `io.LimitReader(body, n)`, then the extra-byte check). The server's body
  reader returns `EOF` after `n` bytes, and `readerAt_read.spec` makes it give `□ P.body R τ B`. But
  the client has `Φb B` only after its reader's `EOF`, when the last byte is already on the wire. So the
  byte protocol cannot carry `P.body` with the request's last byte.
- **Evidence.** Design of S5's byte protocol (`notes/phase7-plan.md`, "S5 draft signatures", §5 C2);
  Go 1.27.3 `net/http/transfer.go`, `writeBody`.
- **Proposed change.** `reqOwn r R bd cl` records the declared length (`cl : Option Nat`, which
  `NewRequest` sets), and for `cl = some n`, `roundTripperOk` asks
  `□ ∀ B, Preb B -∗ ⌜B.length = n⌝ -∗ P.body R τ B` in place of the `Φb` clause. `NewBuffer_reader.spec`'s
  `Pre B := ⌜B <+: ys⌝` gives it at `n = ys.length`. A streamed body (`cl = none`, sent chunked) keeps
  the `Φb` clause: the terminator is written after the reader's `EOF`.
- **Decision.** Pending (posted on #24 with the S5 draft; the client boundary's statement, so it needs
  coordinator-E's and the user's agreement).

## 2026-11-23: the model's `strings` stand-ins and read-error wrappers removed (`modelCutByte`/`modelTrimLeftByte`, `connectReader`, `connReader.failed`); `parseRequestLine.spec`, `connReader.Read.spec`, the server reader's deadline specs, `Conn.Read.specLc` (net/http and net/rpc models)

- **Spec.** Removed: `Net/Spec/net/http/modelCutByte.lean`, `modelTrimLeftByte.lean`,
  `Net/Spec/net/rpc/connectReader__Read.lean`. New: `Spec/strings/Cut.lean`, `Spec/strings/TrimLeft.lean` (Go's pure
  result, `Proof/strings/CutDefs.lean`; `isPkgInit strings`; `TrimLeft` for an ASCII cutset only), no proof file
  (pending: Perennial's `strings-cut-lastindex`, `8ff6a1c79a`); `net.Conn.Read.specLc` (`Conn.Read.spec` with two
  later credits and the exact count `ReadOutZ`, proved). Changed: `parseRequestLine.spec` (pre `isPkgInit strings`,
  was `True`); `ReadResponse.wp_proof`/`parseRequestLine.wp_proof` take `strings.Cut.spec`/`TrimLeft.spec`;
  `DialHTTPPath.wp_proof` takes `Conn.Read.specLc` for `connectReader.Read.spec`; `connReader.Read.spec` (`crHead`
  gains the once-cell `γe`, the reader's token at the delivered bytes and `rdlTok cn true false`; errors
  `crHeadErr γe`, final: `crHeadErr_final`); `connReader.startBackgroundRead.spec`, `abortPendingRead.spec`,
  `conn.hijackLocked.spec` take the end's `rdlTok cn true b` for `connIs` and give back `∃ b', rdlTok`; `hjPre` and
  `hjDone` carry it; `crBg`/`crOwn`/`crLeft` lose `failed`; `errAny_opErrPtr` takes the `*OpError`'s fields (`pe ↦□
  v`). Top-level statements unchanged.
- **Defect.** (1) The stand-ins were MODEL code Go does not have, where Go calls `strings.Cut`/`TrimLeft`. (2) The
  wrappers re-imposed Linux's no-byte-after-error above `Read`, narrowing the models' claims (no read deadlines on
  served connections). (3) On `lean` the net semantics gained sticky read errors and `deadline_au` takes `rdlTok`
  (branch `net-sticky-read`), so the server reader's deadline calls need the token.
- **Evidence.** The user's decisions of 2026-11-23 (#24); `notes/net-sticky-read.md`; Go 1.27.3's `response.go:172-179`,
  `request.go:1038-1039`, `server.go:703-870`, `net/rpc/client.go:247-269` (the model is now that code verbatim
  there); difftests (`models/internal/rpcdifftest/run.sh`, both packages) pass.
- **Proposed change.** As in "Spec".
- **Decision.** Applied on branch `models-rpc-http` (2026-11-23). `strings.Cut.spec`/`TrimLeft.spec` stay pending
  (`links_pending` in `Net/Proof/net/http/Results.lean` and `Net/Proof/net/rpc/Results.lean`) until Perennial proves
  them.

## 2026-11-23: net/http's head readers widened for Go's 400 answer and net/rpc's `CONNECT` request: header blocks, header maps, version prefixes; `readRequestLimit.spec`; the model's `modelHeaderValuesContainsToken` (net/http model)

- **Spec.** `Net/Proof/net/rpc/Proto.lean` (`respProto`, new `badReqAns`, `hsErr`), `HttpDefs.lean`
  (`crSt`, `resp_before_req`), `ClientRead.lean` (`resp_of_read`); `Net/Spec/net/http/`: `ReadResponse`,
  `modelReadMIMEHeader`, `shouldClose`, `fixPragmaCacheControl`, `transferReader.parseTransferEncoding`,
  `fixLength`, `fixTrailer`, `readTransfer`, `ParseHTTPVersion`, `badStringError`; new
  `readRequestLimit`, `Server.maxHeaderValueCount`, the model's `modelHeaderValuesContainsToken` and its
  helpers, httpguts' `ValidHeaderFieldValue`; `Net/Proof/net/http/Defs.lean` (`httpEnv`, the header
  vocabulary `HdrLine`/`hdrBlockOk`/`hdrWire`/`hdrOwn`/`hdrVals`/`mimeErr`, `badHdr`), `RequestDefs.lean`
  (`connectReqVal`, `connectReqv`, `errMsgOk`).
- **Defect.** (1) The 400 change decided in the entry below (applying it): `ReadResponse` must read Go's
  `400` head, whose header block has two lines, and its `readTransfer`/`shouldClose` meet a non-empty
  header with `Connection: close`; the head readers' specs were stated for an empty header only. (2)
  `readRequestLimit` (net/rpc's `CONNECT path HTTP/1.0` request, phase 5.2's next step) needs
  `readTransfer` for a `*Request` (stated for a `*Response` only), `ParseHTTPVersion` on a version cut by
  an error (stated for the two whole versions), `badStringError`'s error comparable with `io.EOF` (the
  deferred rewrite), and `Error()` on the header reader's errors. (3) `shouldClose` calls httpguts'
  `HeaderValuesContainsToken`, whose `headerValueContainsToken` calls `strings.IndexByte`, which
  Perennial translates as a name only: no proof of `Connection: close` over Go's code.
- **Evidence.** (1) Go's `conn.serve` (`fmt.Fprintf(c.rwc, "HTTP/1.1 400 Bad Request\r\n…")`);
  `internal/httpdifftest`'s `TestReadResponse` (the exact answer added to its heads: status
  `400 Bad Request`, `close=true`, the body read to the end). (2) `request.go` `readRequestLimit` (the
  `defer` comparing `err == io.EOF`; `err.Error() == "message too large"`). (3)
  `Perennial/Code/strings.lean` (`IndexByte` a name).
- **Change.** (1) `respProto W a cn bs` also holds of every prefix of `hsErr (W.hsAns a)` (Go's 400 answer
  over HTTP, nothing for raw net/rpc), at any time (Go answers before the handshake is whole); the
  dialer's readers exclude it once past the handshake's answer (`hsErr_excl`); `crSt` keeps the dialer's
  bytes a prefix of `connectAns` or `badReqAns`; `ReadResponse.spec`'s law the same, its post unchanged
  (the 400 answer's status is not `connectedStatus`: `DialHTTPPath` returns its error).
  `modelReadMIMEHeader.spec` over a header block `hb` (`hdrBlockOk`: distinct canonical names, printable
  values without space at their ends) of at most `maxHeaders` lines, the stream's bytes past the reader a
  prefix of `hdrWire hb eol ++ rest`, finality; post `hdrOwn m hb` or an error (`mimeErr`: the stream's
  or a `ProtocolError`); the empty block is the old instance. `shouldClose`, `fixPragmaCacheControl`,
  `parseTransferEncoding`, `fixLength`, `fixTrailer`, `readTransfer` over a header map `ms` without the
  names they test (`"Connection"`'s values owned, `hdrVals`); `shouldClose` may delete `"Connection"`.
  (2) `readTransfer.spec` is a conjunction, the response case and the request case (`reqNoBody`:
  `NoBody`, `ContentLength` 0, `Trailer` nil); `fixLength.spec` for `isResp` either way;
  `ParseHTTPVersion.spec` on a prefix of either version (`ok` iff whole); `badStringError.spec`'s error
  `io.ptrTyped`; `httpEnv` also holds httpguts' `tokenTable` (moved here), `strings`' initialization and
  `errTooLarge`'s value (premises, as before, until net/http's initialization is proved). New
  `readRequestLimit.spec` (the stream a prefix of `connectReq path`, finality, `errMsgOk` of its errors;
  post an error, or `connectReqv req path` and the reader past the request) and
  `Server.maxHeaderValueCount.spec`. (3) MODEL change (for the user's review): `shouldClose` calls the
  model's `modelHeaderValuesContainsToken` (`textproto_model.go`: httpguts' code with `strings.IndexByte`
  as `modelIndexByte`, `tokenEqual`'s range over runes as one over bytes, the same result);
  `TestReadResponse` gained Connection-token heads (case, whitespace, commas, a non-ASCII token, several
  lines); `run.sh` passes. httpguts' `HeaderValuesContainsToken` is no longer called by the model.
- **Decision.** (1) accepted by the user (the entry below); applied with (2) on branch `models-rpc-http`
  (2026-11-23): no trust added, every result still proved. (3) pending the user's review (a
  trusted-model change).

## 2026-11-23: `hijackOk` gives the server back a resource; `respProto` does not allow Go's 400 answer to a cut handshake (net/http's server up to the hijack)

- **Spec.** `Net/Proof/net/http/ServerDefs.lean` (`hijackOk`), `Net/Spec/net/rpc/Server__ServeHTTP.lean`
  (`Server.ServeHTTP.spec`); `Net/Proof/net/rpc/Proto.lean` (`respProto`); new
  `Net/Spec/net/http/response__Hijack.lean` (`hijackOk` made from `hjPre`).
- **Defects.** (1) `conn.serve` calls the handler and then `c.hijacked()`: if the connection was not
  hijacked it goes on to `finishRequest`, the keep-alive loop and the next request; to stop there its proof
  must learn from the handler that `Hijack` ran, and `hijackOk`'s continuation gave the handler nothing to
  return. (2) A dialer's handshake cut (the net model's D1: a read may find the direction cut, keeping a
  strict prefix of its bytes, then EOF, while the dialer has written it whole) makes Go's `readRequest` fail
  with `io.ErrUnexpectedEOF` or a parse error (a cut request line, `"malformed HTTP request"`/`"malformed
  HTTP version"`; a whole line, then EOF in the header block), and `conn.serve` answers with one
  `fmt.Fprintf(c.rwc, "HTTP/1.1 400 Bad Request\r\nContent-Type: text/plain; charset=utf-8\r\nConnection:
  close\r\n\r\n400 Bad Request")` (only EOF and `*OpError{Op: "read"}` are "common" read errors answered with
  nothing). `respProto` lets the acceptor write only prefixes of `connectAns ++ respsWire Rs`, after the whole
  handshake: Go's server cannot meet it, and the dialer (who may have written the whole handshake) may read
  that 400 answer, which `DialHTTPPath`'s proof (over `ReadResponse.spec`, answers that are prefixes of
  `connectAns`) excludes.
- **Evidence.** (1) the model's `server.go` `conn.serve` (`if c.hijacked() { c.r.releaseConn(); return }`).
  (2) `GooseLang/Ext/Net/Impl.lean` D1 ("at any read, the connection may break: the direction becomes `cut`,
  keeping a prefix of its unread bytes"); `request.go` `readRequestLimit` (the deferred `io.EOF` to
  `io.ErrUnexpectedEOF`), `server.go` `isCommonNetReadError` and the `default:` answer.
- **Change.** (1) Applied: `hijackOk rp cn a P Q hs D`, the continuation also given `D`;
  `Server.ServeHTTP.spec` for every `D`, its post `threadTok ∗ D` (proof: `D` framed through the answer's
  `Write` and `ServeConn`). `response.Hijack.spec`: `hjPre N P Q hs Z ⊢ hijackOk N.w N.cn N.a P Q hs (hjDone N hs)`,
  `hjDone` the hijacked flag's ghost half (`connMuInv`), the reader's fields, the state word. (2) Proposed,
  not applied: `respProto W a cn bs` also holds of every prefix of the 400 answer (`badReqAns`), and the
  client side follows: `ReadResponse.spec` over answers that are prefixes of `connectAns` or of `badReqAns`
  (the latter's status line `"HTTP/1.1 400 Bad Request"`, two header lines through the model's
  `modelReadMIMEHeader` and `readTransfer`'s `Connection: close`, `httpguts.HeaderValuesContainsToken` with
  its body), and `DialHTTPPath` returns its `*OpError` on it (it does already: the status is not
  `connected`). `conn.serve`'s spec states the premise (the acceptor's protocol allows the 400 answer) until
  then.
- **Decision.** (1) applied (branch `models-rpc-http`, 2026-11-23). (2) accepted by the user (2026-11-23: `respProto`
  also allows prefixes of Go's 400 answer, `ReadResponse` accepts that head, `DialHTTPPath` errors on it); applied
  2026-11-23 (branch `models-rpc-http`; the entry above).

## 2026-11-23: `http.ReadResponse.spec` over a reader that makes progress; `httpEnv` widened; `connectReader.Read.spec` makes progress; `ReadByte.specNE`; the model's `modelCutByte`/`modelTrimLeftByte` and `connReader.failed` (net/http model, `ReadResponse`'s proof)

- **Spec.** Changed: `Net/Spec/net/http/ReadResponse.lean` (`io.readerStreamNE` for `io.readerStream`; the
  `net.http.Assumptions` instance), `httpEnv` (moved to `Net/Proof/net/http/Defs.lean`; adds `fmt`'s and
  `strconv`'s initialization and `NoBody`'s value), `Net/Spec/net/rpc/connectReader__Read.lean` (post: a byte or an
  error when `p` is not empty). New: `io.readerStreamNE` (`Proof/io/ReaderStreamNE.lean`), `bufio.ownReaderBuf`
  (`Proof/bufio/Buf.lean`), `bufio.Reader.fill.spec`, `bufio.Reader.ReadByte.specNE` (beside dsv-bufio's
  `ReadByte.spec`), `bufio.Reader.Peek.spec` (`n = 1`), and net/http's `modelReadLine`, `modelReadMIMEHeader` (a
  head without header lines), `modelCutByte`, `modelTrimLeftByte`, `ParseHTTPVersion` (`"HTTP/1.0"`, `"HTTP/1.1"`),
  `badStringError`, `readTransfer` and its helpers (an empty header), textproto's `CanonicalMIMEHeaderKey` (a key its
  quick check accepts) and `MIMEHeader.Del`, httpguts' `HeaderValuesContainsToken` (no values).
- **Defect.** (1) Over a reader that may return `(0, nil)`, bufio gives up with `io.ErrNoProgress` and the stream
  goes on: a status line cut that way and a later `"\n"` parse as a whole answer with its last byte unread, so the
  stated post (`connected` only with `connectAns` delivered) is false for a generic `io.readerStream`. (2) `Atoi`'s
  spec does not fix the number, so `readTransfer` may see any status, including those with `NoBody`. (3) Perennial
  translates `strings.Cut` and `strings.TrimLeft` as names only (`ReadResponse` and `parseRequestLine` call them).
  (4) net/http's server reads a request's head through `connReader`, which keeps no read error: the same question as
  the client's answer (ledger entry below), for item 3's head read.
- **Evidence.** (1) Go's `bufio.Reader.fill` (`maxConsecutiveEmptyReads`); a TCP connection's `Read` of a non-empty
  buffer never returns `(0, nil)` (the net extension's D1), nor does `connectReader`'s (proved). (2)
  `Perennial/Spec/strconv/Atoi.lean`. (3) `Perennial/Code/strings.toml`. (4) `models/net/http/server.go`
  (`connReader.Read`, `backgroundRead`); `examples/net/semantics`' `TestReadEOFAfterFin`, `TestResetInNetwork`,
  `TestKilledWithUnreadInput`, `TestTimeoutOnBreak` (Linux: no byte after an error but a read deadline's timeout).
- **Proposed change.** (1) The NE contract, met by `connectReader`; `ReadByte.specNE` proved over `fill.spec`
  (dsv-bufio's `ReadByte.spec`, over `io.readerOk`, allows `ErrNoProgress` and cannot give it: merging the two, one
  proof with this an instance, is left). (2) `httpEnv` holds `NoBody`. (3) MODEL: `modelCutByte`/`modelTrimLeftByte`
  (`textproto_model.go`), Go's `Cut`/`trimLeftByte` for a one-byte separator; `notes/perennial-changes.md`. (4) MODEL:
  `connReader.failed` (`server.go`): after a read error, no byte; the model's claim excludes programs whose served
  connections have read deadlines (`ReadTimeout`, `ReadHeaderTimeout`, `IdleTimeout`, a handler's
  `SetReadDeadline`). Difftests (`models/internal/rpcdifftest/run.sh`, both packages) pass.
- **Decision.** (1)-(2) applied on branch `models-rpc-http` (2026-11-23). (3) and (4) are trusted-model changes:
  pending the user's review.

## 2026-11-23: `DialHTTPPath.spec`, `DialHTTP.spec`, `http.ReadResponse.spec` stated; `respProto` waits for the dialer's handshake; the model's `connectReader` (net/rpc model, HTTP path)

- **Spec.** New: `Net/Spec/net/rpc/DialHTTPPath.lean`, `DialHTTP.lean`, `connectReader__Read.lean`,
  `Net/Spec/net/http/ReadResponse.lean` (vocabulary `Net/Proof/net/rpc/HttpDefs.lean`: `crAt`, `crSt`, `crErr`).
  Changed: `respProto` (`Proto.lean`), `srvSendInv` (`ServerDefs.lean`).
- **Defect.** (1) Without a condition on the acceptor, a dialer that read the whole answer could not know its own
  handshake was written whole (`DialHTTPPath` ignores its write's error), so `rpcDialed` (`sendTok … (W.hs a)`) was
  unprovable. (2) The net extension's semantics allows bytes after a read error (a broken direction's surviving
  bytes), with which Go's `ReadResponse` (textproto returns a line cut by an error without the error, bufio keeps
  none) accepts the status line cut by an error and a later `"\n"` as the whole answer, the answer's last byte left
  to the client's codec: `isClient` unprovable in the model, though Go over Linux never does it.
- **Evidence.** (1) `models/net/rpc/client.go`, `DialHTTPPath` (`conn.Write`'s result dropped). (2)
  `nonissues/go-netrpc-dialhttp-reads-answer-after-read-error.md`; `examples/net/semantics`' `TestReadEOFAfterFin`,
  `TestResetCloseUnreadInput` (Linux: no byte after an error).
- **Proposed change.** (1) `respProto` beyond `[]` holds `sentLb cn false (W.hs a)` (an acceptor answers a whole
  handshake: `ServeHTTP` writes after `readRequest` read the head), kept by the server in `srvSendInv`. (2) The model
  reads the answer through `connectReader` (MODEL, `client.go`): after an error, a read returns no byte (it reads
  the connection into a buffer of its own, so `p` beyond what it returns is untouched, as `io.readerStream` asks);
  an empty read returns at once. Go's behavior over Linux (`DialHTTPPath` sets no deadline). Also MODEL:
  `io.WriteString(conn, s)` as `conn.Write([]byte(s))` in `DialHTTPPath` and `ServeHTTP` (what io does for a writer
  without `WriteString`; Perennial does not translate `io.WriteString`). `DialHTTPPath.spec`: `receiptBound`,
  `cliEnv`, `httpEnv` (bufio's and io's initialization; net/http's own variables to be added by `ReadResponse`'s
  proof), net/rpc's `connected` variable, and `rpcAddrP W a (connectReq path) connectAns`; post `isClient` or
  `errAny`, as `Dial.spec`. `http.ReadResponse.spec` is stated for a CONNECT answer only (a stream reader whose bytes
  are a prefix of `connectAns`, final after an error): an error, a status other than `connected`, or `connected` with
  the reader having delivered exactly `connectAns`.
- **Decision.** Accepted (applied on branch `models-rpc-http`, 2026-11-23); `ReadResponse`'s proof may refine
  `httpEnv` (pending).

## 2026-11-23: net/rpc's protocols get a per-address handshake (`rpcAddrP`); `rpcDialed`, `rpcAccepted` and `clientAt` are after it (net/rpc model, HTTP path)

- **Spec.** `Net/Proof/net/rpc/Proto.lean`: `RpcWorld` (new fields `hs`, `hsAns`, default `[]`), `reqProto`,
  `respProto`, `rpcAddr`; `ClientDefs.lean`: `sendInv`, `readerOwn`, `clientAt`, `rpcDialed`; `ServerDefs.lean`:
  `srvSendInv`, `readerSt`, `rdrMid`, `rpcAccepted`. No spec of the plan corresponds (net/rpc is the kits').
- **Defect.** The protocols were raw net/rpc's only: a connection's bytes were the frames from the first byte.
  Over HTTP (`DialHTTPPath`, `Server.ServeHTTP`, what craq, epaxos and gryff use) the dialer first writes its
  `CONNECT` request and the server its `200` answer, so no statement covered those connections.
- **Evidence.** `models/net/rpc/client.go` (`DialHTTPPath`), `server.go` (`ServeHTTP`); the kits' servers
  (`rpc.HandleHTTP` + `http.ListenAndServe`) and clients (`rpc.DialHTTP`).
- **Proposed change.** The world fixes per address a handshake `W.hs a` (the dialer's) and `W.hsAns a` (the
  acceptor's): `reqProto` is a prefix of `W.hs a ++ reqsWire L`, and beyond `W.hs a` only with `sentLb cn true
  (W.hsAns a)` (a dialer writes no request before it has read the answer: Go's `DialHTTPPath` waits, and
  net/http's server reads ahead with a buffered reader whose bytes `ServeHTTP` drops); `respProto` a prefix of
  `W.hsAns a ++ respsWire Rs`; `rpcAddrP W a hs hsAns` is the old `rpcAddr` with `⌜W.hs a = hs ∧ W.hsAns a =
  hsAns⌝`, and `rpcAddr W a := rpcAddrP W a [] []` (raw net/rpc: `Dial`, `Server.Accept`). The client and the
  server start after the handshake: `rpcDialed` holds `sendTok … (W.hs a)` and `recvTok … (W.hsAns a)`,
  `rpcAccepted` the converse, and `clientAt` the persistent `sentLb cn true (W.hsAns a)` (what `send` needs to
  write a request). Every existing spec statement (`Dial`, `NewClient`, `NewClientWithCodec`, `ServeConn`,
  `ServeCodec`, `Accept`, ...) unchanged in text; `Dial` and `Accept` use `rpcAddr`'s `[] []`.
- **Decision.** Accepted (the shapes posted to the kits, 2026-11-23); applied on branch `models-rpc-http`.
## 2026-11-23: `maps.Keys.spec_objMap` -- `slices.Sorted` needs the map below `2^62` keys (maps-keys, #36)

- **Spec.** `Spec/maps/Keys.lean` (`maps.Keys.spec_objMap`, the axiom `maps.Keys.wp_proof_objMap`), and the
  checker's model vocabulary that must supply its new premise: `itemsRO` (`Proof/.../k8s/etcd3/correctness/Defs.lean`),
  the specs `Model.create`, `Model.update`, `Model.execute`, `Model.Step`, `initialModel`, `toPorcupineModel`,
  `realCheck` (all under `Spec/github_com/mit_pdos/etcd_grove/examples/k8s/etcd3/`), `stepPre` and `realMS`'s `rep`.
  No SpecPlan counterpart.
- **Defect.** Too strong to prove: Perennial's `maps.wp_Sorted_Keys_string` (`ccfeb3895`) proves the pair only for
  a map of at most `2^62` keys (`slices.Sort`'s heapsort premise: its index arithmetic overflows past that, real
  in Go). The axiom claimed it for every map.
- **Evidence.** `Perennial/Proof/maps/Results.lean`, `wp_Sorted_Keys_string`'s `⌜GMap.size M ≤ 2 ^ 62⌝`.
- **Proposed change.** `spec_objMap`'s closure takes `⌜GMap.size M ≤ 2 ^ 62⌝` (and the axiom becomes a theorem from
  Perennial's). The checker supplies it from a new invariant of the model's items, carried in `itemsRO`: at most
  `2^62` items. A model that grows (`create`, `update`, so `execute`, `Step`) takes `GMap.size m.items < 2 ^ 62`;
  `initialModel` takes its store's items at most `2^62`; `realMS`'s value at index `k` has at most `2^61 + k` items
  (porcupine steps below index `2^60`), so `toPorcupineModel` takes an initial model of at most `2^61` items;
  `stepPre` (so `ReplayPre`) carries the strict bound along the replay; `realCheck` takes the seeded store's items
  below `2^60`, which `Check` has from `Model`'s premise (`g0.st.items.length + g0.hist.length < 2 ^ 60`). No
  top-level statement moves (`Check.spec` is unchanged).
- **Decision.** Accepted by the coordinator (option 1, #36), 2026-11-23; applied on branch `maps-keys`.

## 2026-11-23: `idClusterInv` / `NewGenerator.spec` -- the cluster's claims hold every machine's generator facts (etcd-dist D7)

- **Spec.** `Spec/go_etcd_io/etcd/pkg/v3/idutil/NewGenerator.lean` (`idutil.NewGenerator.spec`), its vocabulary
  `idClusterInv`/`idKeyGenFacts`/`idGen` (`Proof/go_etcd_io/etcd/pkg/v3/idutil/Defs.lean`), and its users
  `Spec/go_etcd_io/etcd/server/v3/etcdserver/NewServer.lean`, `NewServerR.lean`. SpecPlan: the idutil and server
  specs of `SpecPlan/Spec/` that take the cluster's claims (to check when implemented).
- **Defect.** Not local: the cluster-wide invariant `idClusterInv` holds, per key, its generator's `prefix` points-to
  and the issue record's facts (`idIssueFragD`, the machine-local extension state), and compares generators' `Loc`s
  across keys. Sound in one process; it cannot be allocated once for a deployment of machines (D7: the start has no
  heap), nor hold facts of several heaps.
- **Evidence.** D7's re-sectioning (`d7-resection`): `idClusterInv` is the one cluster definition that does not
  move to a global section (it reaches `HeapGS`/`GooseLocalGS`); `notes/etcd-dist-plan.md`, "The idutil split".
- **Proposed change.** The plan's "The idutil split": `idClusterInv` without the generator facts (type unchanged);
  a per-prefix heap-level `idPfxInv` holding them (both arguments that use them are per prefix, and a prefix is one
  machine's); `IdNames.gen`; `NewGenerator.spec`'s pre gains `idPfxInv γi.gen γi.pfx`; `NewServer.spec`/`NewServerR.spec`
  gain it; `idGen`'s body. No top-level theorem's statement changes (checked; the plan lists the files).
- **Decision.** Accepted (no objection on #28 within the hour; the coordinator, 2026-11-23); implemented on branch
  `d7-idsplit`. Refined in the implementation: each prefix's two names (its ids' map `γip`, its generators' map
  `γgp`) are allocated by `idCluster_alloc` and recorded in the new global map `IdNames.gen` (`p ↪[gen]□ (γip, γgp)`,
  persistent, so no authority stays in an invariant); `idClusterInv` therefore gains the parameter `gen` (its type
  changes by one `GName`); a key's generator facts in the global invariant are heap-free (`idKeyGenFactsG`: the
  prefix's names, `g ↪[γgp]□ k`, `id ↪[γip]□ g` per issued id), their heap halves (`idIssueFragD`, the `prefix`
  points-to) in `idPfxInv gen p`; `idClusterOk`'s generator-distinctness clause is restricted to keys of one prefix.
  **Top-level vocabulary (the #8 rule, 2026-11-23):** `IdNames` gains `gen`, and `IdNames` is a field of `KVNames`,
  which `etcd_safe_single_process`'s statement names through its restart premise (`etcdstart.premises` →
  `bootPremiseR` → `bootstrapRestartContract`: `∃ γk : KVNames, …` reading `c0`/`ch0`/`log0`/`lm`/`gps`, never
  `ids`): the statement's term changes, its meaning does not (an existential over a type with one more unread
  field). No other top-level statement names `IdNames` (`etc/theorem-loc.py --list-tcb`: `k8s_safe_single_process`,
  `etcd_leaseexpiryN_safe_single_process` only as axiom vocabulary; `mvccfull`, `mvccrand`, `k8s_authz` not at
  all). Option (a), this branch: accept it; option (b): `gen` an explicit parameter, `IdNames` unchanged. **(a)
  accepted** (Upamanyu's coordinator on #28, 2026-11-23: a vocabulary change with unchanged meaning is not covered
  by #8).
## 2026-11-23: `metadata.builtRawMDRaw` -- a trusted opaque with no law, now defined by the `rawMD`'s contents (phase 7 S2 core, part 7)

- **Spec.** `Proof/context/LibKeys.lean`: `metadata.builtRawMDRaw v f` (inside `metadata.outgoingHeld`, hence
  `metadata.outMD`, `outgoingCtxOk`, `outgoingCtxOkC`, `context.libCtxOk(C)`). SpecPlan's `outMD` is unchanged.
- **Defect.** Opaque and lawless: nothing related a context's outgoing metadata `md` (`outMD ctx md`) to what
  grpc's transport reads of the context (`grpcHdr.outRawIs`, `createHeaderFields`' premise), so the client
  attempt's proof could not connect the head it writes to `grpcAttemptMd`'s `om`.
- **Evidence.** `notes/phase7-plan.md` §0a, "Built in the session's sixth part", the open gap.
- **Proposed change.** A definition: `∃ M rows, metadata.rawMDAt v M rows ∗ ⌜f = metadata.rawView M rows⌝`,
  `rawMDAt` the `rawMD`'s read-only contents (map values `M`, rows `rows`) with `rawOk M rows` (map and row keys
  lower case, `strings.lowerWord`; rows of even length), `rawView` `FromOutgoingContext`'s merge. Proved from it:
  `outRawIs_of_outMD` (`InvHeader.lean`). No statement's text changes; what changes is the meaning of the
  trust-boundary axioms that produce `builtRawMDRaw` (directly or through `outMD`/`outgoingCtxOk(C)`/`libCtxOk`):
  `metadata.AppendToOutgoingContext`, `withVersion`, `WithRequireLeader`, `context.WithCancelValCtx` (which only
  carries its parent's), and the grpc model's server contexts (`srvRawStreamIs`'s `libCtxOkC`, which carry no
  `rawMD`). Each now claims the contents. Checked against grpc v1.84 `metadata/metadata.go` and etcd's
  `client/v3`: every `MD` they store is built by `Pairs`/`MD.Set`/`FromOutgoingContext`/`AppendToOutgoingContext`,
  all lower-casing their keys (ASCII under these callers' keys: the API version key, `hasleader`, and
  `AppendToOutgoingContext`'s `lowerKey` premise), fresh, and never written after; the `added` rows are fresh
  copies or the parent's (read-only by the parent's `rawMDAt`). **Narrowed:** the opaque allowed a map with
  upper-case keys that do not collide up to case (a literal `MD` given to `NewOutgoingContext`); the definition
  does not. No verified program builds one (`NewOutgoingContext` is reached only through `withVersion` and
  `WithRequireLeader`). Not retired: these axioms. Proving `AppendToOutgoingContext`/`withVersion` from their
  bodies needs `context.WithValue` at grpc's key `mdOutgoingKey{}` and the `*valueCtx` it returns (the chain form):
  this repository's `context.WithValue.spec` (a trust-boundary axiom; Perennial does not translate its body) lists
  the key types it accepts, and extending it is a change to a trusted statement, left for the user with the
  pending `requestInfoKey` case (§0a, fifth part).
- **Decision.** Applied (branch `phase7-s2-core`, 2026-11-23); for the user's review as a change to what the
  listed axioms claim.

## 2026-11-23: zap's logger and entry vocabulary -- `zapLoggerOk` narrowed to `NewNop`'s loggers, `zapcore.zapEntry` defined (zap Z0/Z1, #40)

- **Spec.** `Spec/go_uber_org/zap/Defs.lean`: `zapLoggerOk` (until now `⌜l ≠ null⌝ ∗ □ zap.loggerRaw l`,
  `loggerRaw := nopLogger ∨ loggerOther`, `loggerOther` opaque), `zap.nopLoggerVal`/`zap.nopLogger` (core some
  value of type `nopCore`) and `zapcore.zapEntry` (opaque). The two trust-boundary axioms over them,
  `zap.Logger.check.wp_proof` and `zapcore.CheckedEntry.Write.wp_proof`
  (`Spec/go_uber_org/zap/{Logger__check,zapcore/CheckedEntry__Write}.lean`): their statements do not change.
  The spec plan's zap specs (`SpecPlan/Spec/go_uber_org/zap/`) keep their opaque predicates.
- **Defect.** None in what callers rely on; the vocabulary was opaque only because zap's cores were not
  translated. No spec produces `loggerOther` (only `Defs.lean` names it): every proved example builds its
  logger with `zap.NewNop()`, so its case is dead weight that keeps `check` an axiom. `nopLogger`'s core was
  `interface.mkOk nopCore.ty w` for some `w : val`, which a proof cannot call a method on (`wp_call` needs the
  receiver not to be a panic value).
- **Evidence.** `grep loggerOther`: `Defs.lean` and `NewNop.lean` only; no top-level statement names zap.
  zap v1.28.0 `logger.go:330-343`: below `DPanicLevel`, `check` returns `nil` when `log.core.Enabled(lvl)` is
  false, which `nopCore.Enabled` always is (`zapcore/core.go:51`); the rest of `check` (clock, caller, stack)
  is never reached on a `NewNop` logger at those levels. `CheckedEntry.Write` (`zapcore/entry.go:243-290`) on
  an entry that is not dirty, has no `before` hooks, no cores and no `after` hook marks it dirty and returns
  it to `_cePool`. `NewNop`'s core is `nopCore{}` (`zap_wp_NewNop_init` proves the field `rfl`).
- **Proposed change.** `zapLoggerOk l := ⌜l ≠ null⌝ ∗ □ zap.nopLogger l` (`loggerOther`, `loggerRaw` deleted);
  `nopLoggerVal`'s and `nopLogger`'s core is `interface.mkOk nopCore.ty #nopCore.mk` (the other fields
  unchanged: `check` below `DPanicLevel` reads only `core`). `zapcore.zapEntry ce` := `ce` points to a
  `CheckedEntry` (owned) that is not dirty, with no `before` hooks, no cores and no `after` hook (its `Entry`
  and `ErrorOutput` any): what `Write` writes without effect, and the only entries a `NewNop` logger could
  hand out (none: `check` returns `nil` below `DPanicLevel`). Still exclusive. `Logger.check` is proved;
  `CheckedEntry.Write` stays an axiom, now over this entry: its proof reaches zap's generic
  `pool.Pool[T].Put`, whose Goose translation omits the conversion of `x : T` to `any`
  (`notes/perennial-changes.md`). A non-`NewNop` logger (Z3, #40) brings `loggerOther` back with its cores'
  specs.
- **Decision.** Z0 decided by the coordinator on #40 (2026-11-23); applied on branch `zap-z1`.

## 2026-11-23: six server-side trust-boundary axioms -- their errors' `deadlineExceededError`s hold `deadlineExceededError{}` (errors-is-deadline, #31)

- **Spec.** Five axioms whose posts promise `applyErrIs`
  (`Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/Base.lean`). The first four promise it directly,
  `NewAuthStore` through its auth checks' `authApplyErrIs`:
  - `leasehttp.RenewHTTP.spec`
  - `EtcdServer.leaseTimeToLive.spec`
  - `EtcdServer.rangeStream.spec`
  - `proto.MarshalIRR.spec`
  - `auth.NewAuthStore.spec`

  And `bcrypt.GenerateFromPassword.spec`, whose non-pointer error `UserAdd` makes an `applyErrIs`
  (`applyErrIs_valLeaf`). No spec-plan counterparts.
- **Defect.** Too weak for `togRPCError`'s `errors.Is(err, context.DeadlineExceeded)`, which every
  handler error reaches (`srvErrIs` ⊇ `applyErrIs`). Perennial's `errors.Is` needs the tree's errors
  of the target's type to hold a value of it (`errors.ComparableErr`), and the model does not type
  interface values.
- **Evidence.** `errors.IsDeadlineExceeded.spec`'s `⌜deTyped S⌝` (entry below), at `togRPCError`'s
  tree for `context.DeadlineExceeded` (`applyErrIs_treeDE`).
- **Proposed change.** `applyErrIs`'s tree (and `errTreeOk`) gains `deTyped S`. This strengthens what
  the five axioms post, and their docstrings say so. Go's typing makes it true of every Go error:
  `deadlineExceededError` is a field-less struct, whose only value is `deadlineExceededError{}`.
  `bcrypt.GenerateFromPassword`'s non-pointer branch gains `ei.ty ≠ deadlineExceededError.ty`: it
  is an `InvalidCostError`, a named type of bcrypt's own. The proved constructors of `applyErrIs`
  discharge it: `nil`; pointer leaves; `%w` wraps; `applyErrIs_valLeaf`, which takes
  `deTypedErr e`, given by the context errors (`deadlineExceeded_deTypedErr`) and bcrypt's new
  conjunct.
- **Decision.** Accepted by the coordinator under the user's approval of the same typing class
  (2026-11-23); review requested on #31.

## 2026-11-23: grpc's `ctxErrsErr` (and the client's `ctxErrClient`) -- an error of type `deadlineExceededError` holds `deadlineExceededError{}` (errors-is-deadline, #31)

- **Spec.** `ctxErrsErr` (`Proof/google_golang_org/grpc/InvGrpc.lean`, the trust boundary's contract
  of a context's `Err()` outside Perennial's model), and `ctxErrClient`
  (`Proof/go_etcd_io/etcd/client/v3/InvKVConn.lean`), which is `rfl`-equal to it
  (`ctxErrClient_eq_errs`). No spec-plan counterpart.
- **Defect.** Too weak for `errors.IsDeadlineExceeded`'s proof. The model does not type interface
  values: an error whose dynamic type is `deadlineExceededError` may hold any value. Perennial's
  `errors.Is` compares the target `context.DeadlineExceeded` with the tree's errors of its type, and
  for that it needs them to hold a value of the type (`errors.ComparableErr`).
- **Evidence.** `deadlineExceededError_comparable` (`Proof/errors/CtxErr.lean`) needs
  `∀ ii ∈ S, ii.ty = deadlineExceededError.ty → ii.v = #(zero_val deadlineExceededError)`. The
  client's `contextErrToGRPCErr` passes `errors.Is` the error `Err()` returned (`ctxErrLeaf`), and
  nothing says what it holds.
- **Proposed change.** The non-nil disjunct's pure conjunct gains, at its end, `e.ty =
  deadlineExceededError.ty → e.v = #(zero_val deadlineExceededError)`. Go guarantees this by typing:
  the field-less struct's only value. Producers: Perennial's contexts (`ctxErrClientAllW_of`:
  `Canceled` is a pointer, `DeadlineExceeded` holds the zero value, by `context`'s `isInit`), k8s's
  `channelContext` (`Canceled`), and the quiet contexts (no non-nil error). `ctxErrLeaf` carries the
  fact (`ctxErrLeaf_of_isCtxErr`, `ctxErrLeaf_of_errs`).
- **Decision.** Accepted by the user 2026-11-23 (a trust-boundary contract, relayed by the
  coordinator; #24 notified).

## 2026-11-23: `errors.IsDeadlineExceeded` takes `isPkgInit context` and the tree's typing (errors-is-deadline, #31)

- **Spec.** `errors.IsDeadlineExceeded.spec` (`Spec/errors/IsDeadlineExceeded.lean`); no spec-plan
  counterpart.
- **Defect.** Unprovable once it is no longer an axiom, for two reasons.
  - The precondition gives of `target` only the cell `context.DeadlineExceeded` it was read from.
  - Go's `err == target` on the tree's errors of `target`'s type, a field-less struct, needs those
    errors to hold `deadlineExceededError{}`. The model does not type interface values
    (`errors.ComparableErr`, perennial#677).
- **Evidence.** The proof over `errors.wp_Is` needs `ComparableTarget S target`. Its
  `deadlineExceededError_comparable` (`Proof/errors/CtxErr.lean`) takes the typing of `S`.
- **Proposed change.** The precondition gains `isPkgInit pkg_id.context`, which pins `target` to
  `deadlineExceededError{}` (`isInit`'s `"#HDeadlineExceededTy"`). It also gains `⌜deTyped S⌝`
  (`Proof/errors/CtxErr.lean`): every error of `S` whose type is `deadlineExceededError` holds
  `deadlineExceededError{}`.
  - Server's `togRPCError`: `applyErrIs`'s tree carries `deTyped` (`apply/Base.lean`).
    `applyErrIs_valLeaf` takes it of its leaf. Its callers pass context errors, and `isCtxErr_deTypedErr`
    gives it for them.
  - Client's `contextErrToGRPCErr`: `ctxErrLeaf` carries it, from `ctxErrsErr`'s new conjunct
    (entry above).
  - The post is unchanged.
- **Decision.** Accepted (internal: premises both callers meet; the spec stops being a trust
  boundary, and the axiom `errors.IsDeadlineExceeded.wp_proof` is retired), upamanyus-agent
  2026-11-23. The server's side needs the typing fact of six trust-boundary axioms (entry above).
## 2026-11-23: `DescribeConfChange` proved; `ConfChangeType.String`/`ConfChangeTransition.String` trusted models with exact specs (builder-fprintf-leaves, #25)

- **Spec.** `Spec/go_etcd_io/raft/v3/DescribeConfChange.lean` (unchanged; `DescribeConfChange.wp_proof` an
  axiom until this change, now a theorem); new: `Spec/go_etcd_io/raft/v3/raftpb/ConfChangeType__String.lean`,
  `ConfChangeTransition__String.lean` (exact: `raftpb.ccTypeString`/`ccTransitionString`, the name table's
  entry else the decimal), against the plan's `SpecPlan/Spec/go_etcd_io/raft/v3/raftpb/ConfChangeType__String.lean`
  (assumed, some string). raftpb's package fact (`Proof/go_etcd_io/raft/v3/Base.lean`) grows by the two tables.
- **Defect.** None in a statement: the axiom's triple was unprovable only for want of models. `%v` of the
  transition and of each change's type calls their `String()`, which raftpb translated names-only, and
  Perennial's `fmt` admits such an argument only with a `stringMethodSpec`.
- **Evidence.** `Proof/go_etcd_io/raft/v3/DescribeConfChange.lean`, over Perennial `9da0efb89`'s
  `strings.Builder` and `7b2259a12`'s `fmt.wp_Fprintf`/`wp_Fprintf_bytes`. Go test
  `TestConfChangeEnumStringIsNameTable` (`examples/raft/tracecheck/msgtype_string_test.go`).
- **Proposed change.** The two methods trusted (`Code/go_etcd_io/raft/v3/raftpb.toml`; models in
  `TrustedCode/go_etcd_io/raft/v3/raftpb.lean`, `MessageType.String`'s precedent, Q9), their specs exact as
  `MessageType.String`'s (stronger than the plan's; the plan's follows when its raftpb is next reworked).
  Trust base: -1 axiom (`DescribeConfChange.wp_proof`), +2 trusted models.
- **Decision.** Trusted models approved by the coordinator under the user's delegation (2026-11-23); review
  requested on etcd-grove#25. Applied (builder-fprintf-leaves).
## 2026-11-23: `addFeatureGateMetrics.spec` -- `isFeatureGate` does not give what the body needs (featuregate-2, claim #36)

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/etcdserver/addFeatureGateMetrics.lean`, `addFeatureGateMetrics.spec`
  (the premise `isFeatureGate fg`, `Proof/go_etcd_io/etcd/server/v3/features/Defs.lean`); the plan's
  `SpecPlan/Spec/go_etcd_io/etcd/server/v3/etcdserver/addFeatureGateMetrics.lean` (over `Features.serverGate`).
- **Defect.** Unprovable over the real body (`server.go:2496-2506`) as stated. `isFeatureGate fg` is only a
  contract on `Enabled(f)` for `f ∈ serverFeatures`. The body calls `fg.(MutableFeatureGate).GetAll()`, which
  loads `f.known`: the premise owns nothing of the gate's fields, so the load cannot be stepped (and in the
  logic a `*featureGate` whose `enabled` holds the server's features but whose `known` is empty meets the
  premise, and `GetAll`'s type assertion of `nil` panics). And `GetAll` returns `known`, which holds
  `featuregate`'s own `AllAlpha` and `AllBeta` (`defaultFeatures`, cloned by `New`), not in `serverFeatures`:
  the loop's `fg.Enabled("AllAlpha")` is outside the contract.
- **Evidence.** The body read against the predicate; no proof attempted (the gate's provider,
  `features.NewDefaultServerFeatureGate.wp_proof`, is still an axiom: its post states `isFeatureGate`).
- **Proposed change.** `isFeatureGate fg` also gives `GetAll`'s contract: it returns a fresh map whose keys
  are features `Enabled` answers (the contract's feature set widened from `serverFeatures` to a set `S ⊇
  serverFeatures` the gate's `known` has, `AllAlpha`/`AllBeta` included) and whose `PreRelease` strings are
  valid UTF-8 (`labelMapOk` for `serverFeatureEnabled`'s `With`). The five proofs that destructure the
  predicate (`EtcdServer__{FeatureEnabled,NewUberApplier,Txn}`, `NewServer`, `NewServerR`) take one more
  component. Made after `NewDefaultServerFeatureGate` is proved (until then the change strengthens that
  axiom's post, a trust-boundary spec).
- **Decision.** Accepted by the coordinator; review requested on #36. Made on `featuregate-4`
  (2026-11-23), after featuregate-3 proved `NewDefaultServerFeatureGate`: `isFeatureGate fg` is now
  `∃ fi K, fg = ok fi ∗ ⌜serverFeatures ⊆ dom K ∧ featureLabelsOk K⌝ ∗ □ Enabled(f) for f ∈ dom K ∗
  □ GetAll() returns a fresh m ↦$ K` (`featureLabelsOk K`: each name and `PreRelease` valid UTF-8).
  `featuregate.featureGate.GetAll` translated and proved (over `maps.Copy`); `NewDefaultServerFeatureGate`
  gives the new components (`K = serverFeatureSpecs ∪ defaultKnown`, ASCII literals);
  `addFeatureGateMetrics.spec` unchanged, now proved (the axiom retired); the five proofs take the
  extra components.

## 2026-11-23: net/rpc model's server -- the server codec's frame read errors are sticky (`rerr`); its read specs, `newServerCodec.spec` and the loop's vocabulary follow

- **Spec.** `models/net/rpc/codec.go` (the model, trusted): `serverCodec` gains `rerr`, the first frame read
  error, which every later `ReadRequestHeader`/`ReadRequestBody` returns without reading.
  `Net/Spec/net/rpc/serverCodec__{ReadRequestHeader,ReadRequestBody}.lean`: a premise `rerr ↦ r0`; with `r0`
  not `nil` the read returns `r0` and reads nothing, otherwise as before, `rerr` then holding a frame read's
  error (`nil` after a success or a header that does not parse). `newServerCodec.spec` gives `rerr ↦ nil` and
  `closed ↦ false` too. `Net/Proof/net/rpc/ServerDefs.lean`: `readerSt` (prepared, unused) redefined over
  the frames read and the count `k` (`reqPls` via `reqPlsFrom`); `srvEnv`'s `invalidRequest` is the unit
  `struct{}{}` value (it was an interface value, of the wrong type for the load); new `rdrOwn`, `rdrMid`,
  `callReady`, `ansRes`, `errCont`, `rdErr`, `srvCodecAt`, `srvCodecOwn`.
- **Defect.** Found proving `ServeCodec`. Go's `ServeCodec` answers a request whose body read failed and reads
  on (`readRequest` returns `keepReading` true); gob's decoder keeps no read error, so the next header is
  read from the middle of the failed request. The net extension's semantics lets a read return bytes after a
  read error (a `sys` error on a cut direction with unread bytes kept), so the reader could decode bytes no
  client wrote as a request, and run a method on them without a deposit: the server's guarantee (each run
  answers a request a client deposited) is unprovable over the unchanged model.
- **Evidence.** `models/net/rpc/server.go` (`ServeCodec`, `readRequest`); Go 1.27.3's `encoding/gob`
  (`DecodeValue` resets `dec.err`); `GooseLang/Ext/Net/Impl.lean` (`ReadAvail`'s `sys` case, `ReadOutcome`'s
  break keeping a prefix); Linux: a read error comes once the unread bytes are read, then EOF
  (`examples/net/semantics`' `TestResetInNetwork`, `TestKilledWithUnreadInput`, `TestTimeoutOnBreak`), but for
  a read deadline's timeout. `nonissues/go-netrpc-server-reads-on-after-body-read-error.md`.
- **Proposed change.** As above: the model's codec, Go's behavior over Linux when the program sets no read
  deadline on a served connection (the model's claim says so, `codec.go`'s doc);
  `models/internal/rpcdifftest/run.sh` still passes. The client codec is unchanged (its reader stops at the
  first error). Not done: `Register`/`RegisterName`'s premises excluding the logging paths (entry below) could
  now go, `log.Println` being modelled and specified (`Net/Spec/log/Println.lean`).
- **Decision.** Applied (branch `models-rpc-server`) for the sticky error and the specs; the premises' removal
  pending. The sticky error narrows the model's trusted claim (no read deadlines on served connections): for
  the user to confirm.

## 2026-11-23: net/rpc model's server -- `decErr` gains a non-empty message; `CodecSpec` gains `rcv`; the net model's `OpError.Error` is never empty

- **Spec.** `Net/Proof/net/rpc/Codec.lean`: `decErr err` (a decoding error) now also says its message is not
  empty; `CodecSpec` gains a field `rcv : GoInterface → (Loc → IProp) → IProp` (what `Receiver(rcvr)` needs,
  returning a `*Receiver` with `Ψ`), and `codecIs` holds `rcvOk C v.Receiver'`. `Net/TrustedCode/net.lean`
  (trusted): `OpError.Error.impl` returns an arbitrary string that is not empty (was any string).
- **Defect.** Found stating the server's request loop. When a request's header reads but its body does not
  read or decode, `ServeCodec` answers it with `sendResponse(..., err.Error())`; with a message `""`
  `sendResponse` sends a *success* response, encoding the placeholder `invalidRequest`, which no generated codec
  lists (its `Encode` panics). Both errors that can reach there were allowed an empty message: a decoding error
  (`decErr`) and the `Read`'s `*OpError` (the model's `AnyString`). And `register`'s dispatch goes through the
  codec's `Receiver`, about which `CodecSpec` said nothing (the first part had left it "to state").
- **Evidence.** `models/net/rpc/server.go` (`ServeCodec`, `sendResponse`, `readRequest`); the generated
  codec's decoding error is `errors.New("net/rpc model: malformed value")` (`rpcgen_core.py`); Go's
  `(*OpError).Error()` starts with `e.Op` (`net.go`), measured: `TestErrorsAreOpErrors`
  (`examples/net/semantics/errors_test.go`, now checking every message starts with the operation and holds `": "`).
- **Proposed change.** As above. The client's proofs destructure the longer `codecIs` and `decErr` (patterns
  only); `errAny_opErr` is derived from the new `errNE_opErr` (`Errs.lean`). No client statement changes.
- **Decision.** Applied (branch `models-rpc-server`): strengthenings the generated codec and Go meet; the
  `OpError.Error` model change is a narrowing of trusted behaviour backed by the measured test (D14).

## 2026-11-23: net/rpc model's server -- `Register`/`RegisterName` cover only the receivers they accept without logging; a method spec must accept error answers

- **Spec.** `Net/Spec/net/rpc/Server__{register,Register,RegisterName}.lean` vs dsverify-lab's
  `Server.RegisterName.spec`/`Register.spec` (`old/dsverify/.../ServerDefs.lean`), and `errOk`/`srvServes`
  (`Net/Proof/net/rpc/ServerDefs.lean`) vs dsverify's `srvServes`/`rcvrOk`.
- **Defect.** dsverify's statements return "`nil` and the registration, or some error" for any receiver. Go's
  `register` logs (`log.Print`) before returning three of its errors (no service name, not exported, no suitable
  methods), and Perennial has no model of `log.Print` (names only), so those paths are stuck. And dsverify's
  `rcvrOk` gave `Φ reply msg` only through the method's run; Go's server also answers requests it does not run
  (the body did not read or decode, the method is not registered) with an error message.
- **Evidence.** `Net/Code/net/rpc.lean`, `Server.register.impl` (`FuncResolve log.Print`); Perennial
  `Code/log.toml` (`trusted = ["Printf", "Println", ...]`). `server.go`'s `ServeCodec` error path.
- **Proposed change.** `register`'s premise `regNameOk` (a non-empty `name` with `useName`; without it, `rcvr`
  not a nil pointer, where Go panics, and its type's name starting with an upper-case ASCII letter, where the
  model's `IsExported` is exact) and `rcvrIs`'s at-least-one-method; the remaining error (a name taken) stays.
  `srvServes` asks each service spec for `errOk S` (an error answer, message not empty, from the deposit).
  When Perennial models `log.Print` (`notes/perennial-changes.md`, 2026-11-23), the premises can go.
- **Decision.** Applied (branch `models-rpc-server`); kits register receivers of exported types with methods,
  and their specs' continuations accept `ServerError`s (Go's client returns them for any call).
## 2026-11-22: `errors.IsCtxErr` takes `isPkgInit context` (errors-is-axioms, #31)

- **Spec.** `errors.IsCtxErr.spec` (`Spec/errors/IsCtxErr.lean`); no spec-plan counterpart.
- **Defect.** Unprovable once it is no longer an axiom: the precondition pins `err` (`context.isCtxErr`)
  but gives of `target` only the cell it was read from (`Canceled` or `DeadlineExceeded`). When the two
  come from different variables, nothing says what `target` holds, and Go's `err == target` (which `Is`
  runs first) needs `target`'s type comparable (`errors.ComparableTarget`, perennial#677).
- **Evidence.** The proof over `errors.wp_Is` (perennial#677): `ComparableTarget (· = err) target` for an
  unknown `target`.
- **Proposed change.** Add `isPkgInit pkg_id.context` to the precondition: with it, `target` is a context's
  error too (`context.isCtxErr_of_Canceled`/`_of_DeadlineExceeded`), a `*errorString` or
  `deadlineExceededError{}`, both comparable. The four callers (`parseProposeCtxErr`, `PromoteMember`,
  `LeaseRenew`, `watchServer.Watch`) have it. The post is unchanged.
- **Decision.** Accepted (internal: a premise every caller holds; the spec stops being a trust boundary,
  the axiom `errors.IsCtxErr.wp_proof` is retired), upamanyus-agent 2026-11-22.

## 2026-11-22: `FollowerStats.Succ` takes the stats' mutex (prove-ps2-succ)

- **Spec.** `v2stats.FollowerStats.Succ.spec` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v2stats/`; a
  trust-boundary axiom until this change, `leader.go` names-only for it); SpecPlan's `FollowerStats.Succ.spec` already
  takes `isFollowerStats p`. Moved with it: `v2stats.isFollowerStats` (now guarding all of `Counts` and `Latency`),
  `newMsgAppV2Encoder.spec` and `startStreamWriter.spec` (premise `v2stats.isFollowerStats fs` added beside
  `fs ≠ null`), `v2EncOwn` and `swFixed` (which keep it).
- **Defect.** Not provable over the real code: `Succ` locks the stats' embedded `sync.Mutex` and updates
  `Counts.Success` and the six `Latency` fields (`leader.go:104-128`), and the premise (`fs ≠ null`) gave no mutex and no
  points-to. True of Go by its type safety, not provable in the logic (as `Fail`'s, the entry of 2026-11-21).
- **Evidence.** The translation (`Code/go_etcd_io/etcd/server/v3/etcdserver/api/v2stats.lean`, `FollowerStats.Succ.impl`).
- **Proposed change.** As above: `isFollowerStats fs` owns `Counts` and `Latency` whole (`Follower` allocates them
  with the mutex); `Succ` and `Fail` take it. Its callers discharge it: the pipeline from `pipeHandleOk` (as for
  `Fail`), the msgappv2 encoder from `v2EncOwn`, which `newMsgAppV2Encoder` builds from its new premise, which
  `streamWriter.run` takes from `swFixed`, which `startStreamWriter` builds from its new premise, which `startPeer`
  has (its premise since 2026-11-21). The user's decision (2026-11-21): an ownership premise every caller discharges
  may be added.
- **Decision.** Applied (prove-ps2-succ, 2026-11-22): `Succ` translated and proved over Perennial's `math.Sqrt`
  (mit-pdos/perennial#675, in review: `sqrt`, compiled to the square-root instruction, trusted as an arbitrary
  float), the axiom retired once the pin includes #675.
## 2026-11-22: kvraft's `StartNode`/`Run`/`RunNode` -- the start resource `S` cannot name the node's configuration, and the file invariant cannot be allocated where the crash obligation needs it

- **Spec.** `KvRaft/Spec/.../kvraft/StartNode.lean` (`StartNode.spec F rep cf S`, `S : IProp GF`), `Run.lean`,
  `RunNode.lean` (the same `S`); kvraft's `Defs.lean` (`kdFileInvK γ id n γd`, `kdWriter` over `γ.wr id`).
- **Defect.** (1) Not provable: `StartNode`'s start resource is one proposition for every `cfg`, but
  what the start needs names the configuration: the file of `cfg.Dir`/`cfg.ID`, raft's vacancy of
  `cfg.ID`, the bootstrap voters `1..cfg.Opts.Voters` (`kdCluster γ vs`), every other address's protocol
  (`newTransport`), raft's `Config` premises on `cfg.Opts`; and `newTransport` reads `cfg.Addrs`, which the
  precondition does not own. (2) Not provable: the file invariant (which holds `raftState`) is allocated
  after `RestartNode`, parameterized by its node; with a real crash (decision C) it must exist from the
  generation's start, carrying a crashed side the crash obligation can take (`inv (… ∨ crashed ∗ tok)`),
  so it cannot name the node; the writer's ghost variable `γ.wr id` is the store's, so the dead
  generation's `dmu` and the next generation's writer would share it.
- **Evidence.** `notes/kvraft-part.md`, "`StartNode` and the crash frame"; Perennial's crash adequacy
  (`DistAdequacy.lean:555`: the obligation `crashed -∗ extsCrashStart L L' ={⊤}=∗ P i L'` is fixed at the
  generation's start).
- **Proposed change.** (1) `S : w64 → GoString → Options → GMap w64 GoString → IProp GF` (id, dir, options,
  the address map), and `StartNode`'s precondition `cfg.Addrs' ↦$□ M ∗ S cfg.ID' cfg.Dir' cfg.Opts' M`;
  `Run.spec`/`RunNode.spec` pass the same indexed `S` (RunNode at the options and map it builds). (2) The file
  invariant `kdFileInvK γ id ph` over the incarnation's file names (`KdDmuNames` gains the writer variable
  `wr`, the invariant's crash token `tk`, the arm `x`): `∃ S s pb, durSt ∗ ghostVar ph.wr ½ (S,s,pb) ∗
  ((raftState S ∗ kdFileState γ id ph.x S s pb) ∨ crashed ∗ token ph.tk)`, the pending batch's record
  holding its node existentially (`∃ n, nodeArm n γ x ∗ readyEnter n … ∗ nodeRunning n q ∗ …`), the share
  `q` coming back to the writer through a saved proposition (`pb` gains its name); `kdWriter ph …`.
  Internal to kvraft's part (no client outside it); the top level allocates the file invariant at each
  generation's boot.
- **Decision.** Accepted (the kvnet-proof session, 2026-11-22; kvraft's own seam, decision C's plan).

## 2026-11-22: raft's `RestartNode` -- its client update cannot open a crash invariant (no crash token), so a client cannot keep `raftState` where a crash obligation can take it

- **Spec.** `Spec/go_etcd_io/raft/v3/RestartNode.lean`, `RestartNode.spec`: the update
  `AU <{ ∃∃ S, ▷ raftState γ cv.ID' S ∗ ⌜StorageHolds S σ⌝ }> @ ⊤ ∖ ↑N, ∅ <{ raftState γ cv.ID' S, COMM Q S }>`
  (and the RaftNoAx/KvRaft copies).
- **Defect.** Too weak for a client whose process really crashes (kvraft, decision C). Perennial's crash
  adequacy takes each generation's crash obligation at the generation's start
  (`∀ L', crashed -∗ extsCrashStart … ={⊤}=∗ P i L'`), so the next generation's exclusive start resources
  must sit, from that start on, in invariants the obligation can empty: `inv (body ∨ crashed ∗ tok)`. Raft's
  `raftState γ id S` is one (exclusive; the next `RestartNode`'s update needs it). Every other opener of such
  an invariant must refute `crashed ∗ tok` with the generation's `notCrashed`, which a thread holds only at a
  step (`wp_ncfupd`, `wp_atomic_nc`, the channel updates' `ncfupd`). `RestartNode`'s update is a plain atomic
  update fired inside `RestartNode`: the client has no token there, and on the crashed side it would have to
  produce `raftState` (taken) and `StorageHolds S σ` of its own `σ`. Borrowing `raftState` out of the
  invariant before the call loses it to a crash during `RestartNode`.
- **Evidence.** `notes/kvraft-part.md`, "`StartNode` and the crash frame (2026-11-22)". The same problem was
  met and solved for durable's sync update (`durWriteSync`, `notes/kvraft-part.md`, "`persist`", item 1).
- **Proposed change.** `RestartNode`'s update given and returning the token, as `durWriteSync`:
  `notCrashed -∗ AU <{ ∃∃ S, ▷ raftState γ cv.ID' S ∗ ⌜StorageHolds S σ⌝ }> @ ⊤ ∖ ↑N, ∅
  <{ raftState γ cv.ID' S, COMM notCrashed ∗ Q S }>` (under `[CrashGS GF]`, as `nodeCrash`). Raft's proof fires
  it before any step of `RestartNode`, where `wp_ncfupd` gives the token. Existing clients (kvdurable,
  kvreconf, the server's start paths) pass a plain update through a lemma like `durWriteSync_of_au` (the token
  unused). Raft's change, not kvraft's.
- **Decision.** Accepted as proposed (the kvnet-proof session, 2026-11-22, on the coordinator's brief), after
  checking the shape:
  - *Sound, nothing trusted moves.* The token is the state interpretation's (`HeapGS`'s
    `goose_crashGS`); raft's proof already ran the restart's ghost step under `wp_ncfupd` (the
    vacancy's arm needs it, `armed_read`), so it only lends the token to the client's update and takes it
    back (`raft_restart`'s accessor now `notCrashed -∗ |={…}=> … (… ={∅,…}=∗ notCrashed ∗ R S)`). No axiom,
    no `Assumptions` field, no Perennial change.
  - *Minimal.* The token appears once in the precondition's update and once in its `COMM`, nothing else in
    the triple changes; the same shape as durable's `durWriteSync` and raft's own trace updates (`TraceFire`,
    `TracedCap.lean`). A weaker alternative (the client update as an `ncfupd` around a plain AU) gives the
    client nothing more and needs an atomic-update rule Perennial lacks.
  - *Clients.* `restartAu_nc` (`InvNodeRule.lean`) makes a plain update one; kv, kvreconf (two), kvdurable
    (and its RaftNoAx copy) and the server's `newRaftNode` wrap theirs before the call. RaftWitness keeps its
    own (older) spec, untouched; RaftTla/RaftNoAx/KvRaft copies regenerated.
  - SpecPlan's `RestartNode` (and its `newRaft`/`NewRawNode` updates) not changed: its crash story is the
    vacancy's `raftState_crash` law, to be reconciled when kvraft's form is ported back (open).

## 2026-11-21: raft's node API -- `isCluster` holds one machine's heap (the node table), and the node predicates agree on a node's names only through it

- **Spec.** `Spec/go_etcd_io/raft/v3/StartNode.lean`, `RestartNode.lean` and the `node.*` method specs;
  `InvNode.lean`'s `isNode`, `nodeRunning`, `nodeDriver`, `nodeStopped`, `nodeConfig`, `nodeTagPin`,
  `nodeArm`, the snapshot-source and ready-token facts; `InvNodeRule.lean`'s `isCluster`. SpecPlan's
  raft node specs, likewise.
- **Defect.** Not local enough for a distributed client. `isCluster` contains `nodeTabInv`, which keeps
  `n ↦□` for every node, so it can be neither allocated in a distributed adequacy theorem's `Hstart`
  (only `[GooseGlobalGS]`) nor held by another machine. Keyed by `Loc`, the table also breaks across
  generations: a new heap can reuse a dead node's address.
- **Evidence.** `notes/kvraft-proof-plan.md` gap 2 and decision B; `notes/raft-cluster-global.md` (a),
  (b).
- **Proposed change.** An opaque node handle `nh : NodeH` (location and names; `nh.loc` for code
  values):
  - the node predicates take `nh` in place of `n : Loc`;
  - `StartNode`/`RestartNode` return `∃ nh, ⌜nd = … #nh.loc⌝ ∗ …`;
  - the node table goes, and `isCluster` is global.
  The shared predicates and the allocation lemmas are stated at `[GooseGlobalGS]` (their statements
  unchanged). Clients: kv, kvreconf, kvdurable, the etcd server, etcdstart, the trace check.
- **Decision.** Accepted (the coordinating session, 2026-11-21, option 3 of
  `notes/raft-cluster-global.md`); applied on branches `raft-cluster-global` and
  `raft-cluster-global-2` (2026-11-22). As applied:
  - the shared predicates and laws are stated over `{GF} [AllG GF] [ReceiptGS GF] [InvGS GF]` (not
    `[GooseGlobalGS]`: a fancy update's instance must be the caller's, `notes/raft-cluster-global.md`
    (d)); the node-level predicates, `nodeBoot` and `cluster_alloc(_ns,_traced)` stay under `HeapGS`
    (`bootMarshal` is a WP); the new `cluster_alloc_nb` is the global allocation without a bootstrap
    log;
  - `NodeH.installs` and `nodeInstalledIndex_installs` (`NodeInstalls.lean`): the etcd server pinned
    its node's location in a ghost variable before `StartNode` returns it, and `NodeH` is not
    `Pos.Countable` (it holds the cluster's names, functions among them); it pins the handle's
    install record's name instead;
  - kvdurable's store vocabulary (`rkvInv`, `opSlot`, `readSlot`, `kvCore`, `waitP`, `kvLb`,
    `readAns`, `kdSnapInv`, `KdNames`) moved to `kvdurable/Store.lean`, global, statements unchanged;
  - kvreconf's and kvdurable's sections lose their second `[AllG GF]` (`notes/decisions.md`, "One
    `AllG`"), which made a client's terms differ from raft's global laws.

## 2026-11-21: `kvdurable.getEntry` -- reads only persistent bytes, so a caller holding owned bytes cannot use it

- **Spec.** `Spec/github_com/mit_pdos/etcd_grove/examples/raft/kvdurable/getEntry.lean`, `getEntry.spec`
  (and its copies, RaftNoAx's kvdurablenoax and KvRaft's kvraft, `etc/copy-part.py`). No SpecPlan counterpart.
- **Defect.** Too strong a premise: the bytes must be persistent (`b ↦*□ (encEntry e ++ r)`, the rest given
  back persistent). kvraft's `getMsg` (KvRaft, issue #22) decodes the entries of a message and then its snapshot
  from the same owned bytes, and `getSnapshot` needs the snapshot's bytes owned; with `getEntry` persisting them,
  a message with both entries and a snapshot could not be decoded (`getMsg` took the premise
  `st.ents = [] ∨ st.snap = none`).
- **Evidence.** `KvRaft/Proof/.../kvraft/getMsg.lean` (fork C's report, 2026-11-21). The Go only reads `b`
  (`getUint64`, `getBytes`: subslices), so any fraction suffices; the entry's data, a subslice of `b`, must be
  read-only for `entOwn`, which the proof gets by persisting that subslice alone.
- **Proposed change.** `∀ b (dq : DFrac) e r, EntWf e → {{ … b ↦*{dq} (encEntry e ++ r) }} getEntry b
  {{ l rest; entOwn l e ∗ rest ↦*{dq} r }}` (the data slice persisted inside the proof). The one main-tree caller,
  `openStorage`, passes `dq := DFrac.discard` (its statement unchanged); kvraft's `getMsg` passes its own fraction
  and drops its premise.
- **Decision.** Accepted (the coordinator, issue #22, 2026-11-21).
## 2026-11-21: raft's node API -- no node of an id is restartable after a real crash (`nodeVacant` returns only from `node.Stop`)

- **Spec.** `Spec/go_etcd_io/raft/v3/StartNode.lean`, `RestartNode.lean`, `node__Stop.lean`,
  `RawNode__Ready.lean` (the enter wand); `InvNode.lean`'s `readyEnter` and the new laws
  `nodeVacant_arm`, `nodeCrash`. SpecPlan's raft node specs, likewise.
- **Defect.** Too weak for a crashing client: a process killed at any instruction loses its threads'
  resources, so `nodeVacant` (needed by `RestartNode`) never comes back. kvraft's crash obligation
  (`goose_dist_crash_adequacy`'s wand, given the dead generation's `crashed`) cannot be met.
- **Evidence.** `notes/kvraft-proof-plan.md` gap 1; `notes/raft-crash-law-design.md` (a).
- **Proposed change.**
  - `nodeVacant_arm : nodeVacant ={E}=∗ ∃ x, nodeVacantA ∗ nodeCrashTok` and
    `nodeCrash : crashed -∗ nodeCrashTok ={E}=∗ nodeVacant`.
  - `StartNode`/`RestartNode` take `nodeVacantA γ id x`, and `node.Stop`'s post gives it back (same `x`).
  - `readyEnter` and `Ready`'s enter wand become crash-token updates (`ncfupd E`: the client applies them
    at a step, by `wp_ncfupd`).
  - Clients: kvdurable keeps its `node.Stop` path and drops its `nodeCrashTok`; the etcd server likewise;
    kvraft's boot obligation arms.
- **Decision.** Accepted (the coordinating session, 2026-11-21, design route 1, sections (b1), (f),
  (i)); applied on branch `worktree-agent-aa878c2e224f33d0c`.
- **As applied** (2026-11-21, the implementing session):
  - "Same `x`" needs the client to know the arm the node started from. `StartNode`/`RestartNode` give
    a persistent `nodeArm n γ x` (sealed; `nodeArm_agree`). `node.Stop`'s post is
    `∃ x, nodeVacantA γ id x ∗ nodeArm n γ x`, so its precondition is unchanged.
  - `nodeCrash` also takes `isCluster γ N` and `↑N ⊆ E` (for `↑(raftN) ⊆ E`).
  - `nodeVacant_armD : nodeVacant ={E}=∗ ∃ x, nodeVacantA γ id x` (the token dropped) is for clients
    whose crash is `node.Stop`'s: kv, kvreconf, kvdurable and the server. They keep the vacancy as
    `∃ x, nodeVacantA …` where they kept `nodeVacant` (kvdurable's `Cluster.start`, `Replica.stop`,
    `Replica.crash`; the server's restart image, `rnStopImage`, `rnBootPre`'s restart).
  - `examples/lib/durable`'s `Write.spec`: the update may use `notCrashed` when it opens (handed back
    at once; `wp_atomic_nc` at the extension's step). Strictly more permissive for a client. kvdurable's
    *enter* runs in the write's update, so it needs the token there.
  - The server's `raftNode.stop` post (`Spec/go_etcd_io/etcd/server/v3/etcdserver/raftNode__stop.lean`)
    gives `∃ x, nodeVacantA …` in place of `nodeVacant`.
  - The traced `StartNode.tracedSpec` (`TracedNodeApi.lean`) and the Draft's `StartNode.gatedSpec`
    (`TracedApiDraft.lean`) changed as `StartNode.spec` did.
  - In raft's `with_tla` build (`RaftTla/`, per (f)), the trace logger's contract (`isTraceLogger`) and
    the trace check's `SyncRecorder.TraceEvent.spec` take the update in its crash-token form: the
    token is lent at the commit and handed back.

## 2026-11-20: `cache.wp_Errorf_setArgs` -- reads the maps it formats without owning them

- **Spec.** `Proof/k8s_io/client_go/tools/cache/ErrorfSet.lean`, `wp_Errorf_setArgs` (a lemma over Perennial's
  previous model of `Errorf`; no `SpecPlan` counterpart).
- **Defect.** False of Go: no ownership of the `sets.Set[string]` maps, which `fmt` reads; a concurrent write
  is the runtime's fatal `concurrent map read and map write`.
- **Evidence.** go1.27.3 `fmt/print.go:793-815`, `internal/runtime/maps/map.go:432`;
  `notes/axiom-review/errorf-setargs.md`.
- **Proposed change.** Premise: a fraction of each map's points-to, given back in the post. The one caller
  (`storeIndex.addIndexers`) passes the intersection's.
- **Decision.** Applied (fmtmodel, 2026-11-20; a strengthening of the premise, the caller's obligation discharged).

## 2026-11-20: `fmt.argsOk` (Errorf, Sprintf, Printf) -- `reflect.Value` admitted; slices; a methodless integer under a non-method verb

- **Spec.** `Spec/fmt/Errorf.lean`'s `fmt.argsOk`/`fmt.argOkAt`/`fmt.argOk`, now Perennial's
  (`Perennial/Proof/fmt/Args.lean`, `79517dbdf`), under `fmt.Errorf`, `fmt.ErrorfLeaf`, `fmt.SprintfArgs`,
  `fmt.Printf`; `SpecPlan`'s `fmt` specs use the same vocabulary.
- **Defect.** (1) The `String()` case admitted a `reflect.Value`, which Go unwraps (false: the held value's methods
  run unconstrained). (2) Read-only slices under `%v`/`%s` were admitted, which Perennial's model does not cover.
  (3) The non-method-verb integer case admitted any integer-kind type without `Format`; Perennial's requires an
  `Error() string` or `String() string` (the other such types are `ArgWf` already, or have methods the model
  does not follow).
- **Evidence.** go1.27.3 `fmt/print.go:734` (`case reflect.Value`); `notes/axiom-review/errorf-setargs.md`.
- **Proposed change.** (1) No method `CanInterface` in the `String()` case. (2) The slice calls move to
  `fmt.ErrorfSlice`/`fmt.SprintfSlice` (premise `fmt.argsOkSl`, the old one with slices), axioms. (3) As Perennial's.
  No caller passed a `reflect.Value` or used (3)'s extra types.
- **Decision.** Applied (fmtmodel, 2026-11-20).

## 2026-11-20: `metadata.AppendToOutgoingContext.spec`, `withVersion.spec`, `streamKeyFromCtx.spec`, `context.WithCancelValCtx.spec`, `context.WithTimeoutBackgroundMd.spec`, `grpc.ClientConn.NewStream.spec` -- posts fix a pure function of an allocated context

- **Spec.** The real specs above (`Spec/google_golang_org/grpc/metadata/AppendToOutgoingContext.lean`, ...), and
  the definitions in trusted contracts that use `metadata.outgoingOf` (`grpcAttemptMd`, `grpcInvokerOk`); the
  plan's `outMD` (`SpecPlan/Spec/google_golang_org/grpc/Api.lean:283`).
- **Defect.** Unprovable by any implementation: each post equates `metadata.outgoingOf` (a fixed Lean
  function) of a context the call allocates with caller-chosen metadata; a fresh allocation may be any
  location (etcd-refimpl `README.md`, "Findings").
- **Evidence.** The refimpl finding; `notes/errdesc-ghost-plan.md` §0.
- **Proposed change.** `metadata.outMD ctx md` (the plan's `outMD`, with `Option` metadata: the 2026-11-18
  entry below) in place of `outgoingOf`: each spec takes `∀ md`, `outMD ctx md` in its precondition, and
  states the result's `outMD` at `md` (`mdAdd md k v`, `mdSet md …`, `md`, `none`); `streamKeyFromCtx`
  returns `streamKeyOf md`; `grpcAttemptMd conn om md` over the metadata `om` the attempt contract's
  precondition relates to the context.
- **Decision.** Accepted (the user's soundness fix, task of 2026-11-20); applied on branch
  `prove-errdesc/2026-11-20` (stage 1).

## 2026-11-18: `leaseStep`'s grant -- a server-chosen id is fresh in the history, the plan says only "not live"

- **Spec.** `SpecPlan/Spec/go_etcd_io/etcd/api/v3/Model.lean`, `leaseStep` (`.leaseGrant`: `σ.leases id' = none`);
  the real counterpart `writeGrantG` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/ProposeOn.lean`), read by
  `v3rpc.opGrantT`'s `.leaseGrant` row (frozen `opGrantTN`, `notes/auth-lease-s4-freeze.md`, "Thaw 1").
- **Defect.** Too weak for a user: a client holding a persistent grant update (auth on) cannot rule out a
  re-grant of a revoked id, so a later re-delivered put could re-attach a key to it; the auth-lease driver's
  check 6 (keys of a revoked lease stay deleted) is unprovable.
- **Evidence.** `questions.md` (auth-lease S4, "Item 9, the Cell: BLOCKER", 2026-11-18); Go: `EtcdServer.LeaseGrant`
  draws `r.ID` from `reqIDGen` while it is 0 (`v3_server.go:436`), ids distinct per member prefix (`kvGrantIds`).
- **Proposed change.** Real spec (done, approved): `writeGrantG` gains `∀ g, rqRevGrantId γk.lm rq₀ = some g → ∀ r ≤
  σ.rev, ∀ kv ∈ (σ.at r).kvs, kv.lease ≠ 0 → kv.lease ≠ g`. Plan: `leaseStep`'s chosen-id case (`id = 0`) adds
  `id' ∉ σ.granted` (the plan's own history of granted ids), which implies the real form.
- **Decision.** Real spec: accepted (the user, 2026-11-18, option (A), via etcd-grove-03). Plan change: pending.
## 2026-11-18: `SpecPlan/Spec/google_golang_org/grpc/Api.lean` `ctxInMD_agree.spec` -- unprovable from the definitions, false in the intended model, and used by no spec or proof

- **Spec.** `ctxInMD_agree.spec` (`Api.lean:922-925`: `ctxInMD ctx o ∗ ctxInMD ctx o' ⊢ ⌜o = o'⌝`, and the
  same for `ctxPeerCN`); the real counterpart is the perheap redesign's `metadata.ctxInMD`
  (`notes/perheap-scope.md` §2, not yet in the tree; today `metadata.incomingOf`, a pure opaque function).
- **Defect.** An entailment with a pure conclusion over a per-heap relation (wording corrected after the
  Scope's review 2, (3)). With `ctxInMD` defined over Perennial's `context.ctxValue` (what makes the refuted
  `incomingOf_cancelCtx`/`incomingOf_cancellableContext` provable, `/shared/tmp/perheap/Probe.lean`) it is
  **unprovable from the definitions**: `ctxChain`'s root may be a context of a foreign type with a `Value` WP
  form (`Perennial/Proof/context/CtxValue.lean:79-82`; any chain can reach one: at another key a `valueCtx`
  continues the chain, `:90-94`), and a partial-correctness WP admits every result; the leaves have no
  agreement either. It is **false in the intended model** (in a run with a real transport `MD`, a context whose
  `Value` diverges carries both `none` and `some f`). It is **consistent as a Lean axiom** (interpret the leaf
  as `False`: `some` is never derivable and agreement holds trivially, making grpc's producers vacuous). As an
  opaque with trusted transfer entailments it is consistent only with leaves indexed by the heap's names,
  producers restricted to immutable chains, and an intended model (the review-1 m1 attack otherwise crosses
  worlds).
- **Evidence.** `notes/perheap-scope.md` §5; the incomingof refutations (`notes/axiom-review/incomingof.md`,
  `notes/incomingof-crossworld.md`); reviews 1 and 2 of the perheap Scope (`/shared/tmp/perheap/review-1.md`,
  M1, M2, m1; `/shared/tmp/perheap/review-2.md`, (3)). **Unused:** no `SpecPlan/` spec and no
  `examples/specreq` snippet uses it (its only mentions: the definition, `Api.lean:923`, and
  `notes/specs-only/integration-I3.md:65`). Its two would-be consumers in the real tree are restated with one
  metadata value from one producer (`notes/perheap-scope.md` §3, §4.2, §4.3: `ctxBound` indexed by the token,
  `AuthInfoFromCtx` taking the token, `grpcAccepted` the source of the `md` a spec is about).
- **Proposed change.** Delete `ctxInMD_agree.spec` (both halves) from `SpecPlan/`; keep `ctxInMD_persistent`,
  `rpcCtx_inMD`, `ctxInMD_background`; specs that would use agreement take the metadata (or the token) as a
  parameter.
- **Decision.** Accepted (decided by etcd-grove-03, 2026-11-18, the perheap Scope's Q2): both halves deleted from
  `SpecPlan/` in the perheap step 0 commit.

## 2026-11-18: `SpecPlan/Spec/google_golang_org/grpc/Api.lean` `errView` -- no case for an error wrapping a status error; no message-only view

- **Spec.** `errView` (`Api.lean:266`), `plainErr` (`:256`); real counterparts: `status.FromError.spec`
  (`Spec/google_golang_org/grpc/status/FromError.lean`) and the perheap redesign's `descIs`
  (`notes/perheap-scope.md` §2.2).
- **Defect.** Incomplete, not unsound: grpc v1.84.0's `FromError` (`status/status.go:112-125`) gives an error
  wrapping a status error the wrapped code with message `err.Error()`; `errView` covers status errors, plain
  errors (`Unknown`) and `nil` only. The server's and client's description reasoning (`togRPCError`'s
  fallback, `rpctypes.ErrorDesc`, the handler outcome) needs the message without the code, for wrap errors too
  (mvcc's `fmt.Errorf("…%w", ctx.Err())`).
- **Evidence.** Review 1 of the perheap Scope, m4; `Proof/go_etcd_io/etcd/server/v3/storage/mvcc/InvStore.lean:5632`
  (`rangeKeysErr`), `…/v3rpc/ServerKVOn.lean:961`.
- **Proposed change.** Add `descIs err m` (the message `FromError(err).Message()` returns: `nil` and `""`; an
  error without `GRPCStatus`, wrapping or not, and its stable `Error()`; a status error's message), with the
  value pin (`∀ y : EtcdError, err = mkOk #y → m = y.desc`), and `descIs_of_errView`; `errView` unchanged.
- **Decision.** Pending: with the perheap Scope's Q4 (the user).

## 2026-11-18: k8s `trace.Trace.LogIfLong.spec`/`Step.spec` -- false on a nil receiver

- **Spec.** `Spec/k8s_io/utils/trace/Trace__LogIfLong.lean` (the axiom `trace.Trace.LogIfLong.wp_proof`),
  `Trace__Step.lean` (a named hypothesis of the reflector's `list`), and `New.lean` (the axiom
  `trace.New.wp_proof`). No SpecPlan counterpart.
- **Defect.** Unprovable: both took any `t : Loc` with precondition `True`, but both lock `t.lock`
  first (k8s.io/utils `trace/trace.go:161-169,207-212`), so a nil `t` panics (nil dereference).
- **Evidence.** The Go code; a closed program `(*trace.Trace)(nil).LogIfLong(0)` panics, yet the axiom
  gave it a triple.
- **Proposed change.** A pure opaque fact `trace.fromNew t` (`Proof/k8s_io/utils/trace/Defs.lean`),
  which `New`'s post gives and `Step`/`LogIfLong` require. Opaque, not `t ≠ null`, so that a reference
  model of `New` returning `nil` still meets the spec, reading it as `True`. The callers
  (`RealFIFO.Pop`, `Reflector.list`, `processorListener.run`) get it from their `New` call. The same two
  axioms, restated.
- **Decision.** Accepted (the coordinator's list, 2026-11-18); applied on branch `axthm/2026-11-18`.

## 2026-11-18: grpc health `SetServingStatus.spec`/`ServingStatus.String.spec` -- a `val` argument admits a panic value

- **Spec.** `Spec/google_golang_org/grpc/health/Server__SetServingStatus.lean`,
  `Spec/google_golang_org/grpc/health/grpc_health_v1/HealthCheckResponse_ServingStatus__String.lean`
  (both axioms). No SpecPlan counterpart.
- **Defect.** Unsound: the status was any `val`, a panic value included; applying a function to it
  unwinds to that panic, so the post can never hold, and `String`'s axiom (precondition `True`) gives a
  triple no execution meets.
- **Evidence.** The semantics of application to a panic value (Perennial's panic propagation).
- **Proposed change.** The status a `w32` (`HealthCheckResponse_ServingStatus` is `int32`), passed as
  `#status`/`#st`. The one caller (`healthNotifier.startServe`) passes the translated constant
  `HealthCheckResponse_SERVING`.
- **Decision.** Accepted (the coordinator's list, 2026-11-18); applied on branch `axthm/2026-11-18`.

## 2026-11-18: `prometheus.observerSpec` -- `Observe`'s argument any `val`

- **Spec.** `Spec/github_com/prometheus/client_golang/prometheus/HistogramVec__WithLabelValues.lean`
  (`prometheus.observerSpec`, the post of the axiom `HistogramVec.WithLabelValues.wp_proof`).
- **Defect.** Unsound, as the health specs above: `∀ f : val` includes a panic value.
- **Evidence.** As above; `gaugeSpec` and the mvcc/backend/WAL observers already take `x : w64`.
- **Proposed change.** `∀ f : w64`, `(Val #f)`. The five users (`EtcdServer.Range`/`Txn`/
  `processInternalRaftRequestOnce`, rafthttp's `snapshotSender.send`/`snapshotHandler.ServeHTTP`) pass
  `time.Duration.Seconds`'s `w64`.
- **Decision.** Accepted (the coordinator's list, 2026-11-18); applied on branch `axthm/2026-11-18`.

## 2026-11-15: real bbolt's `flock.spec`, `DB.close.spec_owned` and writer invariant -- the descriptor's `flock` lock unaccounted

- **Spec.** `Proof/go_etcd_io/bbolt/Open/Flock.lean` (`flock.spec`, internal), `Open/Close.lean`
  (`DB.close.spec_owned`, internal), `Inv/Locks.lean` (`wdbCoreG`: the descriptor and the `path` field), the
  internal specs naming the database's descriptor (`fdatasync.spec`, `Tx.write` ext, the remaps', `Open/Core`'s,
  `DB.loadFreelist`'s pre).
- **Defect.** Unprovable after the merge of `wal-int` `7fe119fb19` (the file-lock semantics, pending the
  user's review): `OsFd` gains lock fields (`ofd`, `flk`), `syscall.Flock` changes them (`lockOut`) and
  `os.File.Close.spec` takes the description's lock tokens (`lockToks`). bbolt's `flock` kept the
  descriptor unchanged, and `close` had no token for `funlock`/`Close`.
- **Evidence.** The full build: `Proof/go_etcd_io/bbolt/Inv/Locks.lean:293` (`⟨p.ino, true, true⟩`: 3 of
  `OsFd.mk`'s 5 fields), then `Open/Flock.lean`, `Open/Close.lean`, `Open.lean` against the new
  `syscall.Flock.spec`/`os.File.Close.spec`.
- **Change (made).** As minibolt's on `wal-int`: `flock.spec` takes `d.flk = none` and returns, on `nil`, the
  descriptor `d.setLk .flock (some ex)` with its `lockTok`, on an error `d` unchanged; `close.spec_owned`'s file
  takes `lockToks fd d` (its `funlock` passes the `flock` token through, `File.Close` gets both); the database's
  descriptor after `Open`'s `flock` is `dbFd i` (`⟨i, true, true, none, some true⟩`); its token rides with the
  `path` field in the writer's core (`dbPathLk db p fd`, `wdbCoreG`), which only `Open`, `close`, `loadFreelist`
  and the remaps touch. No exported statement changed (`Open.spec`, `DB.Close.spec` unchanged).
- **Decision.** Repair made on `wal-lean` (session 3, `notes/wal-units/lean-integration.md`), following the
  coordinator's instruction ("rebuild bbolt and repair as minibolt was"); stands or falls with the lock
  semantics' review.

## 2026-11-15: the etcd examples' closed theorems -- over no file extension, but `fileutil`'s initializer needs one

- **Spec.** The closed theorems of the etcd and Kubernetes examples (`Proof/.../examples/{etcd,k8s}/*/Adequacy.lean`
  and their restatements in `Results.lean`): `etcd_{compacted,putget,putget3,restart1,lease,leasegrant,leaseexpiry,
  leasecatchup,compactwatch,txnlin,partition}_adequate` (`_safe`), `etcd_partition_watch_adequate`, `k8s_compactor{,
  _partition}_adequate`, `k8s_etcd3{,_cluster,_partition}_adequate`, and, through the same cause, `etcd_{auth,auth3,
  watch,cache}_adequate`.
- **Defect.** Unprovable on `wal-lean`: they ran over `TrivialExt.lean`'s `[idIssueExt]`, but `fileutil` (now
  translated with bodies) has a package `init` (lock_linux.go) that probes `F_OFD_GETLK` through
  `syscall.FcntlFlock`, whose model is over the Linux file extension, and the server imports `fileutil`, so every
  etcd program's `wp_initialize'` takes `[ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]`.
- **Evidence.** The full build of `wal-lean` (session 2 of `notes/wal-units/lean-integration.md`): 13 adequacy
  modules fail with `failed to synthesize HasExt Fs.fsExt` (the other four import `putget`'s or `partition`'s and
  were not attempted).
- **Change (made).** Each theorem runs over `etcdFsExts` = `[idIssueExt, fsExt]` (`lib/etcdstart/FsExts.lean`; the
  file extension's own semantics `fs_semantics`, no premise on the environment; its ghost state `fs_interp`) and
  takes one new premise, `Hfs : Fs.FsInit (extLocal Fs.fsExt σ.world)` (the file extension's initial state: no
  process state, nothing logged, every file named and on disk, the roots well formed), as the osfs programs'
  results do. The conclusion is unchanged. The proofs use none of the extension's start resources (the probe takes
  no extension step, `syscall.FcntlFlock.wp_getlk`).
- **Decision.** The user's, option (A) (2026-11-15; the alternatives were a trust-boundary fact for `fileutil`'s
  initializer, or a names-only second translation of `fileutil` for the server). Made on `wal-lean` (session 3 of
  the log, which lists the restated theorems for the user's review).
## 2026-11-16: the client watch's element (`watchStateRespOk`, `client_Watch_field`) -- too weak for a user: a watch response's close error has no known dynamic type

- **Spec.** `Proof/go_etcd_io/etcd/client/v3/WatchStateDefs.lean`, `watchStateRespOk` (and the server-side
  `rawRespOk`), the element of every client `Watch` spec (`Spec/go_etcd_io/etcd/client/v3/
  Client__Watch*.lean`, `client_Watch_field`); the plan's client watch (`SpecPlan/Spec/go_etcd_io/etcd/
  client/v3/`) states no close error at all.
- **Defect.** Too weak: the error arm gives only `statusErrOk v.closeErr'`. k8s's `watchChan.startWatching`
  hands `wres.Err()` to `sendError`/`isCancelError`, which need the error's dynamic type (one of
  `clientErrTys`, a leaf) and, for an `*errors.errorString`, that it is a pointer (`kErrOk`'s `==` with
  `context.Canceled`). The placeholder `clientWatchCE.spec` asked `clientErr` and `errCellOk`; `errCellOk`
  is FALSE: a refused create's close error is `rpctypes.Error(errors.New(resp.CancelReason))`, an
  `*errors.errorString` holding the server's message (permission denied, `"mvcc: watcher range is empty"`).
- **Evidence.** `watchChan__startWatching.lean`'s pending hypothesis (7f-5a-P step 5); Go:
  `nonissues/etcd-watch-refused-create-err-plain.md` (its test); the stream errors' shape:
  `examples/k8s/etcd3/streamerr_test.go` (T-CE).
- **Proposed change.** New client vocabulary `errPtrOk e` (an `*errors.errorString` error is a pointer) and
  `closeErrOk e := statusErrOk e ∗ ⌜(e ≠ nil → clientErr e) ∧ errPtrOk e⌝`; the element's error arm, `run`'s
  published close error (`closeErrPub`), the stream's `closeErr` field and the receive errors (`errP`) carry
  `closeErrOk` in place of `statusErrOk`. Needs the trusted `cliStreamErr` to give `errCellOk` (T-CE).
  startWatching then uses the client's `Watch` spec instead of `clientWatchCE.spec`.
- **Decision.** Accepted with `errPtrOk`, not `errCellOk` (etcd-grove-81, 2026-11-16); T-CE approved (same).

## 2026-11-15: `fmt.ErrorfPlain.spec` (trust boundary) -- false for a flagged `w` verb (`%+w`, `%-5w`): the premise `¬ List.IsInfix "%w" format` lets them through

- **Spec.** `Spec/fmt/ErrorfPlain.lean`, `fmt.ErrorfPlain.spec`; its axiom `fmt.ErrorfPlain.wp_proof`
  (`Proof/fmt/ErrorfPlain.lean`). No SpecPlan counterpart.
- **Defect.** False of Go: a `w` directive with flags, width or precision has no `%w` infix, parses as
  a `w` directive (`fmt.fmtDirectives`), which `fmt.argsOk fmt.errorfVerbs` admits, and Go's
  `doPrintf` wraps at every `w` verb (`fmt/print.go:1051-1052,1146-1147`, go1.27.3): `Errorf` returns a
  `*fmt.wrapError`, not the leaf `*errors.errorString` the post claims. Latent: the two callers
  (`rafthttp.checkPostResponse`, `streamReader.dial`) use literal formats with no `w` verb.
- **Evidence.** `notes/axiom-review/errorfplain.md` (k8s 7f-5a-P, 2026-11-15); the counterexample
  `examples/axiomcx/errorfplain` (`errors.Is(fmt.Errorf("%+w", io.EOF), io.EOF)` is true).
- **Proposed change.** The premise becomes E3's (`notes/k8s-7f5a-draft.md` §11.3): `∃ ds,
  fmt.fmtDirectives format = some ds ∧ ∀ d ∈ ds, d.verb ≠ W8 119`; the post unchanged. Evidence of the
  new premise: `examples/premisefix/errorfwrap` (`TestNoWDirectiveGivesErrorString`, 200000 random
  formats). The callers discharge it by `refine ⟨_, rfl, ?_⟩; decide`.
- **Decision.** Accepted (etcd-grove-81, 2026-11-15; branch `errorfplain-fix`).

## 2026-11-15: `applyAll.spec` (proof sketch) -- the merge's guard is no longer only `m.term = raftTerm`, `index ≤ appliedi`: the verified fork defers a merge inside the replay window

- **Spec.** `SpecPlan/Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__applyAll.lean`, `applyAll.spec`
  (its proof sketch and "Changes" paragraph; the statement is unchanged); the real spec
  `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__applyAll.lean`, `applyAll.specBatch`.
- **Defect.** The sketch describes the merge's select at the pin as "the code's" guard (`m.term = raftTerm`,
  `index ≤ appliedi`, then `createMergedSnapshotMessage`/`sendMergedSnap`). The verified Go code changed
  (restart3 A1, route (A) via A-g, approved by the user 2026-11-15): the goose fork's commit `6e8f0c004`
  adds a third test, `ep.appliedi < s.consistIndex.ConsistentIndex()` (inside the replay window) under
  which the merge is replaced by `s.ReportSnapshot(m.GetTo(), raft.SnapshotFailure)`, and reports a
  message dropped by the term or index guard failed too (D-A0-6). The sketch's callees miss
  `consistentIndex.ConsistentIndex`, `raftpb.Message.GetTo` and `ReportSnapshot`.
- **Evidence.** `notes/restart3-a0-draft.md` §3 and §8 (the change, the Go runs: the guard fires and the run
  stays correct; unreported drops wedge a follower); the real proof `applyAll.wp_proofBatch`
  (`Proof/.../EtcdServer__applyAll.lean`, `wp_ci_get` for the guard's read, `ReportSnapshot` on each drop).
  The plan's statement already had no window premise, so it needs no change; the real spec's window row
  (`winNoMergedSendR … ∗ T ∗ srvSnapBagN`) is deleted, converging toward the plan.
- **Proposed change.** The sketch's merge paragraph and "Changes" paragraph name the window test, the
  `ReportSnapshot` on a deferred or dropped `MsgSnap`, and the three callees. Statement unchanged.
- **Decision.** Accepted (decided by etcd-grove-81 with the A-g route, 2026-11-15; text only; the restart3 A1
  commit that applies it).

## 2026-11-14: `leaseCheckFrom` (the lease checks' and lease methods' posts) -- admits the empty user unbound

- **Spec.** `Proof/go_etcd_io/etcd/server/v3/etcdserver/LeaseCheck.lean`, `leaseCheckFrom` (the lease-keys
  plan's Part B vocabulary, frozen 2026-10-31), in the posts of `EtcdServer.checkLease{Renew,Leases,TimeToLive}.spec`
  and `EtcdServer.Lease{Leases,Renew,TimeToLive}.spec`; its stream form `v3rpc.leaseCheckT`
  (`api/v3rpc/InvLeaseKeepAlive.lean`, through `infoBoundTM`), in the keep-alive stream's `kaDn`. The spec plan's
  `SpecPlan/Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__checkLeaseRenew.lean` (and the other two) state
  nothing of the principal on success: no plan change.
- **Defect.** Too weak. With auth on, the principal is named through `infoBoundM` (`ReqOn.lean`), whose first
  disjunct admits `info.Username' = ""` unbound to the context; for an absent or keyless lease, where the keys'
  verdict `K info` holds trivially, a proof may pick the empty user, so the post does not say "authenticated".
- **Evidence.** The code refuses it: `checkLeaseRenew`, `checkLeaseTimeToLive`, `checkLeaseLeases` return
  `auth.ErrUserEmpty` for a `nil` auth info (`v3_server.go:585, 617, 764` at the pin `2eaeb872bc`); the Scope's
  E2 (`notes/auth-lease-scope/zz_authlease_rows_test.go`) shows it on every lease method, keyless leases included.
  The three check proofs already establish the stronger disjunct (`infoBoundM_of_ctxBound`'s last step,
  `principalBound_of_ctxBoundOrTLS`).
- **Proposed change.** `leaseCheckFrom`'s principal: `□ (⌜E.authOn = true⌝ → principalBound s E.authMode ctx
  (some info))` in place of `infoBoundM E.authOn s E ctx info`; `leaseCheckT`'s: `□ (⌜E.authOn = true⌝ →
  principalBoundT s E.authMode tok info)` (new, `principalBound` over the token) in place of `infoBoundTM`
  (deleted). The TLS fallback (`srvTLSId`) stays admitted: its common name may be empty (E8). No other
  statement text changes; the proofs of the three checks, `leaseCheckFrom_mono`, `leaseCheckFrom_ctx` and
  `leaseCheckT_of_from` are repaired.
- **Decision.** Accepted (Q3 and the CP0 decision, etcd-grove-81, 2026-11-14; branch `auth-lease`, S1).

## 2026-11-14: the mode-`on` KV model (`kvEntryOn`) -- a refused revocation would be applied once the model has leases

- **Spec.** `Proof/go_etcd_io/etcd/server/v3/etcdserver/KVAuthModel.lean`, `kvEntryOn`'s refusal guard
  `apply.isKVKind (apply.dispatchKind rq) = true ∧ ¬ kvGranted s.1 rq`; the auth-lease Scope's Draft
  (`notes/auth-lease-scope.md` §2.3), which replaces `kvGranted` by `kvGrantedL` with a `.leaseRevoke` case.
- **Defect.** Wrong once the auth-on model admits revocations (S3): `isKVKind` excludes `.leaseRevoke`, so the
  Draft's revocation case of `leaseGrantedM` is never consulted and a revocation the auth layer refuses
  (`authApplierV3.LeaseRevoke`'s `checkLeasePuts`, `apply/auth.go:191-196`) would delete the lease's keys in
  the model. Today harmless (the mode-`on` log has no lease request, `plainEntryOn`).
- **Evidence.** The S0 probe (`Scratch/AuthLeaseProbeModel.lean` of the `auth-lease` worktree); `apply.authChecks`
  (`apply/Chain.lean:153`) includes `.leaseRevoke`, `isKVKind` (`apply/InvRequest.lean:299`) does not.
- **Proposed change.** The guard over `authKVKind k := isKVKind k || k == .leaseRevoke`, in S2's Draft of the
  triple-state model (`kvEntryOnL`).
- **Decision.** Accepted (CP0 item 3, etcd-grove-81, 2026-11-14); applied in S2's Draft.

## 2026-11-14: `Http` headers -- Go rewrites header values, adds request headers, decompresses gzip

- **Spec.** `SpecPlan/Spec/net/http/Api.lean`: `hdrView` (the client's view of committed response
  headers), `srvReq r R rd` (the handler's view of the request's headers), the response writer's
  `Flush`; the real boundary's `srvView`, `reqAt`, `hdrsReady`, `Flush_spec` (`Proof/net/http/`).
- **Defect.** Unsound: Go's server turns CR/LF in a response header value into spaces, its client
  trims values and drops non-token keys, and decompresses a body whose handler set
  `Content-Encoding: gzip`; the handler sees `Accept-Encoding`, `User-Agent`, `Content-Length` the
  client never set, and trimmed values; `Flush` on an uncommitted writer commits `200`.
- **Evidence.** The independent review of `http-boundary-fix` (etcd-grove-81, 2026-11-14);
  `examples/premisefix/{httpgzip,httphdr,httpreqhdr}`.
- **Proposed change.** As the real boundary on `http-boundary-fix`: committed response headers
  `respHdrsOk` (token keys, `hdrValOk` values, none of `respNoKeys`); the handler's request headers
  `reqHdrView R.hdr hs` (trimmed, but at `reqTpKeys`); `Flush` of a committed writer.
- **Decision.** Pending (trust-boundary specs of the plan).

## 2026-11-14: `Http.roundTripperOk` -- a response's status may be the server's own, not a handler's

- **Spec.** `SpecPlan/Spec/net/http/Api.lean`, `roundTripperOk` (and the header's "The response's
  status and headers are the handler's"), `reserve.spec`; the real spec `http.roundTripperOk`,
  `http.reserve` (`Proof/net/http/`).
- **Defect.** Unsound: `RoundTrip`'s post gives `respPre P R τ st hs` of a status that may be one
  Go's server answered with itself, running no handler (`400`, `417`, `431`, `501`, `505`), which no
  premise puts in `P.resp`. (The plan's tickets already follow `onceOnly`, the real boundary's other
  finding of the same review.)
- **Evidence.** The network fault review (etcd-grove-81, 2026-11-14);
  `examples/premisefix/httpsrvstatus`.
- **Proposed change.** As the real boundary on `http-boundary-fix`: `reserve` asks of the protocol
  family that each member admits those statuses at any headers/bytes (`Proto.srvOk`, with
  `srvStatuses`), or the post splits handler and server answers.
- **Decision.** Pending (a trust-boundary spec of the plan; the real one fixed on
  `http-boundary-fix`, awaiting review).

## 2026-11-12: `Bucket.node.spec`, `Cursor.node.spec` (internal) -- no panic promised on a deleted handle

- **Spec.** `SpecPlan/Spec/go_etcd_io/bbolt/Bucket__node.lean`, `SpecPlan/Spec/go_etcd_io/bbolt/Cursor__node.lean`
  (internal); no real spec.
- **Defect.** Unsound: `Bucket.node` begins with `common.Assert(b.nodes != nil, ...)`
  (`bucket.go:867`), and `DeleteBucket` sets `child.nodes = nil` on the handle it deletes (`:321`).
  A deleted handle keeps its persistent `bktH` (and its cursors their `boltCur`), so the pre
  `wtxCore ∗ bktH b p` holds where Go panics; `Cursor.node` calls `c.bucket.node(...)` when the
  stack has no leaf node, with its currency `C.bkts b = some p` only as a hypothesis of its post.
- **Evidence.** The 2026-11-12 review of the bucket-handle change (`9fb353a5d1`), finding 1. No
  public triple is affected: each supplies `bktUse`, from which `wtxCore_bktOwn` gives the currency.
- **Proposed change.** `⌜C.bkts b = some p⌝` a premise of both (the cache holds the handle, so it
  is not a deleted one: `DeleteBucket` drops it from `bkts` before clearing its `nodes`); both posts
  keep `C'.bkts = C.bkts` (materializing nodes touches no bucket cache), so a caller's later calls
  keep it. Callers: `Put`, `Delete`, `CreateBucket*`, `Cursor.Delete`, `DeleteBucket` (its `seek`
  on the parent), `SetSequence`/`NextSequence` get it from their `bktUse` by `wtxCore_bktOwn`;
  `node.childAt` from a cached node's bucket; `spill`/`rebalance` walk the cached handles
  (`b.buckets`, `bucket.go:860`).
- **Decision.** Accepted by the coordinator, 2026-11-12. Applied in `c1297a6c6d`.

## 2026-11-12: bbolt's bucket handles -- a generation counter in the view is unobservable, redundant state

- **Spec.** `SpecPlan/Spec/go_etcd_io/bbolt/Model.lean` (`TxView.gen`, `TxView.gens`, `TxView.dropBkt`), `SpecPlan/Spec/go_etcd_io/bbolt/Api.lean`
  (`bktH tx γ b p gs`, `boltCur … gs …`, `bktH_live`), and every triple taking a handle (`Tx.Bucket`,
  `Tx.CreateBucket(IfNotExists)`, `Tx.DeleteBucket`, `Tx.Cursor`, `Tx.ForEach`, `Bucket.*`,
  `Cursor.*`). Real spec: `Spec/go_etcd_io/bbolt/Api.lean` (`boltBkt tx b n g`, the same counter).
- **Defect.** A handle is valid while the per-path counters `T.gens p` equal those it was made at;
  `DeleteBucket` bumps them. No operation lets the client observe the counter: it is state in the
  client's view that exists only to invalidate stale handles, which ownership already does (using
  a bucket takes its token, deleting it consumes the token). The user, 2026-11-12: "it was
  unobservable state. It introduced a redundancy in the specs which we found was not necessary by
  instead using ownership."
- **Evidence.** What the counter excludes is real (`nonissues/bbolt-deleted-bucket-handle.md`: a
  handle used after delete and re-creation panics in `Put`), and Go has a field that says which
  handle is current: in a write transaction `Tx.Bucket`/`Bucket.Bucket` return the parent's cached
  `*Bucket` (`bucket.go:89-110`), `DeleteBucket` removes the cache entry (`bucket.go:318`),
  `CreateBucket` returns a newly allocated one (`bucket.go`, `return b.Bucket(newKey)`;
  `newBucket`, `:116`). A read transaction has no cache (`bucket.go:50`) and cannot delete.
- **Proposed change.** Write transactions: ownership of buckets, `bktOwn tx γ p o q` (fractional;
  `o : Option Loc` the parent's cache entry for `p`), the only handle predicate of a writer.
  `Begin(true)` gives `bktOwn tx γ p none 1` for every bucket path of the data; a lookup turns `o`
  into `some b` (fraction 1 to fill the cache), `CreateBucket` gives `bktOwn … (some b') 1`,
  `DeleteBucket` consumes the full tokens of the deleted bucket and every bucket below it. Read
  transactions: a persistent `bktH tx γ b p` without generations. One handle premise by cases
  (`bktUse`), so each function keeps one triple. `TxView.gen`/`gens` removed; `bktH_live` restated
  over `bktUse`. Moves no spec above bbolt (none names a handle); the real proved bbolt converges
  to it later.
- **Decision.** Accepted by the user, 2026-11-12 ("I want the ownership version"); read
  transactions keep a persistent handle (the coordinator's proposal: no Go operation can
  invalidate one, and etcd's shared read transaction caches handles across goroutines,
  `read_tx.go:49, 97-104`). Applied in `9fb353a5d1` (with the departures recorded there: `Tx`,
  `Writable`, `Cursor` and `openBucket` take only the persistent `bktH`, which they need alone and
  `bktOwn_bktH` gives from a token; the root's handle, in both kinds, is the persistent `bktH`, which
  `Tx.Cursor` returns; every cursor move, `Next`/`Prev`/`Delete` included, takes the handle premise,
  since without generations a deleted and re-created bucket can leave the view as it was; the
  lookup token is `bktTok`; the data's bucket paths `Ent.bktPaths`, `Ent.bktsUnder`).

## 2026-11-12: `Tx.DeleteBucket.spec`, `Bucket.DeleteBucket.spec` -- the empty name's error arm is false after the first leaf is emptied

- **Spec.** `SpecPlan/Spec/go_etcd_io/bbolt/Tx__DeleteBucket.lean`, `SpecPlan/Spec/go_etcd_io/bbolt/Bucket__DeleteBucket.lean`; real spec
  `Spec/go_etcd_io/bbolt/Tx__DeleteBucket.lean` (D-M: either error, true).
- **Defect.** Unsound: `ErrIncompatibleValue` only when `kb = [] ∧ T.ents p = []`, else
  `ErrBucketNotFound`.
- **Evidence.** `c.seek("")` descends to the first leaf; a leaf node emptied by the transaction's
  deletes gives a nil key, `bytes.Equal([]byte{}, nil)`, flags 0: `ErrIncompatibleValue`
  (`bucket.go:296-305`) with buckets left. Test:
  `nonissues/bbolt-deletebucket-empty-name/emptied_leaf_test.go` (2000 buckets, first 50 deleted:
  `incompatible value`).
- **Proposed change.** For `kb = []`: either error, the transaction unchanged (the frozen spec's
  arm). No caller passes the empty name.
- **Decision.** Accepted (coordinator, 2026-11-12; a sound repair to the real spec's form).
  Applied in `9fb353a5d1` (the `kb = []` arm before the lookup: either error, the transaction
  unchanged).

## 2026-11-12: `Model.lean` -- no laws over the data model

- **Spec.** `SpecPlan/Spec/go_etcd_io/bbolt/Model.lean` (`Ent.setKey`, `modAt`, `atPath`, `curEnts`, `bktAt`).
- **Defect.** Too weak for users: nothing states lookup after a put or delete, the cursor order
  after a put, or what `modAt` leaves at other paths; each client (the backend's range and
  compaction proofs) would re-derive them.
- **Evidence.** The 2026-11-12 strength review (etcd's server path); `examples/specreq/bbolt/
  backend.go`'s range-after-put in `ReqBackendBatch`.
- **Proposed change.** Pure laws as `def … .spec : Prop` in `Model.lean`: `atPath` after `modAt`
  (same path, other paths), `setKey` then lookup, `curEnts` of `setKey` (sorted insertion/removal),
  `wf` preserved by `setKey`/`modAt` under the entry bounds.
- **Decision.** Accepted (coordinator, 2026-11-12; adds laws, changes no triple). Applied in
  `b899a66c70` (`Ent.atPath_modAt`, `atPath_modAt_other`, `lookup_setKey`, `atPath_child_setKey`,
  `curEnts_put`, `curEnts_del`, `wf_setKey`, `wf_delKey`, `wf_modAt`, `bktPaths_mem`,
  `bktsUnder_mem`). The review of 2026-11-12 (finding 3): how `bktPaths` changes, so the backend's
  lock invariant can rebuild its token list (`Ent.bktPaths_create`, `bktPaths_dropBkt` up to
  `List.Perm`, `bktPaths_setVal`, `bktPaths_setSeq` equal), applied in `e6c84e32fd`.

## 2026-11-12: `DB.Path.spec` (and the close right) -- `Path` needs the exclusive close right, which non-blocking defrag does not hold

- **Spec.** `SpecPlan/Spec/go_etcd_io/bbolt/DB__Path.lean`, `SpecPlan/Spec/go_etcd_io/bbolt/Api.lean` (`boltOpened db γ`, exclusive), `DB.Sync.spec`,
  `DB.Close.spec`.
- **Defect.** Too strong a premise: etcd's defrag calls `b.db.Path()` without the backend's lock
  (`backend.go:515, 712`), so it cannot hold the exclusive right. A share is enough: `Path` reads
  `db.path`, which only `close()` writes (`db.go:832` at the pin, `db.path = ""`).
- **Evidence.** The 2026-11-12 completeness review (etcd's server).
- **Proposed change.** `boltOpened db γ q` fractional; `Path` (and `Sync`, if its Go body only
  races with `close()`) take a share and return it; `Close` takes the whole. Exclusivity at 1.
- **Decision.** Accepted (coordinator, 2026-11-12; weakens a premise, no new ghost state).
  Applied in `9fb353a5d1` (`boltOpened db γ q`, used at `1`) and `6eae035a46` (`Path` and `Sync`
  take a share: `Sync`'s body, `Logger`, `db.path` and `fdatasync`'s `db.file`, races only with
  `close()`, `db.go:829, 832` at the pin).

## 2026-11-12: `Open.spec` -- written against bbolt `743299d`, the pin is `ea4cab5`

- **Spec.** `SpecPlan/Spec/go_etcd_io/bbolt/Open.lean`; the API's header (`743299d`).
- **Defect.** Out of date: at the pin a writable `Open` with `NoSync` off (`!db.NoSync ||
  IgnoreNoSync`) `fdatasync`s the file before any commit and, on its error, closes under the locks
  and returns it (`db.go:320-334`; `issues/bbolt-open-unsynced-meta-kill-then-power-loss.md`,
  blocks-proof: yes). The spec has neither the sync's effect on the durable state nor the error path.
- **Evidence.** `diff` of the two module versions: the only non-test change (`db.go`).
- **Proposed change.** `Open.spec` at `ea4cab5`: with `NoSync` off, the state `Open` read is durable
  (the post's state records it, as a successful sync does), the sync's error is an `Open` error
  (`boltClosed` back); the API header names the pin.
- **Decision.** Accepted (coordinator, 2026-11-12; follows the pinned code). Applied in
  `ac1de7621a`: with `NoSync` off (`IgnoreNoSync` is false on Linux) `Open` takes a sync update
  (`σ.sync ok`, as `DB.Sync.spec`'s), the success post gives `Ss true`, an error `Ss` of the outcome
  or the update back. With `NoFreelistSync` off too, the freelist commit's updates are nested in
  the sync update's `COMM` (a holder of one `boltState` builds both; the review's finding 2):
  applied in `dc5d1f1826`.

## 2026-11-12: `Open.spec`, `DB.Close.spec` -- their errors cannot be excluded, and the server panics on both

- **Spec.** `SpecPlan/Spec/go_etcd_io/bbolt/Open.lean`, `SpecPlan/Spec/go_etcd_io/bbolt/DB__Close.lean`; the backend's `New`/`Close` specs.
- **Defect.** Too weak for the server: over OsFs every system call may fail; `newBackend` panics
  on an `Open` error (`backend.go:234-236`), `applySnapshot` on the old backend's `Close` error
  (`server.go:1149-1151`). The backend's opaque `dbOpenOk` is tied to nothing, so a proof closes
  only if it is `False`.
- **Evidence.** The 2026-11-12 completeness review; `req/go_etcd_io_bbolt.md` item 1.
- **Proposed change.** As the main tree (the user's decision for mvccrand, 2026-11-08): named
  environment premises `dbOpenOk`/`dbCloseOk`, with `Open`'s/`Close`'s error giving their negation
  (a trust-boundary layer over the proved specs); or an environment resource the call consumes.
- **Decision.** Pending: the user's (a trust-boundary statement).

## 2026-11-12: bbolt's file vocabulary -- no law for a file renamed over while open (snapshot install)

- **Spec.** `SpecPlan/Spec/go_etcd_io/bbolt/Api.lean` (`fileHolds`, `boltFile`, `boltRelease`, `boltCrash`).
- **Defect.** Incomplete: the snapshot install renames the new file onto the open database's path
  (`storage/backend.go:68`) and closes the old database later; bbolt names a file by its path, so
  its release and crash laws would hand out the path's resources, now the new file's.
- **Evidence.** The 2026-11-12 completeness review; recorded only as the generic missing OsFs
  `rename` (C42/C43).
- **Proposed change.** Name a database by its OsFs file, not its path, or a rename law moving the
  path's name to the new file while the old file's resources stay with `boltFile γ`. With OsFs's
  `rename`.
- **Decision.** Pending (needs OsFs's `rename`; the file extension's owner).

## 2026-11-12: `backend.Defrag.spec` -- no reader slot, yet defrag opens read transactions

- **Spec.** `SpecPlan/Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__Defrag.lean` (or its
  file).
- **Defect.** Unprovable: defrag's read transactions (`backend.go:597, 812, 883, 963`) each need a
  `threadTok` for `Begin(false)`; the spec takes none (`Hash` takes one).
- **Evidence.** The 2026-11-12 completeness review.
- **Proposed change.** `Defrag.spec` takes a `threadTok` and gives it back, as `Hash`.
- **Decision.** Pending (a new premise on a spec with clients: the user's).

## 2026-11-12: the backend's realization -- bbolt's state in `mu`, though commits and non-blocking defrag run without it

- **Spec.** `SpecPlan/Spec/go_etcd_io/etcd/server/v3/storage/backend/Api.lean:44` (realization
  note), `batchTx__commit.lean:4-5`, `Durable.lean:36-39`.
- **Defect.** The intended realization keeps `boltState` in the `mu` lock; batch commits and
  non-blocking defrag's `Begin` run without `mu`, and the crash law wants a share in a
  crash-surviving invariant, so the commit's update cannot be built as sketched.
- **Evidence.** The 2026-11-12 reviews (both).
- **Proposed change.** The realization keeps `boltState` in an invariant (the bank's pattern),
  the commit's update opening it.
- **Decision.** Pending (the backend's; no statement changes).

## 2026-11-13: `wal.WAL.ReadAll.spec` -- the success post `walReadCut … = some σ` is false of a Save-then-SaveSnapshot history

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__ReadAll.lean` (the W4a axiom; its proved
  replacement over `fsExt`, `notes/wal-fsext-plan.md`).
- **Defect.** Unprovable: Go's `ReadAll` folds from `Open`'s start snapshot `s` (the entries' base fixed
  at `s.Index`), while `walReadCut`'s fold moves its base only at snapshot records it has read.
- **Evidence.** `readAllFold_zero_dev` (branch `wal-fold`, `Proof/go_etcd_io/etcd/server/v3/storage/WalEncFold.lean`,
  proved): the history `Save({Term 1, Commit 5}, [entry 6 term 1])`, `SaveSnapshot({Index 5, Term 1})`;
  `Open` starts at `(5,1)`; Go's `ReadAll` succeeds with `[e6]`, `walRead I = none`. Raft does not
  produce this order (etcd saves the snapshot record before entries above it), but `Save`'s spec allows it.
- **Proposed change.** `ReadAll`'s success post states Go's fold, `walReadAt I k s` (the fold from the
  base `s`), and a lemma gives `walReadAt I k s = walReadCut I k` under a history condition the server's
  and the tester's histories meet (the condition to be found: e.g. every entry above a snapshot record's
  index is saved after it), so the clients keep `walReadCut`.
- **Decision.** Adopted (the coordinator, the user away; an intermediate spec, no client-visible ghost
  state added); the condition and the lemma on branch `wal-fold`.

## 2026-11-13: the WAL decoder's `isEofOk` -- `errors.Is` asked of `nil`, and `io.EOF` must be neither `io.ErrUnexpectedEOF` nor an `IoE` error

- **Spec.** `LinuxFs/Proof/go_etcd_io/etcd/server/v3/storage/wal/DecDefs.lean`, `isEofOk` (in `decEnv`, the
  precondition of `decoder.Decode`/`decodeRecord`; W3a of `notes/wal-fsext-plan.md`).
- **Defect.** Unprovable `decodeRecord`: (1) Go asks `errors.Is(err, io.EOF)` of `readInt64`'s error also
  when it is `nil` (decoder.go:95), which `isEofOk` did not cover; (2) with `io.EOF = io.ErrUnexpectedEOF`
  a short length word would drop the file; (3) with `IoE io.EOF` a reader may end a file early with
  `io.EOF` (`decRdErr`), and the decoder goes on in the next file, which `goDecode` does not say.
- **Evidence.** The proof of `decoder.decodeRecord` (branch `wal-dec2`): the three cases are where it stuck.
- **Proposed change.** `isEofOk` also covers `e = nil` and carries `⌜eof ≠ ueof ∧ ¬ IoE eof⌝`; all three are
  true of Go (`errors.Is(nil, t)` is `nil == t`; the two `errors.New` allocations differ; the client's `IoE`, the
  `os` file errors, are expected not to include `io.EOF`), a client obligation like the rest of `isEofOk`.
- **Decision.** Adopted (proof agent, minor: an intermediate client obligation, no ghost state).

## 2026-11-13: the WAL decoder's `proto.Unmarshal` -- a failure is not `recDecode bs = none`; the decoded record cannot be reset

- **Spec.** `LinuxFs/Spec/google_golang_org/protobuf/proto/UnmarshalWalRecord.lean` (a hypothesis of
  `decoder.decodeRecord`), `walpb.Record.Reset.spec`, `decoder.{decodeRecord,Decode}.spec` and `decPost`
  (`DecDefs.lean`), the registered `walpb.Record`'s `decC` (`PbRecord.lean`); W3a of `notes/wal-fsext-plan.md`.
- **Defect.** (1) `UnmarshalWalRecord.spec` said `Unmarshal` fails exactly when the canonical decoding
  `recDecode` does; `proto.UnmarshalPb.spec` (D1/D2) gives only "success is the canonical decoding" and
  "a valid encoding succeeds", so it was not derivable. (2) Its precondition `l ↦ zero_val` and `Reset`'s
  post, against the registration's `blank`. (3) The registered `decC` put the record's hidden fields in an
  invariant, so a decoded record could never be `Reset` (the decoder reuses `rec`) without duplicating them.
- **Evidence.** The derivation attempt (`wal-dec2`, notes W3a), and `UnmarshalPb`'s error post, which
  returns no record.
- **Proposed change.** The coordinator's decision (2026-11-13): the weaker model. `Unmarshal` may fail on
  bytes that are no record's encoding (`UFail`), a failure being a `badRec` stop of the Go decoder
  (`GoFail`, `decPost`'s third disjunct, the record not given back; `ReaderRun.fail`); success is
  `recDecode`. The spec stated over `walCodec` and `pbRecordC.data.blank`, derived from `UnmarshalPb`;
  `decodeRecord`/`Decode` take `C = walCodec`; `Reset` returns `blank`; `decEnv` gains `isPkgInit proto`;
  the registered `decC` owns the decoded record whole (trusted, pending the user's review with the
  registration).
- **Decision.** Adopted (the coordinator for the model; proof agent for the `decC` ownership, flagged for review).

## 2026-11-13: `wal.WAL.Sync.spec` -- the error arm keeps the handle, though a failed flush leaves a partial write

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__Sync.lean` (the W4a axiom; its proved replacement
  over `fsExt`, `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/`, branch `wal-save`).
- **Defect.** Unprovable: `sync` flushes the encoder's page writer first; a failed flush drops the pending
  buffer after part of it reached the file, so the handle's state no longer matches the file and no
  later operation on it can be proved.
- **Evidence.** The W6 proof attempt (`notes/wal-fsext-plan.md`, W6 log); `ioutil.PageWriter.Flush.spec`'s
  error post (proved, branch `wal-enc3`).
- **Proposed change.** On error, `Sync` consumes the handle (as `Save`'s and `SaveSnapshot`'s error arms
  do, plan §3); etcd's callers stop on that error (`Fatal`).
- **Decision.** Adopted (the coordinator, the user away; an intermediate spec, every client stops there).

## 2026-11-13: `wal.WAL.SaveSnapshot.spec` -- a snapshot's index must not be below an earlier snapshot record's

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__SaveSnapshot.lean` (the W4a axiom; its proved
  replacement over `fsExt`, `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/`).
- **Defect.** `SaveSnapshot` sets `w.snapi` to the saved snapshot's index (not the maximum), and `cut` names
  the next segment after `max(w.enti, w.snapi) + 1`, which must exceed every index in the history
  (`walLastIdx`) for the segment names to stay increasing; a snapshot saved below an earlier one breaks
  it (the W6/W2 proofs, `notes/wal-fsext-plan.md`).
- **Evidence.** The handle fact `walLastIdx H ≤ max(enti, snapi)` (W2, `wal-cut7`) cannot be kept by
  `SaveSnapshot` otherwise (W6, `wal-save8`'s log).
- **Proposed change.** `SaveSnapshot.spec` takes `∀ s ∈ snapshot records of H, s.Index ≤ m.Index`. etcd
  saves the snapshots raft hands it (received, above the committed index) and its own (at the applied
  index, at least every snapshot applied before): monotone, to be checked at C6.
- **Decision.** Adopted provisionally (the coordinator, the user away); **for the user's review**: a new
  client obligation on the server (C6).

## 2026-11-13: `wal.WAL.SaveSnapshot.spec` -- the index premise above is not needed (withdrawn); the handle's snapshot bound is

- **Spec.** The previous entry (`SaveSnapshot.spec`'s proposed `∀ s ∈ snapshot records of H, s.Index ≤ m.Index`);
  `walHandleIn` (`LinuxFs/Proof/.../wal/Handle.lean`).
- **Defect.** The previous entry's defect does not hold at the pin: the translated `SaveSnapshot` (fork
  `0b50f0426`, S/wal.go:1161-1167) raises `w.snapi` and `w.enti` to the snapshot's index only when it is
  larger, so `walLastIdx (H ++ [snap m]) ≤ max(enti', snapi')` follows from the old bound with no premise.
  The real gap is elsewhere: `Save` of entries below an earlier snapshot record (`saveEntry` *sets* `w.enti`,
  S/wal.go:1086) needs `walMaxSnapIdx H ≤ snapi`, which the handle did not carry (with `enti = 120`,
  `snapi = 50`, a snapshot record of 100 read back, a `Save` of entries 60-70 would leave `walLastIdx = 100 >
  max(70, 50)`).
- **Evidence.** The W6 proofs (`wal-save9`): `walLastIdx_snap`, the Go code above.
- **Proposed change.** No premise on `SaveSnapshot`. `walHandleIn`'s index facts become `(rest = 0 →
  walLastIdx H ≤ max(enti, snapi)) ∧ walMaxSnapIdx H ≤ snapi` (internal; `saveEntry`/`saveState` take the
  `rest = 1` case as a premise, which `Save` supplies). Obligation for `ReadAll` (W3/W5) and `Create` (W4) when
  they build the handle: `walMaxSnapIdx H ≤ snapi` (`ReadAll`: every snapshot record before its first segment
  is below that segment's name index, at most the target snapshot's, which it reads; `Create`: 0).
- **Decision.** Adopted (proof agent; withdraws a provisional client obligation, so nothing for the user to
  approve; flagged in the W6 log).

## 2026-11-14: `wal.WAL.Save.spec`, `wal.WAL.SaveSnapshot.spec` -- no bound on the records' size

- **Spec.** The WAL specs over `fsExt` (`LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__Save.lean`,
  `WAL__SaveSnapshot.lean`).
- **Defect.** The append's commit (`walTail_append`, before any record is written) must keep the
  invariant's static relation, whose `fit` says every record's encoding is below `2^56` bytes (the
  frame's 56-bit length field: `encodeFrameSize` puts the padding in the top byte, so a longer record
  corrupts its frame); the encoder's spec needs each record below `2^47` (`encode.specG`'s `recSize`,
  protobuf-go's `MarshalAppend`). Nothing bounds `Mr.encEntry e` or `Mr.encSnap md`: the part's `Save`
  dropped the main tree's `walSaveEnts sized` (whose `entSizeOk` bounded the entries), and `entIn` has no
  size.
- **Evidence.** `Append.lean`/`HandleAppend.lean` (`walHandleIn_append`'s `hfit`: `∀ c, RecsFit walCodec
  (chainRecs walCodec c (opDs Mr o.toM))`); `encoder__encodeG.lean`.
- **Proposed change.** A premise of `Save`: `∀ e ∈ es, (Mr.encEntry e).length < 2 ^ 40`, and of
  `SaveSnapshot`: `(Mr.encSnap md).length < 2 ^ 40` (the hard state's record: `walAreaOk`'s law). True of
  etcd: raft entries are bounded by the server's request size limit (`--max-request-bytes`, below
  `2^31`), snapshot metadata is a few varints and the conf state's member ids. A C6 obligation on the
  server.
- **Decision.** Adopted as a minor fix (`wal-save11`, for the coordinator's and the user's review): the two premises
  are in the part's specs.

## 2026-11-14: `wal.WAL.SaveSnapshot.spec` -- `walSnapAt` does not determine the bytes `SaveSnapshot` writes

- **Spec.** `walSnapAt sp md cs` (the WAL vocabulary, `Proof/go_etcd_io/etcd/server/v3/storage/WalDisk.lean`),
  taken by `SaveSnapshot.spec`; in the part over `fsExt`, `LinuxFs/Spec/.../wal/WAL__SaveSnapshot.lean`, whose
  history records `.snap md` written as `Mr.encSnap md` (`WalEncRecs.opDs`).
- **Defect.** `walSnapAt` fixed the index, the term and whether the conf state is nil, not the conf state's
  content nor either level's unknown fields, all of which `pbutil.MustMarshalMessage` writes; so the bytes
  of the snapshot record were not a function of `md`, and the law `MustMarshalMessage.specWalSnap` (bytes
  `Mr.encSnap md`) was false of the real marshaller. It also held the object as a whole frozen struct
  (`sp ↦□ s`), which protobuf-go's `Marshal` (it writes `sizeCache`) cannot read.
- **Evidence.** The W6 proof (`notes/wal-fsext-plan.md`, W6 log, fifth and ninth sessions);
  `MustMarshalMessageWalSnap.lean`'s former "Open" note.
- **Proposed change (made, in the part).** `walSnapAt Mr sp md cs` (`LinuxFs/Proof/.../wal/walpb/
  PbSnapshot.lean`): a frozen `walpb.Snapshot` at a wire content `c` (`snapRoC`, the registered
  `walpb.Snapshot`, hidden fields of both levels in invariants) with `c.model = md`, `Index`/`Term` set,
  `cs = c.confState.isSome`, and **`snapEnc c = Mr.encSnap md`**. `walSnapIdTerm` is over the same content
  (the getters' index and term). **New client obligation (C6):** the server's marshaller parameter `Mr`
  must give one wire form per snapshot metadata, the one of every `walpb.Snapshot` it passes. Plausible: the
  server builds each one the same way (`storage.go:62-66`, `Index`/`Term` copied from raft's metadata, the
  conf state raft's own object), so `Mr.encSnap md` is `snapEnc` of that shape provided raft's conf states
  carry no unknown fields (raft builds them; a decoded one from a peer could, which C6 must exclude or
  carry). The main tree's `walSnapAt` (the W4a axioms' vocabulary) is unchanged until the part's specs
  replace them.
- **Decision.** Adopted (the coordinator's decision, W6 ninth-session plan; the user away). **For the
  user's review** with the two trusted axioms `snapEncC_ok`, `pbSnapC_reg` (plan §10).

## 2026-11-14: the WAL's marshaller parameter `Mr` -- a bound on the hard state's encoding

- **Spec.** The WAL specs over `fsExt` (`LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/`), their parameter
  `Mr : WalMarshal` (the client's marshallers of entries, hard states, snapshots).
- **Defect.** `cut` writes the hard-state record into a new segment's headers and needs
  `h.md.length + (Mr.encState h.st).length < 2^42` (W2, `wal-cut9`); nothing bounds `Mr.encState`.
- **Proposed change.** A law of `Mr` (in `walAreaOk` or `WalMarshal.Ok`): `(Mr.encState hs).length < 2^32` for
  every hard state; `md` is bounded at `Create`. raft's `HardState` encodes as three varints (at most
  ~33 bytes): discharged at C6 from raftpb's encoder.
- **Decision.** Adopted (the coordinator, the user away): a client-visible law on a parameter, true of
  etcd's marshaller.
- **Made** (`wal-save11`): the law is the last conjunct of `walAreaOk` (`CreateDefs.lean`;
  `walAreaOk_encState`); the metadata's bound `h.md.length < 2^41` is a conjunct of the sealed client
  handle `walOpenWF` (`Handle.lean`), an obligation of its producers: `Create` (a premise
  `md.length < 2^41` when its spec returns `walOpenWF`) and `ReadAll` (the WAL's metadata is `Create`'s:
  needs the invariant to keep `d.metadata.length < 2^41`, established at `Create`'s commit). The cuts'
  increase (`cut.spec`'s `h.cuts.Pairwise`) is not carried by the handle: the append's commit returns it
  from the invariant's static relation (`walTail_append`).

## 2026-11-14: `wal.Create.spec` (the part's, over `fsExt`) -- its success post is the ghost-only handle

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/Create.lean` (`wal.Create.spec`), success arm:
  `walOpenW w dir` (the sealed ghost handle: mode and lock token) and `osCallPerm ½`.
- **Defect.** `Save`/`SaveSnapshot`/`Sync`/`Close` (W6/W10) take the client handle `walOpenWF P Mr w dir`
  (`Handle.lean`: `w`'s fields, encoder, tail, pipeline, directory share, `walOpenW` inside), as `ReadAll`
  returns it; a WAL made by `Create` could not be appended to. The commit's out-record, the tails' authority half,
  the named entry and the metadata belong in that handle, and were dropped.
- **Evidence.** W4 log, eleventh session ("For the coordinator"); the coordinator's decision of 2026-11-14
  (task 3 of `wal-create12`).
- **Change (made).** `wal.Create.spec (P : WalPbIn GF) (Mr : WalMarshal)` over `walAreaOk walCodec Mr` (the
  handle's codec, as `Save`'s), `HeapGS HasLC.hasLC` (the handle's receipts); success arm `Q ∗ walOpenWF P Mr w dir ∗
  walNamed dir ∗ walLenLb w dir 0 ∗ walSyncedLb dir 0 ∗ walPurgeW w dir`, the call permission's half now inside the
  handle (`walDirH`). An internal refinement: no new client-visible ghost state (`walOpenWF` is the existing
  handle; it implies `walOpenW`, `walOpenWF_iff`); no client of `Create`'s part spec exists yet.
- **Decision.** Adopted (coordinator's decision; proof agent, `wal-create12`).
- **Addendum (2026-11-14, `wal-save11`'s obligation).** `Create.spec` also takes `md.length < 2 ^ 41` (a
  premise: the handle `walOpenWF` now holds `h.md.length < 2^41`); minor, the metadata etcd writes is small.
  The invariant's `d.metadata.length < 2^41` (for `ReadAll`) is to be established at `Create`'s commit
  (`walCreate_osAUnc`), not yet done.

## 2026-11-14: `wal.Exist.spec` -- the lock token, and a `false` that `fsExt` cannot exclude

- **Spec.** `wal.Exist.spec` (the main tree's W4a axiom `Spec/go_etcd_io/etcd/server/v3/storage/wal/Exist.lean`),
  restated over `fsExt` in `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/Exist.lean` (W12 of
  `notes/wal-fsext-plan.md`).
- **Defects.** (1) *The token.* To read a present WAL's directory, `Exist` needs a fraction of its directory's
  claim, which `walParked` holds while no handle is open; taking it out needs the lock (`walParked_lock`,
  as `Open`'s pin). The old spec took no token. (2) *Q4 (b).* `Create`'s failure after its rename leaves a
  fresh, unnamed WAL whose directory `cleanupWAL` may have moved aside (plan §11): `false` must allow it.
  (3) *`false` on a present WAL.* `Exist` returns `false` when `ReadDir` fails with an error
  `errors.Is(_, os.ErrNotExist)` accepts. `fsExt` lets every failing system call return any errno, `ENOENT`
  included (`IsFsStep` "Open", "Readdir"), so the model has runs where `Exist` of a present, named WAL
  returns `false`: the old post (`false → o = none`) is false of the model, though true on configuration C
  (Linux's `open(2)` returns `ENOENT` only for a missing component; `getdents64` only on a removed
  directory, which a WAL directory under the area discipline is not).
- **Evidence.** `GooseLang/Ext/Fs/Impl.lean`, "Environmental failure is a nondeterministic errno"; the W12
  proof (the plan's W7-W12 log).
- **Proposed change.** (1) `Exist` takes `walUnlockedTok` (framed), as `Open` and `Create` do; its callers
  (the server's bootstrap, the tester's restart) call it with no handle open. (2) `false → o = none ∨ ∃ d,
  o = some d ∧ d.H = [] ∧ d.named = false`. (3) Kept the strong post, proved over the hypothesis
  `fileutil.ReadDir.specChildIs` (a present directory's read fails only with an error `errors.Is` does not
  take for `os.ErrNotExist`), unprovable against the current model; the model fix ("`ENOENT` only when the
  path does not resolve", for `open` and `getdents`) is the user's (trusted semantics) -- the alternative,
  a `false` that claims nothing, would leave `Create` (which needs `walAbsent`) unreachable from the
  server's bootstrap.
- **Decision.** (1), (2) adopted (minor; (2) is the coordinator's Q4 (b)). (3) **for the user**: the
  hypothesis stays until the model tightens `ENOENT` (`notes/wal-fsext-plan.md`, W7-W12 log).
## 2026-11-14: `wal.openAtIndex.spec`, `wal.Open.spec`, `wal.OpenForRead.spec` (the part's, over `fsExt`) -- the WAL directory's length and name

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/{openAtIndex,Open,OpenForRead}.lean`.
- **Defect.** `openWALFiles` (`filepath.Join(dir, name)`) and `newFilePipeline` take `dir.length < 2^61`; the
  specs bound neither `dir` nor the area `r` (the invariant records no length of a WAL's directory path).
  For an absent WAL, `selectWALFiles.specAbsent` (`os.Open` of a missing name) takes `NameOk nm`, which
  `walNameOk nm` does not give (it allows a NUL byte).
- **Evidence.** `openAtIndex`'s proof (W3/W5 log, twelfth session): the premises of `openWALFiles.spec` and
  `newFilePipeline.spec`.
- **Change (made).** The three take `dir.length < 2 ^ 59` and `NameOk nm`, as `wal.Create.spec` does (a path to
  a WAL directory is short in practice: Linux's `PATH_MAX` is 4096; etcd's name is `wal`).
- **Decision.** Adopted (minor, proof agent `wal-read12`; no client of the part's `Open` exists yet).

## 2026-11-14: `wal.Open.spec` (the part's, over `fsExt`) -- the call permission counted twice

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/Open.lean` (`wal.Open.spec`), success arm:
  `walOpeningF w dir s ∗ osCallPerm ½`.
- **Defect.** The client's `osCallPerm 1` is split by `openAtIndex` in write mode: half to the file pipeline
  (`walPipeH`), half returned. `Open` returned that half to the client, but the handle `ReadAll` makes from
  `walOpeningF` (`walOpenWF`, its `walDirH`) holds a half of its own (as `Create`'s does, ledger 2026-11-14):
  after `Open` and `ReadAll` the client would hold 3/2 of the permission, and `ReadAll` could not be proved
  (nothing in `walOpeningF` supplies the handle's half).
- **Evidence.** `openAtIndex`'s proof and `ReadAll`'s obligations (W3/W5 log, twelfth session, item (a)).
- **Change (made).** `Open`'s success arm is `walOpeningF w dir s` alone; the sealed `walOpeningF`
  (`ReadDefs.lean`) holds the half (`osCallPerm ½`), which `ReadAll` moves into `walDirH`. A resource
  placement, no new client-visible ghost state; `OpenForRead` (read mode: no pipeline, the whole permission
  returned to the client) and `openAtIndex` unchanged.
- **Decision.** Adopted (the coordinator's decision of 2026-11-14, task 1 of `wal-read13`; no client of the
  part's `Open` exists yet).

## 2026-11-14: `wal.decoder.Decode.spec` (the part's, over `fsExt`) -- the error's identity

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/decoder__Decode.lean` (`decPost`, `stopErr`,
  `isEofOk` in `DecDefs.lean`).
- **Defect.** A reader looping to the end (`ReadAll`, S/wal.go:523-611) tests `errors.Is(err, io.EOF)` on the
  error `Decode` returned. (1) `stopErr`'s catch-all (`e ≠ nil`, for a bad frame, a CRC mismatch, a frame too
  large) allows `io.EOF` itself: `ReadAll` would then take a stop in the middle of the WAL for its end and succeed
  with the records after it missing, so its success post cannot be proved. (2) `isEofOk` answers `errors.Is` only
  on `nil`, `io.EOF`, `io.ErrUnexpectedEOF` and the readers' `IoE` errors, not on the decoder's own errors
  (`fmt.Errorf`'s, `proto.Unmarshal`'s), so the call cannot be stepped on them at all.
- **Evidence.** `ReadAll`'s proof (W3/W5 log, fourteenth session): the loop's exit and the write-mode stop check.
- **Change (proposed, not made).** `Decode.spec` (and `decodeRecord.spec`) add to `decPost`: `err = io.EOF` only
  at `goDecode`'s `.eof` stop, and `errors.Is(err, io.EOF)`'s answer for a non-nil `err` (`isEofAns`). Stated as
  `decoder.Decode.specR` (`decoder__DecodeR.lean`), a hypothesis of `WAL.ReadAll.wp_proof` until then. The
  proof needs Perennial's `fmt.Errorf` model to give an error distinct from `io.EOF` with `errors.Is` answering
  false on it (its wrapping is not kept) and the same of `proto.Unmarshal`'s error.
- **Decision.** Adopted (the coordinator, 2026-11-14; made by `wal-readall15`). `decPost` (`DecDefs.lean`) is now
  `decPostB ∗ decAns eof err`: the old body, and `errors.Is(err, io.EOF)`'s answer on a non-nil error
  (`isEofAns`); `stopErr`'s catch-all is `e ≠ nil ∧ e ≠ eof`, so `io.EOF` comes only from the `.eof` stop
  (the `IoE` arm excludes it by `isEofOk`). `Decode.spec`'s and `decodeRecord.spec`'s statements read the same
  (over `decPost`); `decoder.Decode.specR` is gone. The proof's new inputs: `fmt.ErrorfErrsNot.spec` (`Errorf`'s
  result is not `t` and `errors.Is(_, t)` is false on it when it is so of every error argument, `t` a package
  variable's value; a hypothesis, `LinuxFs/Spec/fmt/ErrorfErrsNot.lean`), `proto.UnmarshalWalRecordE.spec`
  (`Unmarshal`'s error is not `io.EOF`, the same answer; a hypothesis), `walpb.Record.Validate.spec` with the
  same of its error (statement change: targets `X`/`t`, premise `errIsNot ErrCRCMismatch t`), and `decEnv`
  holding `errIsNot ErrCRCMismatch io.EOF` (a client obligation, as `isEofOk`). `notes/perennial-changes.md`,
  2026-11-14, "`errors.Is` on `fmt.Errorf`'s result".

## 2026-11-14: `wal.WAL.Save.spec` (the part's, over `fsExt`) -- the batch's size, not each entry's

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__Save.lean`, premise
  `∀ e ∈ es, (Mr.encEntry e).length < 2 ^ 40` (ledger 2026-11-14, "Records' size").
- **Defect.** Each entry bounded, the batch is not: the tail's stream grows by the whole batch before `Save`
  checks `SegmentSizeBytes`, and nothing then bounds the encoder's offset and pending bytes by ext4's maximum
  offset (`0xffffffff000`, `walHandleIn`'s `o0 + |out| + |pend|` bound, `Seek`'s and the writes' arithmetic):
  `saveEntry`/`saveState`/`encode.specTail` claimed it in their posts with no source (W6 log, twelfth
  session).
- **Evidence.** W6 log, thirteenth session (`wal-save13`): the bound is the stream before the call (a handle
  fact at quiescence, below) plus the batch's frames; a frame is at most its data plus 64 bytes
  (`frame_walRecEnc_tight`).
- **Change (made).** `Save` takes `walBatchBytes Mr es < 2 ^ 40` (each entry's encoding plus 64 bytes, summed;
  implies the per-entry bound). `SaveSnapshot`'s per-record premise is already its batch's. The handle fact
  (sealed `walOpenWF`, no client-visible change): the tail's stream end `o0 + |out| + |pend| < 2 ^ 43` at
  quiescence (`Save` cuts once the offset reaches `SegmentSizeBytes`, the pending bytes at most the page
  writer's buffer, 2^18; a cut's or `Create`'s headers at most the metadata, below 2^41, and the state).
  **C6 obligation**: raft bounds a `Ready`'s entries (`MaxSizePerMsg`, the uncommitted-size limit), so the
  server's batches are far below 2^40 bytes.
- **Decision.** Adopted (the coordinator's decision of 2026-11-14 for `wal-save13`, task 2), with two
  corrections to its wording found in the proof: the fact is on the stream's end, not the offset (a `Save` that
  syncs flushes its pending bytes after its `Seek`, so the next `Save` may start at `SegmentSizeBytes` plus the
  buffer), and its bound covers a cut's headers (the metadata may reach 2^41 bytes).
- **Withdrawn (2026-11-14, `wal-maxb14`).** The model now bounds every file at ext4's `s_maxbytes`
  (`fsExt`'s `maxBytes = 0xffffffff000`, a trusted semantics change pending the user's review:
  `examples/osfs/semantics/data_maxbytes.go`, measured on configuration C). A write never lands a byte at or
  past it, so the tail's written stream stays below it by the writes' success alone, and nothing needs a
  bound on the stream before the write: `Save` is back to the per-entry premise of "no bound on the records'
  size" (needed by the frame encoding, not by the offsets), the handle's stream-end fact
  (`o0 + |out| + |pend|`, in `walHandleIn` and the sealed `walOpenWF`) is gone, and so are
  `saveEntry`/`saveState`'s stream premise and `encode.specTail`'s (entry below).

## 2026-11-14: `wal.WAL.Save.spec` (the part's, over `fsExt`) -- the batch premise withdrawn: the model's file-size bound

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__Save.lean` (premise
  `walBatchBytes Mr es < 2 ^ 40`); the internal `WAL__saveEntry.lean`, `WAL__saveState.lean` (premise
  `(tailStream Mr h.H h.md h.cuts).length ≤ 0xffffffff000`), `encoder__encodeTail.lean` (premise
  `o0 + |out| + |pend| + |frame| ≤ 0xffffffff000`, and the same of the result in its post); the sealed handle
  (`walHandleIn`'s `o0 + |out| + |pend| ≤ 0xffffffff000`, `walOpenWF`'s `< 2 ^ 43`).
- **Defect.** `SaveSnapshot` never cuts (S/wal.go:1137-1162), so `n` calls in a row grow the tail by `n`
  records, and no constant bound on the stream holds across them (`SaveSnapshot.wp_proof`'s `sorry`, W6 log,
  thirteenth session); the batch premise only moved the problem.
- **Evidence.** W6 log, thirteenth and fourteenth sessions; ext4's `s_maxbytes` (`ext4_max_size`,
  `generic_write_check_limits`, `inode_newsize_ok`, `vfs_fallocate`), measured on C (`TestMaxBytes`).
- **Change (made).** The model: `PWriteFinish` lands nothing at or past `maxBytes`; `FtruncateFinish`,
  `FallocFinish` land no target past it; `CrashFile`, `FsInit` sizes at most it (`OsWf.sizes`). Clients get
  it through `PwCut` (a write's landed end) and `wp_osMeta_size` (any `OsMeta`'s size, before a step). The
  WAL: `Save`'s premise back to `∀ e ∈ es, (Mr.encEntry e).length < 2 ^ 40`; the stream premises and the
  handle's stream-end fact removed (the handle keeps `o0 + |out| ≤ sz ≤ 0xffffffff000`, which the writes'
  success now gives). A client-visible weakening of `Save`'s premise; no new ghost state.
- **Decision.** Adopted provisionally (the coordinator's decision of 2026-11-14 for `wal-maxb14`), pending
  the user's review of the trusted semantics change.

## 2026-11-14: `wal.WAL.Close.spec` (the part's, over `fsExt`) -- the directory's `Close` error after everything is closed

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__Close.lean` (`wal.WAL.Close.spec`, new: the
  main tree's axiom's first conjunct with plan §3's binders), post `(∃ d, Q d ∗ walSyncedLb dir |d.H| ∗
  walUnlockedTok ∗ osCallPerm 1) ∨ ⌜err ≠ nil⌝`.
- **Defect (of the main axiom).** Its success arm required `err = nil`, its error arm was `¬ walCloseOk`. The Go
  code (S/wal.go:1053-1077) returns `w.dirFile.Close()`'s error after the sync, every lock's close and the
  put-back: an error there leaves everything closed and released, so a spec giving only `err ≠ nil` would lose
  the lock token and the update's `Q` for no reason; and `¬ walCloseOk` cannot be proved from an errno (plan §6 Q6).
- **Evidence.** `WAL.Close.wp_proof` (`LinuxFs/Proof/.../wal/WAL__Close.lean`): the put-back (`WalCloseLaw`) runs
  before `dirFile.Close()`.
- **Change (made).** The success resources whatever `err` (the left disjunct does not constrain it); a failed
  sync (S/wal.go:1064-1066, returned before the locks) gives only `err ≠ nil` (the handle is lost, as `sync`'s
  error arm loses it). The main axiom's second conjunct (`Close` of an opening or failed handle) is not restated
  here: `Open`'s error arm takes `WAL.Close.specOpening` (a hypothesis), the failed handle (`walReadFailedF`) waits
  for `ReadAll`.
- **Decision.** Adopted (the W10 session, 2026-11-14; plan §6 Q6's honest error posts; no client of the part's
  `Close` yet).

## 2026-11-14: `wal.WAL.saveEntry.spec` (the part's, internal) -- no bound on the entry's encoding

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__saveEntry.lean`.
- **Defect.** `encoder.encode.specTail` (as every encode spec) needs the record's size below `2 ^ 47`
  (`recSize`, the frame's length word); `saveEntry.spec` gave no bound on `Mr.encEntry e` (the per-entry
  bound was withdrawn with the batch premise, 2026-11-14, and moved back to `Save`'s premise only).
- **Evidence.** `WAL.saveEntry.wp_proof` (W6, fifteenth session): the encode's premise.
- **Change (made).** `saveEntry.spec` takes `(Mr.encEntry e).length < 2 ^ 40` (`Save`'s premise for each of its
  entries, which `Save`'s proof passes); internal spec, no client-visible change.
- **Decision.** Adopted (minor, internal; W6 fifteenth session).
## 2026-11-14: `WalDecEnvSupply` and `decEnv`'s `isEofOk` (the part's WAL decoder, over `fsExt`) -- the readers' errors and `errors.Is`

- **Spec.** `WalDecEnvSupply` (`LinuxFs/Proof/.../wal/openAtIndex.lean`, a hypothesis of `openAtIndex.wp_proof`,
  hence of `Open`/`OpenForRead` through it) and the decoder's environment `decEnv`/`isEofOk` (`DecDefs.lean`).
- **Defect 1 (made, fixed).** The supply put every pointer error in the readers' errors `IoE`, while `isEofOk`
  needs `¬ IoE eof` and `io.EOF` is a pointer error (an `errors.New` `*errorString`, `io.eof_of_init`): the
  hypothesis proved `False` under `isPkgInit wal`, and `openAtIndex`/`Open`/`OpenForRead` were vacuous.
- **Change (made).** `IoE` holds of every `*PathError` (`∀ pe, IoE (mkOk *PathError #pe)`); `os.File.Stat.spec`'s
  error is the model's `*PathError` (was: some pointer error; its proof already knew it). Sanity check:
  `walDecEnv_eof_not` (`io`'s initialization: `io.EOF` is no `*PathError`), so the pure part `¬ IoE eof`,
  `∀ pe, IoE (PathError pe)` is met by `IoE` = the `*PathError`s.
- **Defect 2 (open, not mine to fix).** Even so the supply is not true of Go: `isEofOk` asks
  `errors.Is(e, io.EOF)` to answer `false` for every `IoE` error with no precondition, and `errors.Is` of a
  `*PathError` unwraps its `Err` field (heap), so it answers `true` for a `&PathError{Err: io.EOF}`. No pure `IoE`
  can hold of the `*PathError`s `os.File.Read`/`Stat` return (fresh allocations, `os.errnoPathErr`'s persistent
  fields) and of no other: the errors' evidence is a heap fact, and the decoder's readers pass errors through
  pure predicates only (`io.readerStream`'s `E`, `bufio.ownReader`, `decRdErr`, and the trust-boundary axiom
  `io.ReadFull.wp_proof`, `Spec/io/ReadFull.lean`).
- **Proposed change.** Carry the error's evidence with it: `io.readerStream ri S E` with `E` a persistent Iris
  predicate (`List w8 → GoInterface → IProp`), so `ReadFull`'s axiom, `bufio`, `readInt64` and the decoder pass
  it on; `decRdErr`'s I/O arm then `os.errnoPathErr e n` (`n ≠ 0`, which `Read.wp_eof`'s error arm gives with a
  small strengthening), and `isEofOk`'s I/O branch is provable from an `errors.Is` fact on `errnoPathErr`
  against an `*errorString` (as `errors.IsPathErrnoNotExist.spec`, `ExistCallees.lean`). Changing
  `io.ReadFull.wp_proof`'s statement is a trust-base change: **the user's decision**.
- **Decision.** Defect 1 fixed (2026-11-14, `wal-readall16`). Defect 2: **adopted provisionally** by the
  coordinator (2026-11-14, `wal-readall17`; a trust-boundary axiom's statement changed: **pending the
  user's review**, listed in `notes/wal-fsext-plan.md` §10; kept off `lean` until reviewed).
- **Change (made, `wal-readall17`).** `io.readerStream ri S E` takes `E : List w8 → GoInterface → IProp GF`
  and returns `nil` or an error with `□ E (r ++ ys) err` (`io.errAt`); `io.ReadFull.wp_proof`'s statement
  (`Spec/io/ReadFull.lean`) returns `io.readFullRes E eof ueof r0 ys m err`:
  `⌜ys.length = m ∧ err = nil⌝ ∨ ∃ e, ⌜ys.length < m ∧ e ≠ nil ∧ (e = eof ∧ ys ≠ [] → err = ueof) ∧
  (¬ (e = eof ∧ ys ≠ []) → err = e)⌝ ∗ □ E (r0 ++ ys) e` (the old pure `readFullOk` with the evidence
  made Iris; `io.readFullRes_pure` gives the old form back). `bufio.ownReader`/`Reader.Read`,
  `FileBufReader.Read`, `readInt64` pass it on. The decoder's readers return `decRdE bs eof IoE r e :=
  ⌜decRdErr bs eof IoE r e⌝ ∗ isEofAns e eof` (each error with `errors.Is(e, io.EOF)`'s answer), its
  `FileInfo` errors `decAns`; `isEofOk` asks the answer only on `nil`, `io.EOF`, `io.ErrUnexpectedEOF`.
  The `os.File` bridge proves the answer on the model's `*PathError`s (`os.File.Read.wp_eof`'s and
  `Stat.spec`'s errors now `os.errnoPathErr err e`, `e ≠ 0`) from the hypothesis
  `errors.IsPathErrnoEof.spec` (`LinuxFs/Spec/errors/IsPathErrnoEof.lean`; true of Go, as
  `IsPathErrnoNotExist.spec`: needs `(*PathError).Unwrap`, `Errno.Is` translated). `WalDecEnvSupply` is
  then true of Go but still a hypothesis: `errors.newVar` keeps no trace of the allocation, so `io.EOF`,
  `io.ErrUnexpectedEOF` and `walpb.ErrCRCMismatch` cannot be shown distinct from the packages' facts
  (`notes/perennial-changes.md`, 2026-11-14).
## 2026-11-14: `wal.WAL.renameWAL.spec` (internal, the part's) -- the spine law cannot open the invariant

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__renameWAL.lean`, `RenameWALOk`'s third
  conjunct: `∀ x, Sp -∗ renDirOut … (some x) ={⊤}=∗ osPathS R dir dq J ∗ osPathS R dir dq J ∗ SpR x`.
- **Defect.** The caller (`Create`) can discharge it only with the invariant's post-commit split
  (`walInv_splitNew`, `CreateSplit.lean`), which opens `walInv` (needs `notCrashed`) and takes the lock token
  `walLockedTok` that the committed update's result `U (some x)` (`walCreateQ`) holds; the conjunct gives
  neither.
- **Evidence.** The W1 log, fourteenth session, "Not done" (1); `walInv_splitNew`'s statement.
- **Change (made).** The conjunct is `∀ x, Sp -∗ notCrashed -∗ U (some x) -∗ renDirOut … (some x) ={⊤}=∗
  notCrashed ∗ U (some x) ∗ osPathS R dir dq J ∗ osPathS R dir dq J ∗ SpR x`; `renameWAL` applies it at a
  program step after the rename (`wp_notCrashed_acc`). `dq` is fixed by `Create`.
- **Decision.** Adopted (the coordinator's decision, 2026-11-14, `wal-path15` task 3; internal spec, no client).
## 2026-11-14: `wal.WAL.renameWAL.spec` (internal, the part's) -- no bound on the directory's length

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__renameWAL.lean`, `RenameWALOk`.
- **Defect.** `newFilePipeline.spec` needs `dir.length < 2 ^ 61` (its `Join`s of `dir` and `0.tmp`/`1.tmp`);
  nothing in `RenameWALOk` bounds `dir` (`osPathS` gives no length).
- **Evidence.** `renameWAL.wp_proof`'s `newFilePipeline` step (`wal-create14`).
- **Change (made).** `RenameWALOk`'s second conjunct `dir.length < 2 ^ 59` (`Create.spec`'s premise, which
  `Create` passes on).
- **Decision.** Adopted (minor, internal; `wal-create14`).
## 2026-11-14: `wal.WAL.renameWALUnlock.spec` (internal, the part's) -- unprovable as stated

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__renameWALUnlock.lean`.
- **Defects.** (1) Its `w.Close()` flushes the encoder, fdatasyncs the tail and closes the lock fds, but the pre
  (`walPreIn`) has neither `ownEncoder` nor the tail file's ownership (`os.ownFile`/`osFd`, its writer stream):
  `Create` gives the segment to the rename's update (`walCreateP`), so a generic `U` hides it. (2) Its `Open`/
  `ReadAll` need `walAreaRes jr`, `walUnlockedTok`, `osCallPerm 1` and an `AU` on `walDirIs dir`; after a
  committed rename the lock token is in `U (some x)` (`walCreateQ`) and the client's `walDiskAt` in its `Q`, so no
  generic law gives `Open`'s `AU`. (3) After a rename that committed with an error (`o = some x`), the second
  `os.Rename(nm.tmp, nm)` has an absent source: no `os.Rename` spec covers it (`wp_osRenameAbsentS` is internal
  to `Proof/os/Rename.lean`).
- **Evidence.** `renameWAL.wp_proof` (`wal-create14`) uses the spec as a hypothesis; `WAL.sync.specPreL`'s pre;
  `Open.spec`'s pre; `os.Rename.specDirSnc`'s premises.
- **Change.** Decided by the coordinator (2026-11-14) for (1): the pre carries what `Close` consumes (the
  encoder, the tail file, the lock fds) as `Create` holds them before the rename; the first `Close` proved inline
  over `os.File.Close`, `os.File.Close.specNil` and the encoder's flush spec, not through `WAL.Close.spec`.
  **Not yet made** (`wal-create14` stopped at its context budget; `Create`'s body has not reached the encoder, so
  the exact form is open). (2) and (3) need a design: proposed, a caller-supplied law (like `Sp`/`SpR`) from the
  committed result to `Open`'s pre, which `Create` discharges by releasing the fresh WAL's lock and merging the
  names back, or a `Create`-specific (non-generic) `renameWALUnlock` spec; and a public `os.Rename` spec for an
  absent source (`ENOENT`, no effect).
- **Decision.** (1) adopted (coordinator); (2), (3) pending the coordinator.

## 2026-11-14: `wal.Create.spec` (the part's, over `fsExt`) -- the initial snapshot record's bytes

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/Create.lean`.
- **Defect.** `Create` writes `&walpb.Snapshot{Index: new(0), Term: new(0)}` through `SaveSnapshot`
  (S/wal.go:181), whose bytes are protobuf-go's (`snapEnc snapC0`; `SaveSnapshot.specPre` writes
  `Mr.encSnap sm` of a `walSnapAt Mr sp sm cs`, which ties the object's encoding to `Mr.encSnap`). The
  committed state `walDurFresh md` has `Mr.snap0` there (`hdrDs`). Nothing relates `Mr.snap0`, `Mr.encSnap`
  and `snapEnc`: with an arbitrary marshaller the spec's commit is false.
- **Evidence.** `Create.wp_proof`'s `SaveSnapshot` step (`wal-create15`); `WalEncRecs.lean` (`hdrDs`).
- **Change (made).** Premise `WalMarshalCreateOk Mr` (`CreateSnap.lean`: `Mr.snap0 = snapEnc snapC0 ∧
  Mr.encSnap snapC0.model = Mr.snap0`), a pure fact of the client's marshaller parameter, which the
  server meets with the real one (as `walSnapAt`'s tie, ledger 2026-11-13).
- **Decision.** Adopted (minor: a pure premise on a parameter, no ghost state; `wal-create15`).

## 2026-11-14: `wal.WAL.renameWALUnlock.spec` (internal, the part's) -- (2) Create-specific: blocked on `Open`'s update

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__renameWALUnlock.lean`, defect (2) of the
  entry above, and the coordinator's decision (b) (make `renameWAL`/`renameWALUnlock` `Create`-specific, naming
  `walAreaRes`, `walUnlockedTok` and the client's update on `walDirIs dir`).
- **Finding (`wal-create15`).** `Create`-specific statements give `walAreaRes jr` (`Create` holds it through
  `walAreaRes_open`'s parts, merged back by `walInv_merge2` after the unminting or the commit) and
  `walUnlockedTok` (the commit's `walCreateQ` returns `walLockedTok`; `Close` of the pre-rename `w` does not
  give it back, so the retry must release it first: `walLockedTok_unlock` needs the handle's
  `walOutFrag`/`walTailsFrag`/`walNamesFrag none`, which `walCreateQ (some x)` holds). **But `Open`'s update
  cannot be built**: after the second rename commits, the client's update (`walAbsent dir` to `walDiskAt dir
  (walDurFresh md)`) has been spent (its `COMM Q` is in `walCreateQ (some x)`), and `Open.spec` asks for an
  atomic update on `∃∃ o, walDirIs dir o`, which only the client's resources open. `Create` owns no
  `walDirIs`/`walDiskAt` fragment after the commit (they are the client's, inside `Q`). So the retry's
  `Open`/`ReadAll` are provable only if `Create.spec` takes a **second client update** for the reopen
  (`AU <{ ∃∃ o, walDirIs dir o }> @ walAuMask, ∅ <{ walDirIs dir (o.map …), COMM Q' o }>`, used only on the
  retry path; on every other path returned or dropped), or if `Create`'s success arm on the retry path
  returns without the reopened handle (not what the code does).
- **Evidence.** `Open.spec`'s pre (`LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/Open.lean`); `walCreateQ`
  (`CreateAu.lean`); `Create.spec`'s pre.
- **Change.** None made: a second client update in `Create.spec` is a change to the client's contract (the
  coordinator's / the user's decision). (3) (the second rename's absent source) and (1) (the pre carries the
  encoder and the tail file) are independent of it.
- **Decision.** Pending the coordinator.

## 2026-11-14: `wal.Repair.spec` (the part's, over `fsExt`) -- the lock token taken (plan §6 Q7)

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/Repair.lean` (`wal.Repair.spec`, new): the main
  tree's axiom (`Spec/go_etcd_io/etcd/server/v3/storage/wal/Repair.lean`) with plan §3's binders (`walAreaOk`, the
  area's spine and `walAreaRes`, `osCallPerm 1`, the update at `walAuMask`; `Open`'s premises, as `Repair` reads
  the same directory), and `walUnlockedTok` framed.
- **Defect (of the main axiom).** It promised that `Repair` blocks on the tail's lock while a handle holds it,
  then acts as with no handle. Over `fsExt` the file locks are bookkeeping (plan §6 Q1: no lock state), so
  `LockFile` waits for nothing and a concurrent appender would race the truncation: the axiom's statement
  without the token is not provable (and with Q1's model, not true of the model).
- **Evidence.** Plan §3 ("`Repair` takes `walUnlockedTok`") and §5/§6 Q7; both callers comply: the WAL tester
  calls `Repair` after a successful `Close` (examples/etcd/wal/wal.go:192-198), `openWALFromSnapshot` before
  any `Open`.
- **Change (made).** The token in the pre and the post (framed); the "blocks until the handle's `Close`"
  scenario dropped until the lock model. Otherwise the main tree's: committed as accessed, the boolean unconstrained.
- **Decision.** Adopted (the coordinator, plan §6 Q7, 2026-11-13; stated in the W7-W12 log's fifth session).

## 2026-11-14: `wal.WAL.sync.specC` (internal, the part's) -- the post says the tail is durable

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__syncC.lean` (a hypothesis of
  `WAL.Close.wp_proof`, for the `sync` owner): its success post's handle `walHandleC … h'` (tail facts
  `TailMeta`: `lo = size = hi`).
- **Defect.** Too weak for `Close`'s unregistration: the invariant now requires an idle WAL's tail to be synced
  (`TailSynced`, `TailIdle`'s third part: every byte durable, zeros known only past the end; plan's W7-W12 log,
  sixth session), so that `Close` of an unread handle can fdatasync an unregistered tail without changing the
  invariant. `TailMeta` says nothing of the bytes.
- **Evidence.** `sync`'s last step is `fileutil.Fdatasync(w.tail().File)`, whose success post is the synced
  `OsMeta` and the bytes `bs.map durB` (`fileutil.Fdatasync.wp_tail`, `TailFdatasync.lean`).
- **Change (made).** The post's handle is `walHandleC … h' TailMetaS` (`TailMetaS m bs := TailMeta m bs ∧ ∀ y ∈ bs,
  y = durB y.1`, `CloseHandle.lean`; `TailMetaS.of_sync` from `TailMeta m bs` to the synced pair). `WalCloseLaw`
  takes `TailMetaS`; `WAL.Close.wp_proof` unchanged.
- **Decision.** Adopted (the coordinator's `TailSynced` decision, 2026-11-14).

## 2026-11-14: `wal.WAL.cut.spec` (internal, the part's) -- the history nonempty at a cut

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__cut.lean` (`WAL.cut.spec`, a hypothesis of
  `WAL.Save.wp_proof`, proved by `WAL.cut.wp_proof`).
- **Defect.** Too weak for `ReadAll`: its premise `walCutPos (h.H.map toM) |H|` allows `|H| = 0`, so a cut at
  position 0 could enter the invariant's layout; `ReadAll` from a cut file reads past a nonempty prefix
  (`readAll_ok_pure`'s `hk0`), and a cut at 0 would make that prefix empty (W3/W5 log, fourteenth to sixteenth
  sessions: the cuts' positivity).
- **Evidence.** `cut`'s only caller, `Save` (S/wal.go: `if curOff < SegmentSizeBytes { ... return nil }; return
  w.cut()`), cuts after appending a save record: its history is `H ++ [save]`, nonempty.
- **Change (made).** The premise `0 < h.H.length` after `walCutPos`; the invariant's `WalAbsD.cutPos` (every cut
  `> 0`, `CutLay` from the premise, the crash keeping the cuts). `WAL.Save.wp_proof` supplies it.
- **Decision.** Adopted (eighteenth W3/W5 session, minor: a premise its one caller meets; no client-visible
  change, `cut` is unexported).

## 2026-11-14: minibolt's `DB.init.spec`/`DB.init.specCrash` (the part's example) -- the post's `cz`; `os.File.WriteAt.specCrashS` -- the bytes written

- **Spec.** `LinuxFs/Spec/.../examples/osfs/bboltfs/DB__init.lean` (post: `({ m with size := max m.size 16384 }).synced`),
  `DB__initCrash.lean` (`initDoneMeta`, the same); `LinuxFs/Spec/os/CrashSt.lean`'s `os.File.WriteAt.specCrashS`
  (success post: the bytes written, the size, but not how far the loop got, `nn`).
- **Defect.** Since `wal-save16` (the extension's `pwCz`) a complete `pwrite` whose end reaches the zeros known
  raises `cz` to its end's page, so `init`'s first write (16384 bytes at 0) leaves `cz = pwCz m 0 16384 16384`,
  not `m.cz`; the later metas' writes (inside the first four pages, below the zeros a sync made known from the
  size on) leave it. The posts stated the old `cz`: false. `specCrash`'s proof also needs the loop's end state to
  be a completed `WReach` (`nn = |data|`), which `specCrashS`'s success post did not say (its proof had it, `hfk`).
- **Change (made).** Both posts' `OsMeta` is `({ m with size := max m.size 16384, cz := pwCz m 0 16384 16384 }).synced`;
  `specCrashS`'s success post gains `nn = data.length` (proved; `WReach.czInv`/`WReach.cz_done`: a completed
  `WriteAt`'s `cz` is one complete write's, `pwCz m off |data| |data|`; `pwCz_eq_of_lt`, `synced_zf_ge`, all in
  `CrashSt.lean`). Clients (`Open`, `OpenCrash`, `DB.commit.wp_proof_crash`) repaired; no other user.
- **Decision.** Made (`wal-save17`, the coordinator's task 1: the posts' `cz` as `pwCz m 0 16384 16384`).

## 2026-11-14: `WalDecEnvSupply` and `walReadH` -- no I/O error is `nil`

- **Spec.** `openAtIndex.lean`'s hypothesis `WalDecEnvSupply` (the decoder's environment: `∃ IoE eof ueof,
  decEnv IoE eof ueof ∗ ⌜∀ pe, IoE (*PathError pe)⌝`) and the sealed `walReadH` (`ReadDefs.lean`), which keeps
  the decoder's `IoE` existential.
- **Defect.** Too weak for `ReadAll`: `decoder.Decode`'s post (`decPostB`) has an I/O-error arm `⌜IoE err⌝` with
  the decoder no longer live; nothing excluded `IoE nil`, so at `err == nil` the loop (S/wal.go:523) would go on
  into its body with a dead decoder and an unknown record (the next `Decode` needs a live one): the loop's
  invariant is not provable.
- **Evidence.** The readers' errors are `*PathError`s (`os.File.Read`, `Stat`): `nil` is none of them. The
  decoder's own code returns a reader's error only under `err != nil`.
- **Change (made).** `WalDecEnvSupply`'s pure part `(∀ pe, IoE (*PathError pe)) ∧ ¬ IoE nil`; `walReadH`'s
  `decEnv IoE eof ueof` is `(decEnv IoE eof ueof ∗ ⌜¬ IoE nil⌝)`; `openAtIndex` passes it through. (The
  alternative, `err ≠ nil` in `decPostB`'s I/O arm, would reprove the decoder's specs.)
- **Decision.** Adopted (`wal-readall20`, minor: a hypothesis true of Go, and a sealed body; no client-visible change).

## 2026-11-14: `fileutil.CreateDirAll.specTmp` (internal, the part's; a hypothesis of `wal.Create.wp_proof`) -- nothing about the new directory's history

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/CreateCallees.lean`, `fileutil.CreateDirAll.specTmp`
  (not proved; `CreateDirAll.spec`, proved, is its `name`-absent case).
- **Defect.** Too weak for `Create`'s commit: `walCreate_osAUnc`'s `hJC` asks that after **any** crash of `J`'s
  claim (`hJ.valAfter J K`, every `K`) the only `.wal` file is the new segment's. The success post says only
  `hJ.cur = ∅`; a history with older `.wal` values of `J`'s names (an inode reused, or an existing `nm.tmp`
  emptied earlier in the generation) would make `hJC` false.
- **Evidence.** `Create.wp_proof`'s commit (`wal-create16`): `createJ_*` (`CreateJ.lean`) derive `hJC`, `hsn` and
  the layout's `walInos` from the merged claim of `J`, given that `J`'s claim, as `CreateDirAll` returns it, has
  no name at any crash (`valAfter … = none`).
- **Change (made).** The success post gains `∀ K b, hJ.valAfter J K b = none`. True of the directory `CreateDirAll`
  creates (its `mkdir`'s claim, `TreeShared`'s `hJ.cur = ∅ ∧ hJ.next = x + 1`: a fresh inode, nothing logged on
  it before the `mkdir`, which writes it empty), which the extension's `mkdir` law does not yet say (an allocator
  fact: `st.fs.nextIno` above every inode the log writes): **obligation for the extension's owner** (the `mkdir`
  law's post, then `CreateDirAll.spec`'s and `specTmp`'s). The existing-directory case of `specTmp` (an empty
  leftover `nm.tmp` that `Exist` missed) needs an argument too: the leftover's history in the generation must not
  hold a `.wal` value, or `walCreate_osAUnc`'s `hJC` be weakened to the crashes that keep `J`'s entries committed
  before the rename (`syncDir(nm.tmp)`'s `osCommitLb`, `Create`'s `Hcm1`, unused so far), which needs the
  invariant's commit bound compared with the program's. Open.
- **Decision.** Made, minor and internal (`wal-create16`): a hypothesis's post strengthened; its truth is an
  obligation recorded here and in the W4 log's eighteenth session.
  **Superseding direction (the coordinator, decided; `wal-create17`, not yet made)**: limit `hJC` to the
  crashes that keep `J`'s entries (`∀ y e E, (y, e, E) ∈ hJ.ents → K y`), under which `hJ.valAfter J K b =
  hJ.cur !! b`; `walCreate_osAUnc` then takes `osCommitLb m` with `J`'s entries below `m` (`syncDir(nm.tmp)`
  gives `osCommitLb n` for any `osLogLb n`: pass `J`'s claim's `next`) and raises the invariant's commit
  bound to `max n m` at the commit (`walsOk_mono`, `walsNamed_mono`, `absentNone_mono`, as `walInvBody_named`
  does), so every `RegionCrashedK` it quantifies over keeps them; then the post's `valAfter … = none` is
  dropped from `specTmp` (no allocator fact). Note also that `Create` removes an existing `nm.tmp` before
  `CreateDirAll`, so only `specTmp`'s `mkdir` case is reached.

## 2026-11-14: `wal.WAL.renameWAL.spec` / `renameWALUnlock.spec` (internal, the part's) -- the error arms lose the lock file and the spines

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__renameWAL.lean` (`renameWALPost`, arms 3 and 4),
  `WAL__renameWALUnlock.lean`; decisions (1) and 2b of the entries above.
- **Defect.** Too weak for `Create`'s exits after the call (`wal-create16`, which reaches them: `Create` now calls
  `renameWAL` with every `RenameWALOk` law discharged). On `renameWAL`'s error `Create` returns at once, and its
  deferred `f.Close()` (`retErr ≠ nil`) runs on the lock file: arm 3 (`walPreIn … ∨ emp`) and arm 4 (nothing)
  do not say whether `f` is still open (`os.ownFile`/`osFd`, as `Create` framed them around the call) or was
  closed by `renameWALUnlock`'s `w.Close()` (then the deferred close is a second close of a closed `*os.File`,
  which needs its own `os.File.Close` spec: `ErrClosed`, no effect; none exists). Arm 4 also drops the two spines
  to `dir` that the spine law made (`osPathS R dir dq J`, fractions of the area's spine and of `nm`'s claim), so
  `Create` cannot give back the area's spine fraction it lent (`osPathS R r (own qp) jr` in `Create.spec`'s post).
- **Evidence.** `Create.wp_proof`'s frontier `sorry` after `renameWAL` (`Create.lean`); `renameWALPost`.
- **Proposed change** (with (1), the pre carrying what `Close` consumes): the pre takes the encoder, the tail file
  (`os.ownFile f fd …`, `osFd`, `os.ownOff`) and the tail's lock (`fileutil.lockedFile lt f` is in `walPreIn`);
  arm 1 returns them; arms 3 and 4 return them open (the rename failed before `renameWALUnlock`'s `Close`, or
  `OpenDir` failed after a committed rename) or a closed-file token for the deferred `f.Close()` (a spec
  `os.File.Close.specClosed` to add: a closed `*os.File` returns an error and changes nothing); arm 4 returns the
  two spines (`osPathS R dir dq J ∗ osPathS R dir dq J`, for `osPathS_unchild`). Arm 2 (the retry's reopen) as
  decided in 2b: proved over `Create`'s held resources (`createU (some x)`: `walLockedTok`, `walOutFrag`,
  `walNamesFrag (some dir)`, the segment's halves), its `Open`/`ReadAll` through variants of `walInv_openAt`
  without the client's update (the open position of index 0 leaves `unl`, so no commit is needed; the
  state from `walCreateQ`'s `walPast`), and its success arm adding `walLenLb w' dir 0 ∗ walSyncedLb dir 0`
  (`Create.spec`'s success post). Not yet made.
- **Decision.** Adopted in part (`wal-create17`, the coordinator's task 1, decided). **Made**: the pre takes
  `walLockIn e f fd fname d c off` (the empty encoder, the segment's `*os.File`, its fd and descriptor, its
  offset); arm 1 returns it; arms 3 and 4 return `walLockLeft f fd fname d` (open: `os.ownFile f fd`,
  `osFd`; or closed by `renameWALUnlock`'s `Close`: `os.ownFile f (-1)`), and arm 4's case list names the
  retry's failed `Open`/`ReadAll`; `renameWALUnlock.spec`'s pre the same; `renameWAL` re-proved. The second
  close is `os.File.Close.specClosed` (`LinuxFs/Spec/os/File__CloseClosed.lean`): **not provable from the
  model** (`File.Close.impl` asks `FdKind(-1)`, stuck on a closed fd), a hypothesis of `Create.wp_proof`;
  proposed trusted change (pending the user): the model returns Go's `&PathError{"close", name,
  ErrClosed}` on fd -1. **Changed from the proposal**: arm 4 does not return the two spines (one stays
  with the pipeline `renameWAL` started, which an error leaves running, so `Create` could never give the
  caller's area spine back); instead their area part is the invariant's lend (`walInv_areaPath`,
  `AreaPath.lean`), and `Create`'s caller's spine is never lent. **Not made** (arm 2): as stated it is
  unprovable (`walOpenWF` holds `walNamed dir` and `walNamesFrag none`, which only `Create`'s parent fsync
  and registration give, after `renameWAL` returns; and `U (some x)` holds the lock token the handle holds
  too, so the arm is contradictory for `Create`, which does not use that). It needs a handle before
  naming (`walDirH` without `walNamed`, with `walNamesFrag (some dir)`), which `Create`'s arm 1 would build
  too, both then going through the parent fsync and the registration: not designed. `Create` leaves arm 2
  a `sorry`.

## 2026-11-14: `os.File.Truncate.specAu` (the part's, `LinuxFs/Spec/os/File__TruncateAu.lean`) -- the outcome's `tc` domain

- **Spec.** `os.ftDoneH`/`os.ftUndoneH`, the caller's halves of a truncate's outcome in `os.File.Truncate.specAu`'s
  post (and so in the fileutil `Au` specs over it: `preallocExtendTrunc.specAu`, `ZeroToEnd.specAu`): `∃ tc rz,
  osMeta ½ (… .withTc tc rz)`, the candidates known past the size existential.
- **Defect.** Too weak for the WAL's `os.File.Truncate.specWalTail`: its post's `TailMetaW` includes `TailZ` (the
  candidates of every byte between the size and the known zeros known, `wal-save16`), which the caller cannot
  derive from an unknown `tc`; the supply (`walInv`) knows it is `rsTail`, but nothing carries the fact out (an
  invariant opening outside an atomic step has no `notCrashed`). W1 log, nineteenth session, last item.
- **Evidence.** Every outcome the extension leaves for a file with no sync cut (the WAL's segments: `WalsOk`'s
  `cut = none`) has `tc = rsTail …` (`rsPostK true`, `rsUnMeta true`); `TcKnows.rsTail`.
- **Change (made, `wal-tc10`).** `os.ftDoneH p m tg zs` carries `⌜TcKnows m tg tg tc⌝`, `os.ftUndoneH p m tg xs'`
  `⌜TcKnows m tg m.size tc⌝` (`TcKnows m tg sz' tc := ∀ b, (rsTail true m tg sz' 0 [] !! b).isSome → (tc !!
  b).isSome`, `LinuxFs/Proof/os/TcKnows.lean`: the domain of the outcome's `rsTail`, landed at `tg` or not at the
  old size). A strengthening of the post; a supply (only the WAL's, not yet written) must prove it, which a supply
  for a file with a sync cut could not (its outcome keeps the announcement's `tc`): none exists. The retry loop
  carries it (`TcKnows.of_announce`, `TcKnows.of_rsPost`). The proposal had one `TcKnows m tg tc`; the not-landed
  outcome keeps no candidates of the bytes in `[tg, size)` (below its size), hence the size argument.
- **Decision.** Adopted (the coordinator's task list for `wal-tc10`, "decided").

## 2026-11-14: `fallocDoneH` (the part's `syscall.Fallocate` updates, `LinuxFs/Proof/syscall/FallocateAu.lean`) -- the growth's `tc` domain; `ZeroToEnd.specAu`'s post

- **Spec.** `fallocDoneH i m tg w` (the caller's halves of a growth landed with the size `w`, in `fallocOutH`, the
  share `fallocSup` hands back, and so in `preallocExtend.specAu`/`Preallocate.specAu`/`ZeroToEnd.specAu` through
  `preGrownH`): `∃ tc rz, osMeta ½ ((rsPost false m tg w).withTc tc rz) ∗ …`, `tc` existential, as `os.ftDoneH` was
  before `wal-tc10`.
- **Defect.** Too weak for `ReadAll`'s `ZeroToEnd` instance, whose post must give the tail's `TailZ` (the candidates of
  every byte between the size and the known zeros known): after the growth back to the size the caller cannot tell
  which bytes past it have known candidates (I3b, `wal-tc10` entry, last item).
- **Evidence.** The outcome the extension leaves for a file with no sync cut has `tc = rsTail false m tg w n []`
  (`rsDoneK true false`, `wp_osFallocFinishK`); `TcKnowsF.rsTail`.
- **Change (made, `wal-tc11`).** `fallocDoneH` carries `⌜TcKnowsF m tg w tc⌝` (`TcKnowsF m tg sz' tc := ∀ b,
  (rsTail false m tg sz' 0 [] !! b).isSome → (tc !! b).isSome`, `TcKnows`' growth form, in `FallocateAu.lean`). No
  supply exists yet (the WAL's, `fallocSup` at the tail, is the first); `fallocDoneH_preGrownH` drops it. The undone
  arm of `fallocOutH` is the exact announcement (`rsUndone false`), unchanged: see the obligation below.
- **Proposed, not made (needs `preGrownH`'s fact first): `ZeroToEnd.specAu`'s success post** gains
  `⌜ZteMeta m m'⌝`, `ZteMeta m m' := (∀ b, m.size ≤ b → (m.pc b).isSome → (m'.pc b).isSome) ∧ m.cz ≤ m'.cz ∧ ∀ z0,
  m.zf = some z0 → ∃ z', m'.zf = some z' ∧ z0 ≤ z' ∧ z' ≤ max z0 (pageEnd m.size)` (with `TailZ m` it gives `TailZ m'`,
  the size and `pageEnd m.size ≤ m'.cz` given). Its proof chains `TcKnows` (the truncate to `o`, landed), `TcKnowsF`
  (a partial or full `fallocate`) and `TcKnows` (the fallback's truncate): `preGrownH` (`DefsAu.lean`) must carry
  the pc-domain and `zf` facts through `preGrownH_trans` (`Preallocate.specAu`'s post), a change to
  `preallocExtend.specAu`/`Preallocate.specAu` and `filePipeline.alloc`'s use of `preGrownH`.
- **Decision.** `fallocDoneH`'s fact adopted (the coordinator's task list for `wal-tc11`, "decided"). `ZteMeta`
  adopted (the coordinator's task list for `wal-tc12`, "decided") and **made, simplified** (`wal-tc12`): `ZteMeta m m'
  := PcKeep m m' ∧ (m.ZfGe → m'.ZeroPg)` (`DefsAu.lean`; `PcKeep m m' := ∀ b, m.size ≤ b → m'.size ≤ b → (m.pc
  b).isSome → (m'.pc b).isSome`, `LinuxFs/Proof/os/PcKeep.lean`). `wal-save18`'s `ZeroPg` (zeros known from `z ≥ size`
  with `pageEnd z ≤ max size cz`) replaces the proposal's `zf` bound and `cz` clause: with `TailZ m` (which gives
  `ZfGe m`, and `m.pc` known at every byte past the size) and `m'.size = m.size`, `ZeroPg m'` and `PcKeep` give `TailZ
  m'`. Carried by **`preGrownH i m w Z`** (as `wal-save18`'s `preGrown`: `PcKeep m m'` always, `Z → m'.ZeroPg`),
  so `preallocExtend.specAu`'s post is `preGrownH … (err = nil ∧ m.ZeroPg)`, `preallocExtendTrunc.specAu`'s `(err = nil
  ∧ m.ZfGe)`, `Preallocate.specAu`'s (`preallocPostH`) `(err = nil ∧ m.ZeroPg)`, as the whole specs'. `PcKeep` from each
  outcome's `TcKnows`/`TcKnowsF` (`PcKeep.of_tc`); the undone `fallocate` arm of `fallocOutH` became `∃ tc rz,
  ⌜TcKnowsF m tg m.size tc⌝ ∗ osMeta ½ ((m.announce …).withTc tc rz)` (the extension's `rsOutF` undone arm
  `rsUndoneK m.cut.isNone false`, `wal-tc12`), which the obligation above asked for.

## 2026-11-14: `fileutil.Preallocate`/`preallocExtend`/`preallocExtendTrunc` (the part's) and `os.OpenFile.specCreateTruncS`'s `trFile` -- the zeros known on success

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/client/pkg/v3/fileutil/{Preallocate,preallocExtend,preallocExtendTrunc}.lean`
  (posts: `preGrown i m w`); `LinuxFs/Spec/os/OpenFileTruncS.lean`'s `trFile i P` (the new or `O_TRUNC`-truncated file).
- **Defect.** Too weak for `filePipeline.alloc` (`pipeFile`'s `ZeroPg`, W6 log, sixteenth session): neither post said
  anything of the zeros known (`zf`) or the page cache known zero (`cz`), so `alloc`'s `ZeroPg` was a `sorry`. It was not
  provable from stronger posts alone either (seventeenth session): a `fallocate` landing left `cz` behind the zeros
  it announced, and an `O_TRUNC` of an arbitrary leftover gave no zeros fact.
- **Evidence.** Linux keeps no page past the size's last page (the page cache reads zeros there); the extension now
  says so (`MetaOk.ce`, untrusted ghost), and a landed resize raises `cz` (`rsCz`: an `ftruncate` to past the zeros
  known and its announcement's end; `fallocate`'s growth when the old size's page was known zero). Then an
  `ftruncate` landed makes `ZeroPg` (from `ZfGe`), `fallocate`'s growth landed keeps it; a resize that did not land
  keeps neither (its `OsMeta` is the announcement's, unchanged, so that the WAL's layouts stay `rsUnMeta`).
- **Change (made).** `preGrown i m w Z` (a condition `Z`: the grown `OsMeta` has `ZeroPg` if `Z`; `GrowMeta` keeps
  `ZfGe`): `Preallocate`/`preallocExtend` post `Z := err = nil ∧ m.ZeroPg`, `preallocExtendTrunc` `Z := err = nil ∧
  m.ZfGe`. `trFile i P` gains `m.ZfGe ∧ (P → m.ZeroPg)` (not unconditional `ZeroPg`, as proposed: a leftover from
  `alloc`'s error path after a `fallocate` that did not land has none). `alloc`'s `ZeroPg` proved; `zerosA_trFile`
  takes `ZfGe` (`filePipeline.run`, from `pipeFile`'s `ZeroPg`).
- **Decision.** Made (`wal-save18`, the coordinator's task 1, `rsCz`; the shape adjusted as above and logged).

## 2026-11-14: `fileutil.CreateDirAll.specTmp` (internal, the part's) -- the `valAfter` clause and `.touch`

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/CreateCallees.lean`, `fileutil.CreateDirAll.specTmp`
  (the success post's `∀ (K : Nat → Prop) (b : GoString), hJ.valAfter J K b = none`, added by the 2026-11-14 entry
  above).
- **Defect.** False, also in the case the entry above took for true (`CreateDirAll` makes the directory):
  `CreateDirAll` runs `TouchDirAll`, whose `IsDirWriteable(J)` writes `J/.touch` and removes it
  (`fileutil.go`), through `J`'s claim (`IsDirWriteable.spec` takes `osNames J (.only [.touch]) 1`), so the returned
  `hJ.ents` hold the create and the remove of `.touch`; with `K` keeping the create's index and not the remove's,
  `hJ.valAfter J K .touch` is the file, not `none`. The clause quantifies over every `K`, and the claim's history
  cannot be dropped, so no proof exists.
- **Evidence.** `NamesH.valAfter` (`GooseLang/Ext/Fs/NamesGhost.lean`: the last kept entry writing `b`);
  `IsDirWriteable.spec`'s post (`LinuxFs/Spec/.../fileutil/IsDirWriteable.lean`). Found proving the inventory's leaf
  specs (`wal-leaf1`, plan §8 "Leaf specs log").
- **Proposed change.** None new: the coordinator's superseding direction in the entry above (limit `hJC` to the
  crashes keeping `J`'s entries, drop the clause from `specTmp`) removes the false clause; this entry is one more
  reason for it (a clause restricted to `b ≠ .touch` would instead need the extension's allocator fact).
- **Decision.** Recorded only (`wal-leaf1`); the restatement is `wal-create17`'s.

## 2026-11-14: `decoder.Decode.spec`/`decodeRecord.spec` (internal, the part's) -- the files left behind are lost

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/decoder__Decode.lean`, `decoder__decodeRecord.lean`,
  through `decPostB` (`LinuxFs/Proof/.../wal/DecDefs.lean`): the record and stop arms give the decoder live over
  `fs.drop k`, the files it has not left.
- **Defect.** Too weak: the `k` files the decoder leaves (`d.brs = d.brs[1:]`, decoder.go's `decodeRecord` at a
  file's end) are dropped from the post with their readers' stream states (`F.S`, for the WAL's segments
  `walFileS`: the open file, its offset and the program's halves of the segment). At `io.EOF` the decoder has left
  every file (`goDecode`'s last-file `.eof` stop returns `[]`), so `ReadAll` (S/wal.go:622-670) cannot `Seek` its
  tail, `ZeroToEnd` it or build the encoder on it, and cannot give the other segments' halves back to the invariant.
- **Evidence.** `decPostB`'s `∃ k, … ownDecoder d IoE eof (fs.drop k) …`; `goDecode_eof_last`; found at `ReadAll`'s
  phase 3 (`wal-readall22`, W3/W5 log, twenty-second session).
- **Proposed change.** `decPostB`'s first arm `∃ k, ([∗list] F ∈ fs.take k, ∃ q, F.S q) ∗ match …`: the left files'
  streams given back (no change to the I/O and `GoFail` arms, whose decoder is dead). Callers: `ReadAll`'s loop keeps
  them (`fs.take kD`).
- **Decision.** Made (`wal-readall22`): no client-visible ghost state (the streams are the caller's own resources,
  lent to the decoder by `NewDecoder`'s spec).

## 2026-11-14: `fileutil.CreateDirAll.specTmp` / `walCreate_osAUnc` (internal, the part's) -- the clause dropped, the commit bound raised

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/CreateCallees.lean` (`specTmp`'s success post);
  `walCreate_osAUnc` (`CreateAu.lean`), `walsNamed_create` (`CreateKeys.lean`), `createFresh_osAUnc`, `createU_none`,
  `createJ_claims` (internal lemmas).
- **Defect.** The two entries above: `specTmp`'s `∀ K b, hJ.valAfter J K b = none` is false (`.touch`), and was there
  only for `walCreate_osAUnc`'s `hJC` over every crash of `J`'s claim.
- **Evidence.** The entries above; `ClaimCoh` (`Cut.lean`: with every entry kept, `valAfter = cur`).
- **Change (made, `wal-create18`, the coordinator's direction).** The clause is dropped from `specTmp` (nothing
  relies on it). `walCreate_osAUnc` takes `osCommitLb m` (a wand argument) with `J`'s entries below `m` (`hJm : ∀ xe
  ∈ hJ.ents, xe.1 < m`) and raises the invariant's commit bound to `max n m` at the commit (`walsOk_mono`,
  `absentNone_mono`, `walsNamed_mono`, the new `dirKeysOk_mono`); `hJC` is now `SegsNamedC lay.segs hJ.cur` (the
  claim's names now), and `walsNamed_create` gets every crash's `J`-names from `ClaimCoh` (each crash the claims
  allow at the raised bound keeps `J`'s entries). `Create` passes `syncDir(nm.tmp)`'s `osCommitLb` at `max
  (J's claim off the segment's name).next (x0 + 1)` (`osNames_next`, `crOut_logLb`), and `createJ_claims` returns
  the entries bound of the claim off the pipeline's names (`ClaimCoh` of the merged claim, `osNames_merge`'s
  `next`) instead of `createJ_val` (deleted).
- **Still open for `specTmp`'s proof** (the `wal-leaf1` finding): a narrower error post, and the existing-directory
  case: it stays, since `Create`'s `RemoveAll(nm.tmp)` returning `nil` gives only `tmpDirH` (`wp_removeAllTmp`,
  `os.RemoveAll.specDirS`), not the name's absence; restricting `specTmp`'s pre to an absent name would need
  `RemoveAll`'s success post to give absence (arguable since the extension's `ENOENT` decision, not made).
- **Decision.** Made (the coordinator's, decided; internal, no client-visible change).

## 2026-11-14: `os.truncSup` / `os.File.Truncate.specAu` (the part's, Lean-first) and `walTailW` -- the caller's property of the start state

- **Spec.** `LinuxFs/Spec/os/File__TruncateAu.lean` (`os.truncSup`, `os.File.Truncate.specAu`); `walTailW`
  (`LinuxFs/Proof/.../wal/Handle.lean`, the handle's tail, internal).
- **Defect.** The truncate at the tail's write position (`cut`'s, `os.File.Truncate.specWalTail`, whose pre is a tail
  that may be in a window) needs `lo ≤ wr` of a window for its first step's crash condition (`crashOkA_rzStart`):
  the crashes of size in `[wr, lo)` are new. The invariant kept it (`WalAbsD.winLo`), but it is false of a write past
  the size from an exact tail (W6 log, twentieth session, finding 1), so the writer past the size could not be
  proved. The supply (`os.truncSup`) quantifies over every state and could not be told the handle's fact.
- **Evidence.** W6 log, twentieth and twenty-first sessions (findings 1 and B); option (A).
- **Change (made, `wal-save22`).** `os.truncSup K p tg P` (`P` defaults to `True`) tells the supply `m0.lo ≤ tg ∨ P
  m0` of each attempt's state; `specAu` takes `P` and `P m` of the state it starts from (every later attempt starts
  from a state an attempt announced or landed, `lo ≤ tg`: `os.announce_lo_le`, `os.rsPost_lo_le`). The four fileutil
  AU specs keep the default (their proofs pass `fun _ => True`). `walTailW`'s pure facts gain `LoWr m (o0 + |out|)`
  (no window open, or `lo ≤` the write position); `walTail_truncSup` takes `P := LoWr · wr`. The invariant's
  window branch (`WinLast`) has `WinHead` in place of `lo ≤ wr` (internal).
- **Decision.** Made (the coordinator's option (A), decided; internal, no client-visible change).

## 2026-11-14: `os.ftDoneH` / `os.ftUndoneH` (the part's, Lean-first) -- the candidates' values past the old size (`TcFrom`)

- **Spec.** `LinuxFs/Spec/os/File__TruncateAu.lean` (`os.ftDoneH`, `os.ftUndoneH`, the caller's halves of a
  truncate's outcome); `TcFrom` (`LinuxFs/Proof/os/TcKnows.lean`).
- **Defect.** The caller learns only which bytes past the size have known candidates (`TcKnows`), not what they
  are, so after `cut`'s truncate the handle cannot know that nothing but zeros is known past `hi` (`PastZ`, W6
  log, twenty-second session), which the writer past the size needs of the bytes it grows over.
- **Evidence.** `rsTail`: past the old size a truncate's outcome knows `m.pc b ++ [(0, n)]` or the announcement's
  `tc` (a subset of `m`'s); the caller cannot see either through its half.
- **Change (made, `wal-save22`).** Both posts' pure fact is `TcKnows … ∧ TcFrom m (max m.size tg) tc rz`: `rz`
  keeps `m.rz`, and each candidate of `tc` from `max size tg` on is one `m.pc` knew or a zero stamped 0 or with a
  stamp of `rz`. Proved for the WAL's supply (`TcFrom.rsTail`) and carried by the retry loop (`TcFrom.trans`);
  consumers (`DefsAu`, `ZeroToEndAu`, `preallocExtendTruncAu`, `TruncWalTail`) take `.1`. `fallocDoneH` unchanged
  (no user needs it yet).
- **Decision.** Made (internal, weaker-or-equal knowledge given to the caller; no client-visible change).

## 2026-11-14: `os.File.Close.specClosed` (the part's, `LinuxFs/Spec/os/File__CloseClosed.lean`) -- the package's initialization

- **Spec.** `os.File.Close.specClosed` (a closed `*os.File`'s `Close`), and `wp_lockedCloseLeft`
  (`CreateLockedLeft.lean`, internal), which calls it.
- **Defect.** Over the closed-file model (`File.Close.impl` returns `&PathError{"close", name, ErrClosed}` on fd -1,
  `wal-create18-closewip`), the result loads `os.ErrClosed`, whose points-to (and the error's `fmtErrorOk`) only
  `isPkgInit pkg_id.os` gives (`os.errClosed_of_pkgInit`); the pre had none, so the spec was unprovable over the new
  model too.
- **Evidence.** The proof attempt (`LinuxFs/Proof/os/File__CloseClosed.lean`); `os.File.Close.specNil`, which returns
  `os.ErrInvalid`, takes the same premise.
- **Change (made, `wal-create19`).** The pre gains `isPkgInit pkg_id.os` (persistent; `Create` has it from `wal`'s
  dependencies, `Hos`); `wp_lockedCloseLeft`'s pre the same. The spec is proved (`os.File.Close.wp_proofClosed`).
- **Decision.** Made (internal, no client-visible change).

## 2026-11-14: `wal.WAL.renameWAL.spec` / `renameWALUnlock.spec` (internal, the part's) -- arm 2 over the handle before naming

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__renameWAL.lean` (`renameWALPost`'s arm 2),
  `WAL__renameWALUnlock.lean`; the "error arms" entry above, its "Not made (arm 2)".
- **Defect.** Arm 2 (`renameWALUnlock`'s retry returned a reopened WAL) was `U (some x) ∗ SpR x ∗ walOpenWF P Mr w'
  dir ∗ walNamed dir ∗ walPurgeW w' dir`: contradictory for `Create` (`createU (some x)`'s `walCreateQ` and the
  handle's `walOpenW` both hold `walLockedTok`) and unprovable (`walNamed` needs the parent's fsync, which
  `Create` does after `renameWAL` returns), and not where arm 1 leads `Create` (a handle it must still name).
- **Evidence.** `Create.wp_proof`'s arm-2 `sorry` (`Create.lean`); `walCreateQ` (`CreateAu.lean`); `walOpenW`
  (`Ghost.lean`).
- **Change (made, `wal-create20`).** The handle before naming, `walOpenWFU P Mr w dir` (`Handle.lean`, sealed):
  `walOpenWF` with `walDirH`'s naming fact a parameter (`nmd`, default `walNamed dir`; `emp` here), the
  registration done (`walNamesFrag none`: `walInv_register` needs no naming, and the retry's `Open` needs the lock
  token back, which needs the registration first). Laws (`HandleUnnamed.lean`): `walOpenWF_unnamed`,
  `walOpenWFU_named` (with `walNamed dir`), `walOpenWFU_dirAcc`. Arm 2 is `∃ x, UH x ∗ walOpenWFU P Mr w' dir ∗
  walPurgeW w' dir`, `UH : Nat × Nat → IProp GF` a new parameter of `renameWALPost`, `renameWAL.spec`,
  `renameWALUnlock.spec`: the caller's residue once the handle holds its share. `Create`'s is `createUH`
  (`CreateRename.lean`: `Q`, the fresh past state, a fraction of the new name's claim with the rename its last
  writer, `osLogLb (x.1 + 1)`, the absent `nm.tmp`'s claim, the area's split record with `nm`), which arm 1
  reaches too; `createSpR` now carries the last-writer fact and the log bound (from `renDirOut`'s `logOut`,
  `lastWrite_log_restrict`). Supersedes the "error arms" entry's suggestion (`walDirH` with `walNamesFrag (some
  dir)`).
- **Obligation.** `renameWALUnlock`'s proof needs a `RenameWALOk` law turning `U (some x) ∗ SpR x` (and what
  `Create` lends through `Sp`: the split record, for the registration) into `UH x` and the reopen's resources
  (`walUnlockedTok` after the registration and `walLockedTok_unlock`): to design with its `Open`/`ReadAll`
  variants (the "(2) Create-specific" entry above).
- **Decision.** Made (internal, no client: `renameWAL` is `Create`'s; the coordinator's task 1, `wal-create20`).

## 2026-11-14: `wal.WAL.SaveSnapshot.specPre` (internal, the part's) -- the indices after the call

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__SaveSnapshotPre.lean`.
- **Defect.** The post returned `walPreIn … snapi' enti'` for some `snapi' enti'`, nothing said of them; `Create`'s
  handle (`walHandleIn`) needs `max enti snapi + 1 < 2^64` of the fields it returns.
- **Evidence.** The pinned `SaveSnapshot` raises `w.enti` and `w.snapi` each to the snapshot's index if below it
  (the translation, `WAL.SaveSnapshot.impl`). `Create.wp_proof`'s arm 1 (`wal-create21`).
- **Change (made, `wal-create21`).** The post adds `⌜(snapi' = snapi ∨ snapi' = sm.Index') ∧ (enti' = enti ∨
  enti' = sm.Index')⌝` (every arm); the proof unchanged but for the fact.
- **Decision.** Made (internal; strengthening a post).

## 2026-11-14: `walCreateQ` / `walDirH` (internal, the part's) -- the tail registered at the commit; the tail's name

- **Definitions.** `walCreateQ` (`CreateAu.lean`), `walDirH` (`Handle.lean`).
- **Defect.** (1) `walCreateQ`'s committed arm gave `walTailsFrag ∅`, the handle to register its tail later. A
  later registration (`walTailsRes_register`, inside `walInv`) finds the invariant's history and layout only up to
  `WalAbsD` (no step after the commit pins them to the fresh WAL's), while the handle's encoder CRC and file offset
  are the fresh WAL's: the tail record's `H`/`md`/`cuts`/`wr` could not be shown to match. (2) `walDirH` asked the
  tail file's name to be `child dir nm0`; `Create`'s segment was opened as `dir.tmp/0000…0000.wal`, and Go's
  `f.Name()` keeps that path after the rename.
- **Change (made, `wal-create21`).** (1) The commit registers the tail (`walTailsRes_register` on the new layout,
  `createLay_tailBound` its record boundary): `walCreateQ`'s committed arm holds `walTailReg dir t` (the holder's
  half of the tails' authority `{dir ↦ γ}`, the key, the tail record's half `t`), `t` a new parameter
  (`createTailG Mr md jr nm J g` from `createU`). (2) `walDirH`'s name fact is `∃ pd, name = child pd nm0` (`cut`'s
  `w.seq()` reads only the base, `baseModel_child_walFileName`).
- **Obligation.** `renameWALUnlock`'s `RenameWALOk` law (the retry's `w.Close()` and the reopen) now unregisters the
  tail too (`walTails_unregister`, `Close`'s).
- **Decision.** Made (internal, no client-visible change).
## 2026-11-14: `pbutil.MustMarshalMessage.specWalSnap` (internal, the part's) -- the size premise

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/pkg/v3/pbutil/MustMarshalMessageWalSnap.lean`.
- **Defect.** No bound on the encoding's size: `proto.Marshal` allocates it, and an allocation above Go's
  `maxAlloc` panics (`proto.MarshalPb.spec`'s premise `size c < 2 ^ 48`); `walSnapAt` bounds nothing, so the
  triple is unprovable over the part's `MarshalPb.spec`.
- **Evidence.** The proof (`wal-leaf3`): `wp_Marshal pbSnapC pbSnapC_reg sp c trivial ?_` has no argument.
- **Change (made, `wal-leaf3`).** The premise `(Mr.encSnap sm).length < 2 ^ 48`. Both callers have it:
  `SaveSnapshot.spec`'s pre gives `< 2 ^ 40`; `SaveSnapshot.specPre`'s frame bound `≤ lim < 2 ^ 47` (the record's
  data within its encoding, `recSize`). The non-nil result is derived (the encoding is non-empty, `Index` set:
  `snapEnc_ne_of_index`), not assumed.
- **Decision.** Made (internal, minimal, no client-visible change).

## 2026-11-14: `pbutil.MustUnmarshalMessage.specWalSnap` (internal, the part's) -- `U` says nothing of protobuf-go (proposed, not made)

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/ReadAllCallees.lean`.
- **Defect.** (1) The premise `U.decSnap bs = some s` is about the client's parameter `U : WalUnmarshal`, which no
  hypothesis ties to protobuf-go (`WalUnmarshal.Ok` ties it to `Mr` only): `bs` need not be any snapshot's
  encoding, `proto.Unmarshal` may fail (the code panics) and the decoded index/term need not be `s`. (2) The pre
  lacks `isPkgInit pbutil` (the call to `proto.Unmarshal` needs `proto`'s, which comes from it).
- **Evidence.** `proto.UnmarshalPb.spec` (part copy) at `pbSnapC`: success only when `bs = snapEnc c₀` for a
  `c₀` with valid unknown fields; the decoded content is `c₀` only then.
- **Proposed change.** A premise on `U` (a `ReadAll` hypothesis the client discharges for its codec, as
  `walSnapAt` ties `Mr` to `snapEnc`): `∀ bs s, U.decSnap bs = some s → ∃ c : WalSnapC, (∀ p ∈ c.levels,
  ufWire p.1 p.2) ∧ bs = snapEnc c ∧ (c.model.Index', c.model.Term') = s`, and `isPkgInit pbutil` in the pre.
  Then the proof is `MustUnmarshalMessagePb.wp_proof`'s over the part's `UnmarshalPb.spec`, with
  `snapOwnC_freeze` for the read-only snapshot.
- **Decision.** Open: it adds an obligation to `ReadAll`'s callers (`U`'s coherence with protobuf-go), the
  coordinator's call. **Adopted** (the coordinator, decided; made on `wal-leaf4`): the law is
  `WalEnc.WalUnmarshal.SnapCoh U` (`ReadAllCallees.lean`, a pure `def`, for C6 to discharge with the client's
  codec), a premise of `specWalSnap U` itself (`U.SnapCoh → ∀ sp d dq bs s, …`), and `isPkgInit pbutil` in the
  pre. Proved (`MustUnmarshalMessage.wp_proofWalSnap`). `WAL.ReadAll.wp_proof` takes `hUs : U.SnapCoh` next to
  `hU : U.Ok Mr`. (A canonical-only `U`, one decoding exactly the `snapEnc` images, satisfies both `Ok` and
  `SnapCoh` when `Mr.encSnap` is `snapEnc` of a valid content, as `walSnapAt` already requires.)

## 2026-11-14: `fileutil.CreateDirAll.specTmp` (internal, the part's) -- the commit bound on an existing directory

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/CreateCallees.lean`, `specTmp`'s success post
  (`h'.next ≤ n ∧ … ∗ osCommitLb n`: every entry that wrote `name` committed).
- **Defect.** False when `name` already holds a directory (the case `specTmp` adds): `TouchDirAll` (the fork's,
  F-N2) syncs `name`'s parent only in its `Exist` branch and, in the other, for each directory its climbing loop
  collected (`created`). `Exist(d)` is `Stat(d) == nil`, and `Stat` of an existing directory may fail (any errno:
  `os.Stat.wp_dirS`, the extension's environmental failure); after such a failure the loop's `Exist(d)` may
  succeed, so `created = []`, `MkdirAll` returns `nil` on the directory, nothing is synced, and `CreateDirAll`
  returns `nil` with `name`'s entries possibly uncommitted (the leftover `nm.tmp`'s `mkdir` from earlier in the
  generation). No premise `Create` can give rules it out (its `RemoveAll(nm.tmp)` leaves `tmpDirH` of any history).
- **Evidence.** The translation of `TouchDirAll` (`LinuxFs/Code/.../fileutil.lean`, fileutil.go:49); found
  designing `specTmp`'s existing-directory proof (`wal-leaf4`). Recorded as a durability gap of the fork's F-N2
  patch: `nonissues/etcd-fork-touchdirall-stat-error-no-parent-sync.md`.
- **Change (made, `wal-leaf4`).** The success post drops `h'.next ≤ n` and `osCommitLb n` (`∃ h' hJ J, ⌜h'.cur !!
  name = some (.dir J) ∧ hJ.cur = ∅⌝ ∗ …`). `Create` never used them (since `wal-create18` its commit bound comes
  from `syncDir(nm.tmp)` and the later parent fsync); its pattern loses `%n0`/`#Hcm0` and `hJs.2.2` becomes `hJs.2`.
- **Decision.** Made (internal, weaker post nobody used; no client-visible change).

## 2026-11-14: `fileutil.CreateDirAll.specTmp` (internal, the part's) -- a leftover `.touch` needs its file

- **Spec.** `specTmp`'s pre (`tmpDirH jp name h`: `name` holding nothing or a directory of files, the claims
  whole) and `tmpSub` (`CreateCallees.lean`).
- **Defect.** Too weak for the existing-directory case: the directory may hold a leftover `.touch` (a crash, or an
  error, between `IsDirWriteable`'s create and remove), and `IsDirWriteable`'s `os.WriteFile(dir/.touch, "",
  O_TRUNC)` then truncates that file, a step on its `OsMeta` and bytes (`os.OpenFile.wp_truncS` takes `trFile i
  False`). `tmpSub` holds only claims (names), no file's `OsMeta`; neither does any producer of `tmpDirH`
  (`walAreaRes`'s `TmpOk`, `os.RemoveAll.specDirS`'s `rmAllOut`, `TouchDirAll`'s error arms: `specEmptyS` drops the
  probe's `trFile`). So the case is unprovable: nobody owns the file the truncation changes.
- **Evidence.** `IsDirWriteable.specFile` (`wal-leaf4`, proved) needs `trFile i False` of `.touch`'s file;
  `walAreaRes` (`CreateDefs.lean`); `rmAllOut` (`Spec/os/RemoveAll.lean`).
- **Proposed change.** `tmpSub`'s directory arm also holds each file whole: `∃ hJ, ⌜FilesOnly hJ.cur⌝ ∗ osNames J
  (.except []) 1 hJ ∗ [∗map] c ↦ n ∈ hJ.cur, (∃ i, ⌜n = .file i⌝ ∗ trFile i False)` (or only `.touch`'s). Its
  producers then give the files: `RemoveAll.specDirS` (its pre's files, minus the unlinked ones), `TouchDirAll`'s
  error arms (`os.WriteFile.specEmptyS` returning the probe's `trFile`), and `walAreaRes`'s `TmpOk` for a leftover
  from before a crash (the crash rebuild's file ownership: the deep part). Alternatively restrict `specTmp` to a
  directory with no `.touch` (`Create` cannot show it).
- **Decision.** Open: the coordinator's call (the change reaches `walAreaRes` and the crash rebuild).
  **Adopted** (the coordinator, decided; made on `wal-leaf5`), in its "only `.touch`'s" form: `tmpSub`'s
  directory arm holds `WalFs.tmpEnt (hJ.cur !! .touch)` (nothing, or the file whole, `trFile i False`;
  never a directory). Only `.touch`'s file, because it is the one a callee changes (the probe's
  truncation); the other files of a temporary directory are only unlinked (`RemoveAll.specDirS`, which
  takes no file), and holding them all whole would make `Create`'s unminting give back the new WAL's
  first segment as a `trFile` (`walCreateP` holds its `OsMeta` and bytes but not `trFile`'s facts:
  `ZfGe`, `cut = none` after the writes), for no consumer. Producers: `walAreaRes` (`areaCls`: each
  tagged claim with `tmpClTouch`, the `.touch` of a whole claim under a WAL name's `nm.tmp`;
  `area_takeTmp`/`area_give`), `RemoveAll`'s wrapper (`rmAllOut_tmpDirH`: the file if `.touch` is still
  there), `TouchDirAll`'s error arms (`IsDirWriteable.spec`'s error post now gives the probe's file back,
  over `os.WriteFile.specEmptyS`'s `crTr False o`), `Create`'s exits (the directory has no `.touch`:
  `segClaim_back`, `create_Jback` keep the fact), and at boot the crash's `osFileStart`
  (`osFileStart_trFile`, `Crash.lean`; the area's establishment is C6's).

## 2026-11-14: `decoder.Decode.spec`/`proto.UnmarshalWalRecord.spec` (internal, the part's) -- an empty metadata read back as `nil`

- **Spec.** `LinuxFs/Spec/google_golang_org/protobuf/proto/UnmarshalWalRecord.lean` (its success is `ownRec l r`,
  `walpb/Defs.lean`), and through it `decoder.decodeRecord.spec`/`Decode.spec` (`decPost`); `walHandleIn`'s
  `recBytes mds (some h.md)` (`Handle.lean`), which `ReadAll` must establish for the slice it read
  (`wal-readall26`, obligation (c) of `walOpenWF`).
- **Defect.** `ownRec` says `v.Data' ↦* r.data` only: with an empty metadata (`d.metadata = []`) the slice the
  loop keeps (`metadata = rec.Data`, S/wal.go) may be `nil` for all the spec says, and then the handle's `cut`
  would write a metadata record without the data field (`Record{Data: nil}`), not the model's `recOf` bytes (the
  field present, empty), so `walHandleIn`'s `recBytes … (some md)` (`ds ≠ nil`) is unprovable. Not a Go bug:
  protobuf-go decodes a present bytes field to a non-nil slice (`internal/impl/codec_gen.go`, `consumeBytes`:
  `*p.Bytes() = append(emptyBuf[:], v...)`), and `TestRecordEncoder` measured `proto.Unmarshal(recEnc c)` giving
  back exactly `c`, `Data`'s presence included. The specs drop it: `proto.UnmarshalPb.spec` gives the exact
  content (`c = c₀` when `bs = pbEncC I c₀`), `UnmarshalWalRecord.wp_proof` forgets it (`recOwnC_ownRec`).
  With a non-empty metadata the slice is non-nil from its points-to (its length), so only `[]` is affected.
- **Evidence.** The proof of `ReadAll`'s success arm (`ReadAllWFPure.lean`: `readAll_md_some` gives `st.md = some
  md`, not the slice's non-nilness); `Create.spec` takes the metadata non-nil but may take `[]`; `walInv_alloc`
  admits a WAL found at boot with any metadata below `2 ^ 41`.
- **Proposed change.** Either (A, no client change) the decoder keeps the content's presence: `ownRec l r`
  gains `⌜∀ r₀, bs = walRecEnc r₀ → (recOf r₀).data.isSome → v.Data' ≠ slice.nil⌝` over the frame's bytes
  `bs` (from `UnmarshalPb`'s exactness), carried by `decodeRecord`/`Decode` and the reader's model (`goDecode`'s
  accepted frames are the encoder's for the WAL's files, `walReadFiles_running` at the byte level); or (B) the
  metadata non-empty: `Create.spec` takes `md ≠ []` (the server's is a marshalled `etcdserverpb.Metadata` with
  both ids set, never empty) and `WalsBounded` carries `0 < |d.metadata|` (and `walInv_alloc` takes it of the
  WALs found at boot), so the slice's length gives `≠ nil`. (B) is a few lines; (A) is the faithful one.
- **Decision.** Open: (B) adds a client premise to `Create` and an assumption on the WALs found at boot; the
  coordinator's call. Until then `ReadAll`'s `walOpenWF` takes it as a marked `sorry` (`hmdnn`).
  **Decided 2026-11-14 (coordinator; `wal-readall27`): (B).** The coordinator's first choice, relaxing
  `walHandleIn` to accept a `nil` slice at `md = []`, is not sound: `cut` encodes `Record{Type: …, Data:
  w.metadata}` as is (S/wal.go:842) and `record.proto`'s `data` is a proto2 `optional bytes`, so protobuf-go
  omits the field for a `nil` slice and writes it, empty, for `[]byte{}` (`recEnc`'s `optBytesField`, measured by
  `TestRecordEncoder`); a handle with a `nil` metadata would write a metadata record other than the model's
  `walRecEnc (recOf ⟨metadataType, _, []⟩)` (the field present), which the segments' byte model (`tailStream`,
  `WalAbsD`'s streams, the reader) fixes. Accepting it would need that model to admit both encodings of an empty
  metadata record, or (A). Made: `Create.spec` takes `md ≠ []` (beside `mp ≠ nil`; the server's metadata is a
  marshalled `etcdserverpb.Metadata` with both ids set); `WalsBounded` keeps `d.metadata ≠ []` (`Create`'s
  commit from the premise; no other step changes a metadata; `walInv_alloc`'s caller for the WALs at boot,
  none at the run's start); `ReadAll` gets the slice non-nil from its points-to's length.

## 2026-11-14: `walHandleIn`'s index bound (internal, the part's) -- `ReadAll` cannot bound `max(enti, snapi) + 1`

- **Spec.** `walHandleIn`'s `max (uint.nat h.enti) (uint.nat h.snapi) + 1 < 2 ^ 64` (`Handle.lean`), which
  `ReadAll` must establish (`wal-readall26`, obligation (d) of `walOpenWF`).
- **Defect.** `w.enti`/`w.snapi` after the loop are indices read from the WAL; nothing bounds them below
  `2 ^ 64 - 1`: `Save`/`SaveSnapshot` take `< 2 ^ 64 - 1` of what they write (their premises), but the
  invariant does not record it, so a WAL read back (or found at boot) may hold index `2 ^ 64 - 1` for all
  `ReadAll` knows, and `cut` would then name its next segment with a wrapped index.
- **Evidence.** `WalsBounded` (`Inv.lean`) bounds only the metadata; `WalAbsD.nameBound` bounds the indices
  before each segment by its name's `ix < 2 ^ 64`, not those of the last segment.
- **Proposed change.** An invariant fact, framed as `WalsBounded` (or a conjunct of it): `∀ dir d, s.wal !! dir
  = some d → ¬ walHasMaxIdx (histM d)`; kept by `Save`/`SaveSnapshot` from their premises, by `Create` (index 0),
  by crashes and cuts (histories' prefixes / unchanged), taken by `walInv_alloc` of the WALs found at boot. No
  client-visible change but the boot assumption.
- **Decision.** Open (an invariant change touching `Save`'s commit steps, which `wal-save*` owns): the
  coordinator's call. Until then `ReadAll`'s `walOpenWF` takes it as a marked `sorry`.
  **Decided 2026-11-14 (coordinator; `wal-readall27`): as proposed**, as a conjunct of `WalsBounded`
  (`¬ walHasMaxIdx (histM d)`): `walInvBody_append` (and `walTail_append`, `walHandleIn_append`) take
  `¬ walHasMaxIdx [o.toM]` of the appended operation, which `Save` and `SaveSnapshot` give from their index
  premises; `Create` starts empty; the other steps keep the history. `ReadAll` bounds `max(enti, snapi) + 1`
  by it (`readAll_idxD`: every index the loop writes is one of the history's, or 0).

## 2026-11-14: `walDirH`'s sequence bound (internal, the part's) -- `ReadAll` cannot bound the tail's sequence

- **Spec.** `walDirH`'s `∃ sq ix, nm0 = walFileName sq ix ∧ sq < 2 ^ 63 + k` (`Handle.lean`), `k` the files
  the handle's pipeline handed over (0 at `ReadAll`), which `ReadAll` must establish for the tail's name
  (`wal-readall26`, obligation (f) of `walOpenWF`).
- **Defect.** Nothing bounds a read-back tail's sequence: `WalAbsD.nameBound` gives the name's form and
  `ix < 2 ^ 64`, not `sq`. `Create` starts at 0 and each `cut` adds one under the handle's receipt bound
  (`walPc_bound`), but receipts do not survive a crash, so across generations the sequence is bounded by
  nothing the invariant keeps (a WAL found at boot, or cut `2 ^ 62` times per generation over two
  generations, may hold `sq ≥ 2 ^ 63`). Then `cut`'s `seq + 1` could wrap (`w.seq()` is a `uint64`).
- **Evidence.** The assembly of `walOpenWF` in `ReadAll` (`wal-readall26`).
- **Proposed change.** Either an invariant fact (every `.wal` segment's sequence `< 2 ^ 63`, kept by `cut`
  with a premise `sq + 1 < 2 ^ 63` that its caller takes from a bound the invariant then must keep: no
  natural source) or, simpler, `walDirH`'s bound weakened to what `cut` needs, `sq + k < 2 ^ 64 - 1`-style
  against `uint64` wrap, with the tail's `sq < 2 ^ 64` from the name's 16 hex digits and the remaining room
  as a premise on `ReadAll` (the same shape as the index bound above: `sq < 2 ^ 63` of the tail an
  assumption on the WALs found at boot, kept by `cut` only while receipts bound it). Needs the coordinator's
  design: no option is free.
- **Decision.** Open: the coordinator's call. Until then `ReadAll`'s `walOpenWF` takes it as a marked `sorry`.
  **2026-11-14 (`wal-readall27`): the coordinator chose a receipts budget; designed, not made.** The sketch (a boot
  premise `sq < 2^63` on `walInv_alloc`, each cut consuming an exclusive receipt) does not close across generations
  (the handle's `⧗` vanish at a crash; the next boot's premise is not implied). Design (`notes/bounds-plan.md`, "The
  WAL's segment sequence"): crash-stable persistent receipts `⧖` of the global step counter, `WalAbsD.nameBound` with
  sequence `first + k`, the invariant holding `⧖ |lay.cuts|` per WAL (deposited by `cut` after a counted step), or `⧖
  |d.H|` (deposited at `Save`'s commit; a crash keeps a prefix). No statement of `walDirH` changes. `ReadAll`'s `hsq`
  stays a marked `sorry` until it is made.
  **2026-11-14 (`wal-readall28`): made, the alternative** (`⧖` of every history's length in the invariant's ghost
  state, `walStepsLb`; `WalAbsD.seqName`; `notes/bounds-plan.md`, "Made"). No client-visible statement changed; the
  `sorry` is gone.

## 2026-11-14: the resize supplies' `P` (internal, the part's) -- a growth's supply cannot bound the crash size

- **Spec.** `os.truncSup K p tg P` (`LinuxFs/Spec/os/File__TruncateAu.lean`) told `m0.lo ≤ tg ∨ P m0`;
  `fallocSup K i tg` (`Proof/syscall/FallocateAu.lean`) told only `m0.size ≤ tg`; `preallocExtend(Trunc).specAu`,
  `Preallocate.specAu`, `ZeroToEnd.specAu` passing supplies with the default `P`.
- **Defect.** The WAL's growth supplies (`ZeroToEnd`'s growth of the lent tail back to its size, `wal-tc19`)
  need `min lo tg ≤ wr` of the state they start from (`rzGrow_pure`: the growth's crash sizes from `lo` on are
  the window's), and the truncate's also `size ≤ tg`; `lo ≤ tg` (the old second disjunct) is too weak for a
  growth (`tg` the size), and the default `P` says nothing. The supplies see only the state's `OsMeta`.
- **Evidence.** `walTail_fallocSup`/`walTail_truncSupG` (`GrowSup.lean`).
- **Change (made, `wal-tc19`).** `os.truncSup` told `⌜P m0⌝`; `os.File.Truncate.specAu` takes `P m` and `∀ m',
  m'.lo ≤ min m.lo sz → m'.size ≤ max m.size sz → P m'` (every later attempt starts from an announced or landed
  state, `lo := min lo tg`); `fallocSup … P` told `⌜P m0⌝`; `preGrownH` carries `m'.lo ≤ m.lo`; the
  `preallocExtend(Trunc)`/`Preallocate` specAu take `P` with `∀ m', m'.lo ≤ m.lo → m'.size ≤ sz → P m'`;
  `ZeroToEnd.specAu` takes `P` (the truncate to `o`) and `Q` (the growth) with `P m` and `∀ m', m'.lo ≤ min m.lo
  o → m'.size ≤ m.size → P m' ∧ Q m'`, and its success post gains `m'.lo ≤ min m.lo o` (the handle's `LoWr`).
  The WAL passes `LoWr · wr` (truncate, as before) and `lo ≤ wr ∧ size ≤ tg` (growth). Lean-first specs,
  proved; no trusted change.
- **Decision.** Made (internal; the only instances are the WAL's).

## 2026-11-14: `ZeroToEnd.specWalTail` and `TailMetaZ` (internal, the part's)

- **Spec.** `ZeroToEnd.specWalTail` (`ReadAllTailCallees.lean`, a hypothesis of `WAL.ReadAll.wp_proof`):
  post `TailMetaZ` (`TailMetaW` without `PastZ`, so `TailZ` of the zeroed tail); pre without `isPkgInit errors`.
- **Defect.** `TailZ` of the zeroed tail is not provable: a crashed tail (`initMeta`: `zf = pageEnd size`,
  `cz = 0`) or a synced one need not know the candidates of its last page past the size, and `ZeroToEnd`
  (`ZteMeta`) does not make them known; what the fdatasync after it needs is only the page cache known zero to
  the end of the size's page (`TailZ.synced_of`), which `ZeroToEnd.specAu` gives. `ZeroToEnd.specAu` needs
  `isPkgInit errors`.
- **Change (made, `wal-tc19`).** `TailMetaZ m bs := |bs| = size ∧ maps = ∅ ∧ pageEnd size ≤ max size cz`;
  `specWalTail`'s pre gains `isPkgInit errors` (`ReadAll`: `iPkgInit`, adapted), its post `sz' = sz`. Proved:
  `ZeroToEnd.wp_specWalTail` (`ZteWalTail.lean`, over `ZeroToEnd.specAu`).
- **Decision.** Made (internal).

## 2026-11-14: `wal.Create.spec` (the part's) -- the success arm is false when the parent's fsync fails and its close succeeds

- **Spec.** `wal.Create.spec`'s first arm: `err = nil` gives `walOpenWF P Mr w dir`, `walNamed dir`, `Q`, ...
- **Defect.** Not the spec's: the code's. After a failed `fileutil.Fsync(pdir)`, `Create` calls `dirCloser()`,
  which assigns `pdir.Close()`'s result to `perr`; a successful close makes `Create` return `(nil, nil)` and skip
  its deferred `cleanupWAL`. Over `fsExt` the fsync may fail (`Fsync.specDirS`) and the close succeed, so no
  spec with an honest success arm holds (`nonissues/etcd-wal-create-parent-fsync-nil-nil.md`; etcd's
  `bootstrapNewWAL` would dereference the nil WAL).
- **Evidence.** The continuation after `renameWAL` (`wal-create22`).
- **Proposed change.** None to the spec: the fork fix `notes/wal-fsext-fork/0005-...diff` (`pdir.Close()` on
  that path), then retranslate; the spec stays as it is.
- **Decision.** Pending the user (a fork change). Until then `Create.wp_proof` keeps a marked `sorry` on that
  path only.

## 2026-11-14: `wal.Repair.spec` (the part's, over `fsExt`) -- the `false` arm after a failed `Truncate` or `Fsync` cannot return the lock token

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/Repair.lean` (`wal.Repair.spec`): every arm's post
  returns `walUnlockedTok` (framed, the entry "the lock token taken" above).
- **Defect.** Unprovable on two of the `false` arms. `walUnlockedTok`'s `walTailsFrag ∅` makes `Repair` unregister
  the tail it registered (the pending token, kind `true`, for its truncate at `wr`), which needs the tail idle
  (`WalTailIdle`: exact). After a failed `f.Truncate(lastOffset)` (`os.ftUndoneH`: the truncate's window open,
  `lo = wr`) or a failed `fileutil.Fsync(f.File)` after it (the window open, landed or not), the Go code returns
  `false` with no sync, and nothing the program can do closes the window. The state is crash-safe
  (`crashOkA_tailRep`: the window of a `RepOld` tail); only the unregistration fails.
- **Evidence.** The W7-W12 log, twelfth session ("Finding", option (b)); S/repair.go:83-97. Every client stops
  on `false`: the WAL tester's `restartRead` returns `readFail` (examples/etcd/wal/wal.go:200-202), etcd's
  `openWALFromSnapshot` calls `lg.Fatal` (server/etcdserver/bootstrap.go). Plan §6 Q6 (honest error posts: a
  client stops on these errors; `Sync`'s error arm already loses the handle).
- **Proposed change.** The post's token becomes `walUnlockedTok ∨ ⌜b = false⌝`: on `true` the token comes back;
  on `false` it may not (the proof returns it on every `false` arm but the two above). Nothing else moves
  (`∃ o, Q o`, the area's resources and the call permission are returned on every arm). The tester's proof
  (`restartRead`) uses `Repair`'s token only on `true` (the retried `Open`).
- **Decision.** Accepted (the coordinator, under plan §6 Q6, 2026-11-14: option (b) of the twelfth session's
  finding); applied by `wal-repair24` (the W7-W12 log, thirteenth session).

## 2026-11-14: `wal.WAL.sync.specC` (internal, the part's) -- the error arm keeps the lock token; `WAL.Close.specU`

- **Spec.** `WAL.sync.specC`'s error arm `⌜err ≠ nil⌝` (the handle and the lock token lost).
- **Defect.** `Create`'s cleanup (`cleanupWAL` after a committed rename whose parent fsync failed) runs `w.Close()`;
  when its `sync` fails, `Close` returns before unlocking, and `Create` must still merge `nm.tmp`'s claim back to
  the area (`create_areaBack`, which needs a token excluding the free one): `walLockedTok`, which the failed
  `sync` still holds (`walOpenW`: its flush failure leaves it, the fdatasync returns the pending-cut flag).
- **Evidence.** `cleanupWAL`'s design (W4 log, twenty-fourth session, (b)); `wal-create23`.
- **Change (made, `wal-create23`).** `sync.wp_core`'s error arm returns `walOpenW w dir`; `specC`'s error arm
  `⌜err ≠ nil⌝ ∗ walLockedTok` (`walOpenW_lockedTok`); `sync.spec`/`specCut` unchanged (they drop it). New:
  `WAL.Close.specU` (the cleanup's `Close`: over `walOpenWFU`, no update, the commit-free put-back
  `walCloseLawU`), post `(walUnlockedTok ∗ osCallPerm 1) ∨ (⌜err ≠ nil⌝ ∗ walLockedTok)` (the left arm whatever
  `err`: the directory's close failed after everything else).
- *Obligation, not made*: `Create`'s deferred `f.Close()` after the cleanup needs the segment's lock file: closed
  (`os.ownFile f (-1)`) when `Close` succeeded, open when its `sync` failed. Both need the handle's tail lock to be
  `Create`'s `f` (`walOpenWFU` hides it: a parameter `lt`, from a copy of `walHandleIn` with `lt` free), and the
  failed arm needs the tail file back from `sync`'s error arms (through `wp_tailWriteAtW`, `wp_tailWriteW`,
  `wal.tailWriterW`'s `B`, `flush`), and `renameWALPost`'s arm 2 must return `walLockLeft f …` (the retry's
  `w.Close()` closed it, or its `sync` failed and left it open).
- **Decision.** Made (internal).

## 2026-11-14: `time.Time.Format.spec` (trusted, an axiom) -- its result unconstrained; `cleanupWAL`'s rename

- **Spec.** `time.Time.Format.spec` (`Spec/time/Time__Format.lean`, axiom `Proof/time/Time__Format.lean`): post `True`.
- **Defect.** `cleanupWAL` renames the WAL to `fmt.Sprintf("%s.broken.%v", w.dir, time.Now().Format("20060102.150405.999999"))`;
  with nothing known of the timestamp the target may hold `/` (a path under some other directory) or be any length,
  and no `os.Rename` spec (nor ownership) covers an arbitrary target.
- **Evidence.** `cleanupWAL`'s proof (`wal-create23`; W4 log, twenty-fifth session).
- **Proposed change.** A spec of `Format` for that layout: the result's characters are digits and `.`, its length at
  most 22 (Go's layout: `yyyymmdd.hhmmss` and a fraction of up to six digits, trailing zeros and a bare `.` dropped).
  Until then `cleanupWAL`'s proof takes it as a callee hypothesis. Separately an `os.Rename` spec over `fsExt` for a
  target name past 255 bytes (`ENAMETOOLONG`, nothing changed).
- **Decision.** Pending the user (a trust-boundary change).

## 2026-11-14: `os.File.WriteAt.specLong` (the part's) -- the failure arm's `OsMeta` and page cut are false past 1 GiB

- **Spec.** `LinuxFs/Spec/os/WriteLong.lean`, `os.File.WriteAt.specLong` (no `SpecPlan` counterpart); its
  callers' error posts restate it: `os.File.Write.wp_long` (`LinuxFs/Proof/os/OffLong.lean`) and `os.fileB`
  (`LinuxFs/Proof/os/WriterStream.lean`).
- **Defect.** Unprovable past `maxRW` (1 GiB), failure arm. (1) The `OsMeta` `pwPost m off A j`: an attempt
  that lands its whole chunk `[nn, E)` raises `cz` to `pageEnd (off + E)` (`pwCz`, when the zeros known start
  at or below `off + E`); if a later chunk is then announced (`A > E`) and the write fails before reaching `A`,
  the file's `cz` keeps that raise, but `pwPost m off A j`'s is `m.cz` (`j ≠ A`), and no other `A`, `j` gives
  the announcement (dirty range, `zf`, `tc`, `hi`) the later chunk made. (2) `PwCut off len j`: a whole chunk
  of `2^30` bytes from an offset off a page boundary lands and the next attempt fails with nothing written:
  `j = 2^30`, `off + j` is not on a page boundary.
- **Evidence.** The Löb step of `os.File.WriteAt.wp_proof_long` (`LinuxFs/Proof/os/WriteLong.lean`): the
  `cz` of `pwPost (pwPost m off A A) (off + A) c 0` is `pwCz m off A A`, not `pwCz m off (A + c) A = m.cz`;
  the page cut: `PWriteFinish`'s `PwCut (off + nn) c k` with `k = c` says nothing of `off + nn + c`'s page.
- **Proposed change.** The post gains the end `E` of the last chunk that landed whole (`E ≤ j`, `j = A → E = A`;
  `0` if none): the `OsMeta` is `os.pwPostE m off A j E` (`pwPost m off A j` with `cz := pwCz m off E E`), the
  cut `os.PwCutE off len j E` (`PwCut off len j`, or `j = E` within `maxBytes`). Up to `maxRW` (`E = 0` or
  `E = j = A`) and on success (`E = j = A = len`) both are `pwPost`'s and `PwCut`, definitionally or by a
  lemma; the callers' error posts take the same change (both callers drop that arm's resources).
- **Decision.** Made (internal to the part: only the failure arm of a write past 1 GiB moves; no client-visible
  ghost state; the success arm unchanged). `wal-wlong1`.
## 2026-11-14: `wal.ValidSnapshotEntries.spec` (the part's, W8) -- restated over `fsExt`

- **Spec.** The main tree's axiom `Spec/.../wal/ValidSnapshotEntries.lean` (`walUnlockedTok` framed, the AU over
  `walDirIs` unchanged, success `walSnapsAt ps (walValidSnaps (d.H.map toM) d.cut)`), restated over `fsExt`:
  `LinuxFs/Spec/.../wal/ValidSnapshotEntries.lean`.
- **Defect.** None of the main tree's statement: only plan §3's binders change (`walAreaOk walCodec Mr`, the
  area's spine `osPathS R r qp jr` and `walAreaRes jr` framed, `osCallPerm 1` framed, the update at
  `walAuMask`; premises `InArea r dir nm`, `NameOk nm`, `cleanAbsPath r`, `dir.length < 2^59`), as `Repair`'s
  and `OpenForRead`'s, which read the same directory the same way.
- **Evidence.** `Repair.spec`, `OpenForRead.spec` (the same binders); S/wal.go:698-791.
- **Change (made, `wal-vsnap1`).** The restated spec; the update commits unchanged where the proof pins the
  segments (before the retry loop: every attempt reads the same pinned files, so the retry needs no second
  commit).
- **Decision.** Made (the restatement plan §3 prescribes).

## 2026-11-14: `decoder.Decode.spec` (the part's) -- no `errors.Is(err, io.ErrUnexpectedEOF)` answer on an I/O error

- **Spec.** `decPost`'s I/O arm (`⌜IoE err⌝`, `DecDefs.lean`) and `decAns` (only `errors.Is(err, io.EOF)`).
- **Defect.** Too weak for read mode's callers: `validSnapshotEntries` (W8) and `ReadAll` in read mode accept
  `errors.Is(err, io.ErrUnexpectedEOF)` as the end; on an `IoE` error the proof knows no answer, so a `true` would
  make a partial read a success. In Go the readers' errors are `*PathError`s of an errno, for which it is `false`.
- **Evidence.** S/wal.go:772-776 (VSE's exit test); `ReadBridge.lean` (the readers' errors are `errnoPathErr`).
- **Proposed change.** Carry the `io.ErrUnexpectedEOF` answer as the `io.EOF` one: `decRdE` and `decAns` gain
  `isEofAns e ueof` (with `e ≠ ueof` for an `IoE` error, as `¬ IoE eof`), `walDecFiles_mk` proves it from an
  `errors.IsPathErrnoEof`-style spec for `ueof`.
- **Decision.** Pending (internal; `validSnapshotEntries.specPinned` stays a hypothesis of VSE until it is made).
  **2026-11-14 (`wal-vsnap2`): adopted, refined.** A general `decide (e = ueof)` answer is false of `Decode`'s
  own errors (a `fmt.Errorf("%w ...", io.ErrUnexpectedEOF)` is not `ueof` but `errors.Is` finds it), so the
  answer is carried only on the I/O errors, which are the ones `Decode` passes on: `notUeof e` (`errors.Is(e,
  io.ErrUnexpectedEOF)` returns `false`, for the value the global holds; no new parameter), `ioUeof IoE e`
  (`e` nil or not `IoE`, or `notUeof e`) in `decRdE` and in `decFile`'s and `ownFbr`'s `FileInfo` result,
  and `notUeof err` in `decPostB`'s I/O arm. The readers' evidence: `errors.IsPathErrnoEof.spec` (a
  hypothesis) now also covers `io.ErrUnexpectedEOF`'s value (the same argument: a fifth `errors.New`
  allocation), `walPathErr_ueof` (`ReadBridge.lean`).

## 2026-11-14: `openWALFiles.spec` (internal, the part's) -- the closer not specified

- **Spec.** `LinuxFs/Spec/.../wal/openWALFiles.lean`: the success arm said nothing of the closer `cl`.
- **Defect.** Too weak for `validSnapshotEntries`/`Verify` (`defer func() { if closer != nil { closer() } }()`):
  the call needs a triple.
- **Evidence.** S/wal.go:494 (`closer := func() error { return closeAll(lg, rcs...) }`); W8 session's gap 2.
- **Change (made, `wal-vsnap2`).** The success arm adds `wal.walCloser write frs lfs cl` (`CloseDefs.lean`):
  `cl` non-nil, and `□` a triple of `cl()` over each reader's file again closable (`wal.walClosable write fr
  lf`: the `*fileReader`'s file, its fd whole, in write mode the lock's `lockedFile`), returning some error.
  Write mode (`openAtIndex`) drops it.
- **Decision.** Made (internal; no ghost state).


## 2026-11-14: `decoder.Decode.spec`/`decodeRecord.spec` (internal, the part's) -- the I/O arm loses the files' streams

- **Spec.** `decPostB`'s I/O arm (`LinuxFs/Proof/.../wal/DecDefs.lean`): `⌜IoE err⌝ ∗ ownRecAny rp ∗ ∃ fs' off' c',
  ownDecoder d IoE eof fs' off' c' false`.
- **Defect.** Too weak for `wal.Repair` (S/repair.go:30-106): on a reader's I/O error its `default` arm returns `false`
  and the deferred `f.Close()` runs, which needs the segment's `*os.File` (`os.File.Close.spec`: `os.ownFile`, `osFd`),
  held in the segment's stream (`walFileS`) inside the decoder; the arm's decoder is over unknown files `fs'`, so
  the stream cannot be taken out (`ownDecoder_streams`).
- **Evidence.** `RepairLoop.lean`'s `repair_decNorm` (the I/O arm, `sorry`); the decoder only ever leaves files at
  their end (`d.brs = d.brs[1:]`), so its files are always a suffix of `fs` (as the record and stop arms say).
- **Proposed change.** The I/O arm as the first arm's files: `∃ k off' c', ([∗list] F ∈ fs.take k, ∃ q, F.S q) ∗
  ownDecoder d IoE eof (fs.drop k) off' c' false` (`decodeRecord`'s I/O exits build it with `k = 0`,
  `decPost_cons_eof` adds one). Implies the old arm; `ReadAll` (the only other caller) drops it.
- **Decision.** Pending (internal; to be made after `wal-vsnap2`'s change of the same arm lands, to avoid a conflict).
  **2026-11-14 (`wal-vsnap2`): adopted** (the coordinator's decision), as proposed: the I/O arm is `⌜IoE err⌝ ∗
  notUeof err ∗ ownRecAny rp ∗ ∃ k off' c', ([∗list] F ∈ fs.take k, ∃ q, F.S q) ∗ ownDecoder d IoE eof (fs.drop k)
  off' c' false`.

## 2026-11-14: `decoder.Decode.spec`/`decodeRecord.spec` (internal, the part's) -- no `errors.Is(_, io.ErrUnexpectedEOF)` termination on `Decode`'s own errors

- **Spec.** `decPost` (`LinuxFs/Proof/.../wal/DecDefs.lean`): `decPostB ∗ decAns eof err`; only the I/O arm carries
  `errors.Is(err, io.ErrUnexpectedEOF)`'s answer (`notUeof`).
- **Defect.** Too weak for `wal.Repair` (S/repair.go:64: `errors.Is(err, io.ErrUnexpectedEOF)` on every non-`EOF`
  error) and `validSnapshotEntries`/`ReadAll` read mode: on a stop's or a failed `Unmarshal`'s error the call has no
  spec (`RepairLoop.lean`'s `errUeAns_end`, `sorry`).
- **Evidence.** The stop errors are `io.EOF`, `io.ErrUnexpectedEOF`, `fmt.Errorf("%w ...", io.ErrUnexpectedEOF|err)`
  (decoder.go:110-150) and `proto.Unmarshal`'s; `errors.Is` terminates on each in Go.
- **Change (made, `wal-vsnap3`).** `decPost := decPostB ∗ decAns eof err ∗ decUe err`, `decUe err := ⌜err = nil⌝ ∨
  errIsTerm err ∨ notUeof err`, `errIsTerm e` (`LinuxFs/Spec/fmt/ErrorfErrsNot.lean`): `errors.Is(e, u)` returns for
  every pointer target `u`. The hypotheses it comes from carry it: `fmt.ErrorfErrsNot.spec` (pre: each error argument's
  `errIsTerm`; post: the result's), `walpb.Record.Validate.spec` (pre: `ErrCRCMismatch`'s; post: its error's),
  `proto.UnmarshalWalRecordE.spec` (post: its error's), `decEnv` (`ErrCRCMismatch`'s; a part of the hypothesis
  `WalDecEnvSupply`); `io.EOF`'s and `io.ErrUnexpectedEOF`'s are proved (`*errorString` leaves, `errors.wp_Is_leaf`).
  **Deviation from the coordinator's wording** ("the `%w`-wrapped `io.ErrUnexpectedEOF`: true; `io.EOF`: false"):
  only termination is given, no answer. `true` on `fmt.Errorf("%w ...", io.ErrUnexpectedEOF)` is Go's answer but false of
  Perennial's `fmt.Errorf` model (`errors.New(format)`, a fresh leaf), so the hypothesis `ErrorfErrsNot` could not be
  discharged from the model if it claimed it; and no caller needs an answer (`Repair` needs `true` only at the end of the
  frames, where the stop is, `RepairAt`; `validSnapshotEntries`' error arm takes any error). `io.EOF`'s `false` follows
  from `wp_Is_leaf` where a caller needs it.
- **Decision.** Made (internal; no ghost state; the hypotheses' strengthening is true of Go and of the models).

## 2026-11-14: `openLast.spec` (internal, the part's) -- the last segment's name not known valid

- **Spec.** `walLastOpen` (`LinuxFs/Proof/.../wal/OpenLastDefs.lean`), `openLast.spec`'s success arm: the pin of the
  last segment `gL`, its file open at `child dir gL.name`, with pure facts on the layout.
- **Defect.** Too weak for `wal.Repair`'s `createNewWALFile(f.Name() + ".broken", true)` (S/repair.go:62): the open
  specs take `NameOk` of the created name, `repBroken gL.name`, which follows from `NameOk gL.name`; nothing in
  `walLastOpen` gives it (the segments' facts say `.wal` suffix and the entries, not validity).
- **Evidence.** `openLast.wp_proof` has it (`hbok`, from `ReadDir`'s output) and drops it; `Repair.wp_proof`'s
  `io.ErrUnexpectedEOF` arm (`wal-repair26`).
- **Change (made, `wal-repair26`).** `walLastOpen`'s pure facts add `NameOk gL.name` (last). A strengthening;
  `Repair` is the only client.
- **Decision.** Made (internal; no ghost state).

## 2026-11-14: the WAL's raftpb laws (`WalPbIn.*Law`, `WalHsOwn`) -- unprovable for real raftpb as stated (W4c U4)

- **Spec.** The model laws the WAL's `Link.lean` results take of the client's `P : WalPbIn GF`, `U`, `HsO`
  (`LinuxFs/Spec/.../wal/{WAL__Save,WAL__cutPre,WAL__saveEntry,ReadAllCallees}.lean`,
  `LinuxFs/Proof/.../wal/HandleUnnamed.lean`), to be discharged by the raftpb instance (U4).
- **Defects** (the laws are true of Go; they are not provable from this repository's trusted facts):
  1. **No package initialization in the pre.** `WalPbIn.UnmarshalEntLaw` and `WalHsOwn.unmarshal` (pre
     `d ↦*{dq} bs` only) call `pbutil.MustUnmarshalMessage`, whose specs (`MustUnmarshalMessagePb.spec`,
     `specWalSnap`) and `proto.UnmarshalPb.spec` take `isPkgInit pbutil`/`proto`; `WalPbIn.CloneHsLaw` calls
     `proto.Clone` (`ClonePb.spec`: `isPkgInit proto`) on any `P.hsIn` object, including a fresh zero one
     that `WalPbIn.ZeroLaw` makes from nothing; `WalPbIn.IsEmptyLaw` runs `raft.IsEmptyHardState`, which
     reads raft's package variable `emptyState` (node.go:32, :122-124), known only from `isPkgInit raft`,
     again on a fresh zero object. `P.hsIn` cannot carry the initialization: `WalPbIn.NilLaw` (`⊢ P.hsIn null
     hsZero`) and `ZeroLaw` produce it from no resource. (`MarshalEntLaw`/`MarshalHsLaw` can be met by
     putting `isPkgInit pbutil` into `P.entIn` and into the non-empty arm of `P.hsIn`, a workaround.)
  2. **`raftpb.HardState` has no trusted wire model.** It is not a registered `PbTypeC` (its schema is `[]`,
     `Proof/google_golang_org/protobuf/proto/PbSchema.lean`, "a type not listed here"), so no `proto` spec
     says what `pbutil.MustMarshalMessage`, `pbutil.MustUnmarshalMessage` or `proto.Clone` do on a
     `*raftpb.HardState`: `MarshalHsLaw`, `CloneHsLaw`, `WalHsOwn.unmarshal` are unprovable without a new
     registration (two axioms, as `walpb.Snapshot`'s `snapEncC_ok`/`pbSnapC_reg`).
  3. **`HardState.Reset` has no body.** raftpb's `Reset` is names-only (`Code/go_etcd_io/raft/v3/raftpb.toml`:
     `!*.Reset`), with no spec: `WalHsOwn.reset` needs a trusted model (as walpb's `Record.Reset.impl`).
  4. (Minor, worked around.) `WalUnmarshal.Ok.entry` is a round trip for **every** entry, but the entry
     encoder's trusted fact (`entryEncC_ok`) says nothing at sizes `≥ 2^63`; the instance uses stand-in bytes
     for entries of `2^48` bytes or more (`RaftModel/EntCodec.lean`), which no `Save` writes (its premise is
     `< 2^40`).
- **Evidence.** W4c U4 log (`notes/wal-fsext-w4c-plan.md`); the instance `walRaftMr`/`walRaftU` and its pure
  laws (`LinuxFs/Proof/.../wal/RaftModel/Marshal.lean`).
- **Proposed change.** (1) Add `isPkgInit pbutil` to the pres of `UnmarshalEntLaw`, `WalHsOwn.unmarshal`,
  `MarshalEntLaw`, `MarshalHsLaw`; `isPkgInit proto` to `CloneHsLaw`'s; `isPkgInit raft` (the part's
  `go_etcd_io.raft.v3`) to `IsEmptyLaw`'s. Their callers (`ReadAll`, `saveEntry`, `saveState`, `Save`, `cut`) hold
  `isPkgInit wal`, which gives the three (the WAL imports pbutil, proto and raft). (2)+(3) [user]: register
  `raftpb.HardState` in the part (`WalHsC`, `hsEnc` as in `RaftModel/Codec.lean`, a schema
  `[(1,[0]),(2,[0]),(3,[0])]`, `hsEncC_ok`, `pbHsC_reg`; Go-tested as `walpb.Snapshot`'s) and give
  `HardState.Reset` a trusted model -- or keep the three laws as hypotheses of the closed result.
- **Decision.** (1) taken (coordinator, 2026-11-14, branch `wal-u4b`): `isPkgInit pbutil` in the pres of
  `MarshalEntLaw`, `MarshalHsLaw`; `isPkgInit proto` in `CloneHsLaw`'s; `isPkgInit raft` (the part's root
  package) in `IsEmptyLaw`'s; **`isPkgInit wal`** (not pbutil) in `UnmarshalEntLaw`'s and `WalHsOwn.unmarshal`'s,
  as every spec of a `wal` function (`MustUnmarshalEntry`/`MustUnmarshalState` are `wal`'s; wal's
  initialization gives pbutil's). `WAL.saveState.specPre` (`cut`'s) gains `isPkgInit wal` in its pre (it had
  none, and its two laws now need raft's and pbutil's). The part's raft root fact gains `emptyState` (the
  main tree's conjunct, word for word), which `IsEmptyLaw`'s proof reads. (2)+(3) stay out (the user's call,
  W4c U4 task 3): `MarshalHsLaw`, `CloneHsLaw`, `WalHsOwn.unmarshal`, `WalHsOwn.reset` remain hypotheses of
  the closed result, listed in §10 of `notes/wal-fsext-plan.md` as pending the user.

## 2026-11-14: `fileutil.ReadDir.spec`/`specAbsent`, `readWALNames.spec`/`specAbsent`, `openWALFiles.spec` (internal, the part's) -- no `errors.Is` termination on their errors

- **Spec.** Their error arms give only `fmtErrorOkOrNil`/`errOk`: `errors.Is` on the error has no spec.
- **Defect.** Too weak for `validSnapshotEntries` (`specPinned`/`specAbsent`), whose errors must carry `wal.vseErrIs`
  (`ValidSnapshotEntries`' retry test `errors.Is(err, os.ErrNotExist)`, S/wal.go:639, on every error the attempt
  returns: `readWALNames`', `openWALFiles`', the decoder's, `ErrCRCMismatch`). Found in `wal-vsnap3` (W8, third
  session).
- **Evidence.** The errors are `*PathError`s of an errno (`os.errnoPathErr`, the part's `os` models: `ReadDir`'s
  every error, `os.OpenFile`'s), `fmt.Errorf("...: %w", e)` of them, and `errors.New` leaves (`ErrFileNotFound`,
  `ErrCRCMismatch`); `errors.Is` terminates on each in Go (`*PathError` has no `Is`; its `Unwrap` gives the `Errno`,
  whose `Is` compares the target with four pointer errors; `*wrapError` unwraps to its argument).
- **Change (made, `wal-vsnap4`).** `errIsTerm` (`errors.Is(e, u)` returns for every pointer target `u`) on: the
  error arms of `ReadDir.spec`/`specAbsent`, `readWALNames.spec`/`specAbsent`, `openWALFiles.spec` (read mode: write
  mode's `TryLockFile` errors are not needed), `notUeof` (the decoder's I/O errors); the wal package's error
  variables (`wal.errVar`) and `walpbInit`'s `ErrCRCMismatch` (`*errorString` leaves, proved). The `os`/`io/fs`
  package facts record `ErrNotExist` as an `*errorString` (proved from `internal/oserror`'s `errors.New`), so that
  `vseErrIs` follows from `errIsTerm`. Two new hypotheses, true of Go (as `errors.IsErrno.spec`,
  `fmt.ErrorfErrsNot.spec`): `errors.IsPathErrnoTerm.spec` (`errIsTerm` of an `os.errnoPathErr`) and
  `fmt.ErrorfErrsTerm.spec` (`fmt.ErrorfErrs.spec` passing `errIsTerm` from the error arguments to the result).
- **Decision.** Made (internal; no ghost state).

## 2026-11-14: `walInvBody` (internal, the part's) -- the crash boot's files-only fact `hfo` not derivable (W4c U3)

- **Spec.** `walInvBody` (`LinuxFs/Proof/.../wal/Inv.lean`) and what `walInv_crash` returns of the crashed tree.
- **Defect.** The crash boot (`walBootCrash`) must give the next generation `walTmpsRes J` (`0.tmp`/`1.tmp` absent or
  files), `walOthersL` (a WAL directory's non-segment entries files), `walAreaRes`'s `TmpOk` (a leftover `nm.tmp` holds
  only files, for `os.RemoveAll.specDirS`) and `tmpClTouch` (its `.touch` no directory). A crash leaves at a name what
  one of its claim's versions held (`RegionCrashed`), and only for the claims the invariant holds when the crash comes;
  the pipeline's names (while a write handle holds them), `Repair`'s lent names, `Create`'s `nm.tmp` directory and its
  contents are under claims the program holds whole, and the invariant's own WAL-directory claims record no fact about
  their past versions. So the fact is the crash boot's premise `hfo` (U3 log, second session), true of the Go code (the
  WAL creates no directory there) but dischargeable by no one.
- **Evidence.** U3 log, second session, (d); `BootFilesOnly.lean` (the crash-side lemma, proved).
- **Proposed change (decided by the coordinator, 2026-11-14).** A new framed conjunct of `walInvBody` (its own
  predicate, `walFoRes`): a list `fl` of claims held at half, and pure facts: every claim of `fl`, and every
  WAL-directory claim of `cl`, has a history holding no directory at its names (`HistNoDir`, all versions); and every
  version of an area claim of `cl` holding a directory `J` at a WAL name or at `nm.tmp` has every name of `J` covered by
  such a claim. Then `RegionCrashed (cl ++ fl) n V'.now` gives `hfo` (`regionCrashed_filesOnly`), narrowed to WAL names
  and `nm.tmp` (the `nm.broken.<t>` directories need only `SubCover`, which the boot's whole claims give). Every update
  under a claim of `fl` becomes an invariant step (`osAU`/`osAUnc` with the invariant's half: the os specs are already
  shaped for it). Condition checked: `walAreaRes` is unpacked by no client (outside the WAL's proofs only comments and
  the WAL's own specs name it; its body is exposed, not `@[no_expose]`-sealed). No client-visible ghost state: `fl` is
  inside the invariant.
- **Decision.** Adopted (internal), in progress: the design's open points are in the U3 log, third session.

## 2026-11-14: the part's WAL handle specs (`wal.Create.spec`, `WAL.ReadAll.spec`, `walOpenWF`) -- the client keeps no call permission while a WAL is open (W4c U5)

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/Create.lean` (success arm: `walOpenWF` alone, no
  `osCallPerm` back), `Open.lean` (`walOpeningF` holds the client's `½`), `WAL__ReadAll.lean` (moves it into the
  handle's `walDirH`), `WAL__Close.lean` (gives back `osCallPerm 1`); `Handle.lean:457` (`walDirH` holds `osCallPerm ½`)
  and the pipeline (`walPipeH`) the other half.
- **Defect.** While a WAL is open the handle and its pipeline hold the whole call permission, so the client can make
  no `os` call until `Close`. The tester (`examples/etcd/wal/wal.go`) calls `storeOracle` (`durable.Write`: `os`
  calls, `osCallPerm qc` with `qc > 0`) between WAL calls with its WAL open (`save`, `saveSnap`, `sync`, `opOwnSnap`,
  `restartRead`'s `Open` loop, `Boot` after `Create`), and so would etcd (its snapshotter and backend write files
  while the WAL is open). The W4c U0 audit assumed the client kept `osCallPerm ½` while a WAL is open (plan §2, the
  table's `Open` row); the two ledger entries of 2026-11-14 that moved the halves into the handle and the pipeline
  (`Create`'s, `Open`'s "the call permission counted twice") left the client none.
- **Evidence.** `member.sync`'s proof (W4c U5, second session): after `Create`/`ReadAll` nothing supplies
  `storeOracle.spec`'s `osCallPerm qc`.
- **Proposed change.** The handle and its pipeline hold a quarter each and `Create`'s success arm (and `ReadAll`'s)
  gives the client `osCallPerm ½` back (`Open` keeps taking `1`: it hands `¼` to the pipeline, `¼` in
  `walOpeningF`, `½` back); `Close` gives back the handle's and the pipeline's `½`, the client recombining to `1`.
  A resource placement (fractions only, no new ghost state); the WAL's own proofs change only where they split or
  join the permission (`openAtIndex`, `Create`'s commit, `ReadAll`, `Close`). Interim (made): the tester's member
  state (`TP/Member.lean`) holds the client's `osCallPerm qc` as a parameter, so the member operations' proofs stand
  once the WAL's arms give it back; only `Boot`/`restart` (which take it from `Create`/`ReadAll`) wait.
- **Decision.** Adopted (the coordinator's decision of 2026-11-14; made on branch `wal-u5c`, W4c U5 third
  session). As proposed, with `Open`'s fractions placed thus: `openAtIndex`'s write arm returns `osCallPerm ¼ ∗
  osCallPerm ½` (the pipeline's `pipeRes` the other quarter), `Open` puts the quarter in `walOpeningF` and
  returns the half (`walOpeningF w dir s ∗ osCallPerm ½`); `ReadAll` moves `walOpeningF`'s quarter into the
  handle's `walDirH` (no change to its spec: the client's half came from `Open`). `Create`'s success arm (and
  `renameWAL`'s two committed arms, so `renameWALUnlock`'s hypothesis too) carries `osCallPerm ½`. `Close`,
  `Close.specU` and `Close.specOpening` return the half the handle and its pipeline held (`osCallPerm ½`;
  `specOpening` takes the quarter of `walOpeningF`); the client recombines with `osCallPerm_halfJoin`
  (`Pipe.lean`). Every error arm unchanged (`Create`'s after-rename arm `Q ∗ osCallPerm ½`). The tester's
  `member.close.spec` returns `Close`'s `osCallPerm ½`.

## 2026-11-14: `decoder.Decode.spec`/`decodeRecord.spec` (internal, the part's) -- the failed-`Unmarshal` arm loses the files' streams (W4c U5, fourth session)

- **Spec.** `decPostB`'s third arm (`GoFail`, `LinuxFs/Proof/.../wal/DecDefs.lean`): `∃ k s off' c', ⌜GoFail … ∧
  stopErr …⌝ ∗ ownDecoder d IoE eof (fs.drop k) off' c' false`.
- **Defect.** The streams of the `k` files the decoder left before the frame `proto.Unmarshal` rejected are dropped
  (`decPost_cons_eof` frames them away), as the I/O arm's were before the entry above. `Close` of the handle a failed
  `ReadAll` leaves (`WAL.Close.specFailed`, this session) closes every file (`l.Close()`, `os.File.Close.spec`: the
  file's `os.ownFile`/`osFd`, in its stream `walFileS`) and puts the segments' halves back (`walInvBody_unpin`), so
  `ReadAll`'s decoder-error exit must keep every file's stream.
- **Evidence.** `decPost_cons_eof`'s third case (`DecLemmas.lean`): `HF` unused.
- **Proposed change.** The arm as the other two: `∃ k s off' c', ([∗list] F ∈ fs.take k, ∃ q, F.S q) ∗ ⌜…⌝ ∗
  ownDecoder d IoE eof (fs.drop k) off' c' false` (`decPost_fail` with `k = 0`, `decPost_cons_eof` adds one).
  Implies the old arm (its users drop the new conjunct).
- **Decision.** Adopted (internal, the agent's; the same change as the I/O arm's, already adopted).

## 2026-11-14: `ZeroToEnd.specWalTail`/`Fdatasync.specWalPend` (internal, the part's) -- the error arms lose the tail (W4c U5, fourth session)

- **Spec.** `LinuxFs/Spec/.../wal/ReadAllTailCallees.lean`: both posts' error arm is `⌜err ≠ nil⌝` (resp. `⌜e ≠
  0⌝`) alone.
- **Defect.** `ReadAll`'s two exits after these errors (S/wal.go, the `ZeroToEnd` and the fdatasync after it) leave a
  handle whose `Close` (`WAL.Close.specFailed`, stated this session) runs `w.sync()`, i.e. `fileutil.Fdatasync` of the
  tail, and closes its lock's file: it needs the tail's `os.ownFile`/`osFd` and halves, and the generation's lock
  token comes back only if the tail can be put back into `walInv`. With the tail lost, `Close.specFailed` is
  unprovable on those exits.
- **Evidence.** `ZeroToEnd.wp_specWalTail` (`ZteWalTail.lean`): `ZeroToEnd.specAu`'s error arm returns the file, the
  fd, the key and record (`growTie`), the `OsMeta` and the bytes past the offset; the proof drops them.
- **Proposed change.** (a) The error arms return the tail (`∃ o' m' bs`, file, fd, offset `o'`, the lent token, the
  halves, the record), with a law putting back a tail left in a resize window or after a failed fdatasync (none
  exists: the same gap as `Repair`'s failure arms); or (b) leave them, and `Close.specFailed`'s post may lose the
  lock token after these two exits (as `Repair.spec`'s `false` arm), which the tester's `restartRead` (it calls
  `Repair` after a `nil` `Close`) cannot meet.
- **Decision.** (a), the coordinator's (2026-11-14, W4c U5 fifth session). Made (branch `wal-u5e`): the error arm
  of `specWalTail` returns `walTailPE` (`HandlePend.lean`: file, fd, some offset, the lent token of kind
  `false` (`ZeroToEnd`'s first step made it), the halves of some `OsMeta` and bytes with `TailMetaE o0`: all the
  bytes, no mappings, at least `o0` long, the length word at `o0` zero; and the record), over the entry below on
  `ZeroToEnd.specAu`; `specWalPend`'s error arm returns its `walTailP` unchanged (`wp_tailFsyncP` already gave
  it back). `ReadAll` still drops both (the ten exits' `walReadFailedF` body is task 4). The invariant steps
  for `Close` to put such a tail back are not made yet (W4c U5 log, fifth session: the lent tail's fdatasync in
  a window with no zeros past `wr`, `TailPend`).
  And `specWalPend`'s success arm gives `walTailW … TailMetaS` (was `TailMeta`; the synced bytes are durable),
  for the put-back of the exits after it (`walInvBody_untail` takes `TailMetaS`); `ReadAll` weakens it at once
  (`walTailW_mono`). Internal, the agent's.

## 2026-11-14: `ZeroToEnd.specAu` (`fileutil`, the part's) -- the error arm says nothing of the bytes (W4c U5, fifth session)

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/client/pkg/v3/fileutil/ZeroToEndAu.lean`, the error arm: some offset,
  `OsMeta` `m'` (`o ≤ m'.size`, the mappings) and `m'.size - o` bytes `ys` from `o`, nothing of their values.
- **Defect.** `Close` of the handle `ReadAll` leaves after a failed `ZeroToEnd` (entry above, option (a)) must
  sync the tail and put it back; the tail's layout may have no F-Z (`TailPend`: a torn frame past `wr`), and the
  synced layout's `tailStop` then needs the length word at `wr` zero, which only the handle's bytes show.
- **Evidence.** `ZeroToEnd.wp_proofAu`'s four error exits: the seek's (bytes unchanged), the truncate's not
  landed (`ftUndoneH`: `xs'.map Prod.fst = xs.map Prod.fst`), the truncate's landed (no bytes past `o`), the
  growth's (`osZerosA`).
- **Proposed change.** The arm's pure part gains `ys.map Prod.fst = xs.map Prod.fst ∨ ∀ y ∈ ys, y.1 = 0`.
- **Decision.** Adopted (internal, the agent's: a proved spec, its only user `ZeroToEnd.wp_specWalTail`); made.

## 2026-11-14: `WAL.Close.specFailed` (the part's, stated W4c U5 fourth session) -- the token back whatever `Close` answers (W4c U5, fifth session)

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__CloseFailed.lean`: post `walUnlockedTok ∗
  osCallPerm ½` for every `err`, as `Close.specOpening`.
- **Defect.** With option (a) above, a failed `ReadAll` may leave its tail in a resize window (`ZeroToEnd`'s
  truncate or growth failed) or unsynced (the fdatasync after it failed); `Close`'s `w.sync()` is then the only
  step that can make it exact, and the unregistration needs the WAL's `TailIdle` (`walTailsRes`'s
  `WalTailIdle`). When that fdatasync fails, `Close` returns its error before the locks and the tail stays lent
  in its window: the token cannot come back. Unprovable as stated.
- **Evidence.** `walTailsRes_close`/`walTailsRes_closeL` (`CloseLaw.lean`, `UnregLent.lean`) take `TailIdle`;
  `WAL.Close.spec` loses the token on `sync`'s error for the same reason.
- **Proposed change.** Post `(walUnlockedTok ∗ osCallPerm ½) ∨ ⌜err ≠ nil⌝`. Its client, the tester's
  `restartRead` (`examples/etcd/wal/wal.go:195-197`), fails the read on a non-nil `Close` and calls `Repair`
  (which takes the token) only after a nil one, so it needs only the left arm on `nil`.
- **Decision.** Adopted (the agent's: the spec is stated, unproved, not in the Link; no client proved over it);
  made.

## 2026-11-14: `walOpenWFU`, `WAL.Close.specU`, `WAL.sync.specC`, `renameWALPost` arm 2 (internal, the part's) -- `Create`'s name registered only at success (design P; unit `create`)

- **Spec.** `walOpenWFU` (`Handle.lean`, sealed), `LinuxFs/Spec/.../wal/WAL__CloseU.lean`, `WAL__syncC.lean`'s
  error arm, `WAL__renameWAL.lean`'s `renameWALPost` arm 2 (so `renameWALUnlock.spec`'s too).
- **Defect.** `Create`'s cleanup renames `nm` aside, which `os.Rename.specDirAnySnc` allows only with the whole
  claim on `nm`; but `walOpenWFU` held the name registered (`walNamesFrag none`), whose registration lent a
  fraction to `nameShare` that is never given back whole (borrowers drop what they borrow): no state after
  `Close.specU` lets `Create` call the rename (W4 log, twenty-sixth and twenty-seventh sessions).
- **Evidence.** `nameShare`'s `∃ q`, `walInv_dirPath`; `Close.specU`'s proof dropping the handle's and the
  pipeline's paths.
- **Change (made).** Design P (`notes/wal-units/create.md`): the handle before naming carries the pending
  registration (`walDirH`'s new names-fragment parameter `nf := some dir`) and its two paths to `dir` pinned at
  `Create`'s spine-law roots and fraction (`walOpenWFU P Mr w dir Rp qp`; `walDirH`'s naming fact a function of
  the path's roots and fraction, `walPipeH`'s new pin `pp`; all defaulted, so every other handle is unchanged).
  `Close.specU` returns `walUnlockedTokX` (the free token less its names fragment), `walNamesFrag (some dir)`
  and the two pinned paths (error arm: `walLockedTok ∗ walNamesFrag (some dir)`); `sync.specC`'s error arm
  returns the handle's names fragment `nf` too; `renameWALPost` arm 2 returns the pinned pending handle
  (`∃ x qd, ⌜dq = own qd⌝ ∗ UH x ∗ walOpenWFU P Mr w' dir R qd`). `Create` registers the name at its success
  exit, after the parent's close (`walInv_named`, `walInv_register`, `walOpenWFU_seal`).
- **Decision.** Made (internal: no client spec moves; `Create.spec` unchanged).
## 2026-11-14: `member.save.spec` (the tester's, W4c U5) -- the post drops the handle's written length, which `sync` takes (W4c U5, ops)

- **Spec.** `LinuxFs/Spec/github_com/mit_pdos/etcd_grove/examples/etcd/wal/member__save.lean` (and `MemberRep`'s
  `memSaveRes`/`memSavePost`): the true arm gives the handle, `tMemOk`/`tMemHs` of the new WAL state `d'` and
  the candidate's synced mark, not `walLenLb w dir |d'.H|`.
- **Defect.** `member.sync.spec` and `WAL.Sync.spec` take `walLenLb w dir |d.H|` of the current state, so no
  member operation after a `save` can call `sync` (`opRecvSnap`'s last call; `step`'s `sync`).
- **Evidence.** `WAL.Save.spec`'s success arm returns `walLenLb w dir (|d.H| + 1)` (`Hlen1` in
  `member.save.wp_proof`), which the proof dropped; the empty save keeps `d`, for which no length was in the
  precondition.
- **Proposed change.** The precondition (and `memSaveRes`) gains `walLenLb w dir |d.H|`, the true arm (and
  `memSavePost`) `walLenLb w dir |d'.H|`. Its provider at a restart or `Create` is the open handle's
  (`Open`/`ReadAll`, `Create`): an obligation of `restart`/`Boot`.
- **Decision.** Adopted (internal, the agent's: a strengthening of a proved spec of our own example, its only
  clients `opTerm`/`opCommit`/`opEntries`/`opResend`/`opRecvSnap`, all re-proved); made.

## 2026-11-14: `tOpWf` and `member.save.spec` (the tester's, W4c U5) -- a save's hard-state term unbounded, so a restart cannot re-establish the member's fields (W4c U5, restart)

- **Spec.** `LinuxFs/Proof/github_com/mit_pdos/etcd_grove/examples/etcd/wal/Defs.lean`'s `tOpWf` (a save's entries
  `tEntWf`, a snapshot's index and term below `2^63`; nothing on a save's hard state) and
  `TS/member__save.lean` (premises `tMemOk`, `tMemHs`, the entries' `tEntWf`, the sizes).
- **Defect.** After a restart the member's term is the read hard state's (`resume`), and `memLive` (`MemberInv`,
  the form the operations take) asks it below `2^63` (`tMemFields`); the read's hard state is the history's last
  save's, whose term nothing bounds, so `restart` could not give `memLive`.
- **Evidence.** `notes/wal-units/ops.md`, "For `restart`'s author"; `tMemFields_read` (`RestartLive.lean`) needs
  the bound (`tLastHS_term`).
- **Proposed change.** `tOpWf` gains a third clause, `o.snap = false → uint.nat o.hs.term' < 2 ^ 63`;
  `member.save.spec` the premise `uint.nat h.term' < 2 ^ 63`; its callers supply it: `opEntries` (its `t <
  2^63`), `opRecvSnap` (`memLive`'s `tMemFields`), and new premises `uint.nat t < 2 ^ 63` of `opTerm`/`opCommit`
  and `tMemFields t M` of `opResend` (all three implied by `memLive`, the form `step` will take).
- **Decision.** Adopted (internal: the tester's own definitions and specs, recommended by the ops agent and
  delegated to the restart path by the coordinator); made, every client re-proved.

## 2026-11-15: `WAL.cleanupWAL.spec` (new, internal, the part's) and `wal.Create.wp_proof`'s callees (unit `create`, session 3)

- **Spec.** `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__cleanupWAL.lean` (new); the binders of
  `wal.Create.wp_proof` (`LinuxFs/Proof/.../wal/Create.lean`).
- **Defect.** `Create`'s error exits after its commit run the deferred `cleanupWAL`, which had no spec.
- **Evidence.** S/wal.go `cleanupWAL` (the fork's fix: it returns its error); `Create`'s deferred closure.
- **Change (made).** `cleanupWAL.spec` over the handle before naming (`walOpenWFU`), with a caller law
  (`cleanupLaw`) for the rename (`os.Rename.specDirAnySnc`'s precondition at the timestamp, and a continuation
  from its post, both with `notCrashed`); three outcomes (sync failed; `Close` returned an error; the law's
  `Fin err`). Proved over `Close.specU`, `time.Now`, `time.Time.Format.specBroken`, `fmt.SprintfBroken.spec`,
  `os.Rename.specDirAnySnc`, zap. `wal.Create.wp_proof` takes `cleanupWAL.spec` and `fmt.ErrorfAny.spec` (both
  proved; in the Link `wal.wp_Create` now reaches the pending hypotheses `h_fmt_SprintfBroken` and
  `h_time_Time_FormatBroken`). `Create.spec` unchanged.
- **Decision.** Made (internal). The law's proof (`create_cleanupLaw`, `sorry`) is blocked on two invariant
  changes (a pin for the rename's area claim; the moved-aside step with the pending WAL known unnamed):
  `notes/wal-units/create.md`, session 3; left to the coordinator.

## Proposed by specgap (2026-11-15; unit `specgap`, `notes/wal-units/specgap.md`; nothing made)

Draft entries, in priority order, from comparing the part's `fsExt` WAL specs with what etcd's server needs
(SpecPlan's storage and boot specs, `examples/specreq/etcdserverboot/`, the Go at `0b50f0426`). Each waits for the
coordinator, and those marked [user] for the user. `Sp/` = `LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/`,
`S/` = `LinuxFs/Proof/go_etcd_io/etcd/server/v3/storage/wal/`, `SP/` = `SpecPlan/Spec/go_etcd_io/etcd/server/v3/`,
`RI` = `notes/wal-crash-handoff/restart-wal-interface.md`; Go paths are in the fork's server module.

## 2026-11-15: the server's storage specs (`SP/storage/storage__{Save,SaveSnap,Sync,Release,Close}.lean`) and etcd's `lg.Panic` on WAL errors -- `diskOk` cannot refute an `fsExt` error arm (P1)

- **Spec.** `SP/storage/storage__*.lean` (`RET #GoInterface.nil` under `⌜diskOk⌝`); the part's `wal.Create.spec`,
  `WAL.{Save,SaveSnapshot,Close,ReleaseLockTo}.spec` (honest error arms).
- **Defect.** SpecPlan too strong over `fsExt`: every system call may fail with any errno (`GooseLang/Ext/Fs/Impl.lean`,
  "Environmental failure"), so the WAL's error arms are reachable and a pure premise `⌜diskOk⌝` refutes none of them.
  Where the server `Fatal`s (raft loop `etcdserver/raft.go:257,264,279`; `openWALFromSnapshot`) honest arms are
  enough. Where it `lg.Panic`s, a no-panic theorem is false in the model: `bootstrapNewWAL`'s `Create`
  (`bootstrap.go:719`), `snapshot()`'s `SaveSnap`/`Release` (`server.go:2147,2151`), `applySnapshot`'s `Release`
  (`:1111`), `onStop`'s `Close` (`raft.go:441`), and `Reopen` (`storage/wal/wal.go:284`).
- **Evidence.** The Go sites above; `notes/wal-fsext-plan.md` §5 Q6 ("the server keeps `walSaveOk` as its own premise
  at C6"), which no Iris proof can use against an error the spec returns.
- **Proposed change.** [user] One of: (a) a failure ledger in `fsExt` (a ghost flag set by any failing call; the
  adequacy theorem conditioned on it staying unset), a trusted change; (b) fork changes `lg.Panic` → `lg.Fatal` at the
  five sites; (c) a closed theorem that exempts a panic after an I/O error. Then SpecPlan's storage specs get error
  arms (handle lost) and `diskOk` keeps only what (a) makes checkable.
- **Decision.** Proposed.

## 2026-11-15: the part's `WAL.{Save,SaveSnapshot,ReleaseLockTo,Sync}.spec` -- an exclusive handle, but the server calls them concurrently under a read lock (P2)

- **Spec.** `Sp/WAL__{Save,SaveSnapshot,ReleaseLockTo,Sync}.lean` (each takes `walOpenWF P Mr w dir`, exclusive);
  `SP/storage/Api.lean` (`isStorage` persistent, `storageOpen` fractional).
- **Defect.** Too weak for the server. `storage`'s methods take `st.mux.RLock` (`storage/storage.go`). The raft loop
  (`Save`, `SaveSnap`, `Sync`) and the apply thread (`snapshot()`'s `SaveSnap`/`Release`, `applySnapshot`'s
  `Release`) call them concurrently, and the WAL serializes them with `w.mu`. No client can thread an exclusive
  handle through read locks. `WAL.Sync` takes no lock at all (`wal.go:994`), and races with `ReleaseLockTo`'s write
  of `w.locks` (`wal.go:1039`), which `sync()`'s `tail()` reads: a candidate Go data race (specgap §3.1).
- **Evidence.** `etcdserver/raft.go:257-279`, `server.go:1111,2147-2151`, `server.go:990-1002` (the apply thread
  snapshots after `raftAdvancedC`, while the raft loop moves on to the next `Ready`).
- **Proposed change.** A shared-handle layer: `walOpenS w dir q` (fractional), with the handle in `w.mu`'s invariant.
  `Save`/`SaveSnapshot`/`ReleaseLockTo` take a fraction (their AUs already commit right after `w.mu.Lock()`), and
  `Close` takes all. For `Sync`: a fork fix (`Sync` takes `w.mu`) [user: the fork], after a `-race` test; or
  `storage.Sync` takes the write lock (also a Go change).
- **Decision.** Proposed.

## 2026-11-15: `walAreaOk`/`walAreaRes`/`AreaSlot`/`walBoot0`/`walBootCrash` (the part's) -- the area's slots and root do not fit etcd's member directory (P3)

- **Spec.** `S/Inv.lean:518` (`AreaSlot`: every `walNameOk` name and `nm.<sfx>`), `S/CreateDefs.lean:146`
  (`walAreaRes`), `S/Boot0.lean:89` (`hr`: the area a root; `hslots`), `S/BootCrash.lean:395` (`bootWals`),
  `DirsRoots`.
- **Defect.** Too strong for the server (W4c U1 mismatches 1 and 4):
  - `snap` is a slot, so `member/snap` (created by `bootstrapSnapshot`'s `TouchDirAll`, `bootstrap.go:211`, before
    the WAL) breaks `hslots`; `walBootCrash` would take it for a WAL; and the invariant holds half the area's claim
    on it.
  - The area must be an existing root, yet the first start creates `member/` (`bootstrap.go:68`) and probes
    `DataDir` above it (`:64`).
  - Durable directories must be roots, so `member/snap` cannot be durable.
  - `IsDirWriteable(WALDir)` (`:85`) writes `member/wal/.touch`, whose claim the invariant owns (`walOthersL`).
- **Evidence.** The definitions above; `GooseLang/Ext/AbsDisk/Paths.lean:34` (`walNameOk`); `notes/wal-fsext-w4c-plan.md`
  U1 log, mismatches 1 and 4; U3 log, premise 3.
- **Proposed change.** `AreaSlot` and `walAreaRes` take the WAL's name `nm` (slots `nm`, `nm.<sfx>`); every other
  name of the area goes to the client at boot. Allow a durable directory below a root through spine claims (or make
  the data directory the root, the area below it). Add a law lending a WAL directory's `.touch` to a client probe.
  World premises of the server's closed theorem: the data directory exists, clean and absolute; `DedicatedWALDir = ""`.
- **Decision.** Proposed (statement changes to the WAL's client vocabulary: the coordinator's; the boot premises: the
  user's at C6's closed theorem).

## 2026-11-15: the part's `wal.{Exist,ValidSnapshotEntries,Open,OpenForRead,Repair}.spec` -- `osCallPerm 1` with no directory operation (P4)

- **Spec.** `Sp/{Exist,ValidSnapshotEntries,Open,OpenForRead,Repair}.lean` (each takes `osCallPerm 1`).
- **Defect.** Too strong for the server. Once bbolt runs over `fsExt`, the backend's commit goroutine holds a share
  of the permission from `bootstrapBackend` on, and the server calls VSE (`recoverSnapshot`, inside
  `bootstrapBackend`), `Open`, `Repair` and `Create` after the backend is open. Only `Create` does a directory
  operation (a rename, `mkdir`, `RemoveAll`).
- **Evidence.** `bootstrap.go:77-89, 451, 675, 689, 717`; `LinuxFs/Spec/os/{Rename,Mkdir,RemoveAll}.lean` (the
  operations that need `osCallPerm 1`).
- **Proposed change.** The five take `osCallPerm q` for any `q` (`Open`: a third or a quarter each to the pipeline
  and the handle, the rest back). `Create` keeps `1`: the server must make the backend quiescent at
  `bootstrapNewWAL`, by a backend-side protocol returning its share, or by a fork reordering [user].
- **Decision.** Proposed.

## 2026-11-15: the part's `WAL.Save.spec`/`WAL.SaveSnapshot.spec` (through `walEntsIn`, `walSnapAt`, `Mr`) -- canonical contents only; raft's entries and the restarted server's conf state are not canonical (P5)

- **Spec.** `Sp/WAL__Save.lean` (`walEntsIn P`, `Mr.encEntry`), `Sp/WAL__SaveSnapshot.lean` (`walSnapAt Mr sp md cs`:
  bytes `= Mr.encSnap md`), U4's instance `S/RaftModel/{Codec,Pb}.lean` (`walCsCanon`: `AutoLeave` set).
- **Defect.** Too strong for the server:
  - Entries: already recorded by U4b (`notes/wal-fsext-w4c-plan.md`, U4 b log, task 4). Raft's entries keep the
    proposal's presence.
  - New here, the conf state: after a restart `ep.confState` is `buildConfStateFromV3store`'s
    `ConfState{Voters, Learners}`, with `AutoLeave` nil (`bootstrap.go:145`, `server.go:804`). The apply thread's
    first `snapshot()` before any conf change saves it (`CreateSnapshot(…, ep.confState, …)`, `storage.SaveSnap`
    → `walpb.Snapshot{ConfState: …}`). Its bytes are not `walCsCanon`'s, so `walSnapAt` fails.
- **Evidence.** The Go above; `walSnapCanon`/`walCsCanon` (`S/RaftModel/Codec.lean:42`).
- **Proposed change.** [user: the representation] `Mr.encEntry`/`Mr.encSnap` (or `P.entIn` and `walSnapAt`) over
  wire contents (`EntryC`, `WalSnapC`), the history keeping only what readers decode (the index and term for
  snapshots). Narrow alternative for the conf state: a fork fix setting `AutoLeave` in `buildConfStateFromV3store`.
- **Decision.** Proposed.

## 2026-11-15: the part's `wal.Create.spec` (with `wal.Exist.spec`) -- `Exist`'s `false` does not give `Create`'s `walAbsent` (P6)

- **Spec.** `Sp/Create.lean` (AU from `walAbsent dir`), `Sp/Exist.lean` (`b = false → ExistFalseOk o`: none, or fresh
  and unnamed).
- **Defect.** Too weak, composed: `bootstrap` calls `Create` exactly when `Exist` returned `false`
  (`bootstrap.go:77` → `bootstrapNewWAL`). A fresh unnamed WAL survives a crash (`walCrash` keeps `named = false`
  images), so `ExistFalseOk`'s second case cannot be excluded at a boot, and `Create`'s AU cannot be fired.
- **Evidence.** `GooseLang/Ext/AbsDisk/Impl.lean:223` (`walCrash`); the two specs.
- **Proposed change.** `Create`'s AU starts from `walDirIs dir o ∗ ⌜ExistFalseOk o⌝` (an existing fresh WAL at `dir`
  makes `Create`'s own `Exist` check return `ErrExist`, uncommitted; a moved-aside one is replaced). Alternatively,
  `Exist`'s `false` gives `o = none` once the ENOENT model fix lands and the moved-aside state is in the invariant
  (the `create` unit's cleanup design).
- **Decision.** Proposed.

## 2026-11-15: the part's `WAL.Close.specFailed` with `wal.Repair.spec` -- `openWALFromSnapshot` ignores `Close`'s error, then needs the token (P7)

- **Spec.** `Sp/WAL__CloseFailed.lean` (`(walUnlockedTok ∗ osCallPerm ½) ∨ ⌜err ≠ nil⌝`), `Sp/Repair.lean` (takes the
  token).
- **Defect.** The server's restart cannot be proved on this path: after a failed `ReadAll` it calls `w.Close()`,
  ignores the error, and calls `wal.Repair` (`bootstrap.go:683-689`). On `err ≠ nil` the token is lost. In Go,
  `Close` returns before unlocking (`wal.go:1053-1066`) and `Repair`'s blocking `LockFile` hangs: a hang, which
  only a lock model could show.
- **Evidence.** The Go above; ledger 2026-11-14, "`WAL.Close.specFailed` … the token back whatever `Close` answers".
- **Proposed change.** [user] Either the lock model (Q1), with `Repair` not needing the token; or a fork fix:
  `openWALFromSnapshot` `Fatal`s on `Close`'s error (specgap §3.2, to report).
- **Decision.** Proposed.

## 2026-11-15: the server's purge (`SP/etcdserver/EtcdServer__purgeFile.lean`) and `storage.MinimalEtcdVersion` -- no `fsExt` statement without locks (P8)

- **Spec.** `SP/etcdserver/EtcdServer__purgeFile.lean`, `SP/storage/storage__MinimalEtcdVersion.lean`; the part's
  `WAL.ReleaseLockTo.spec` (`unl` bookkeeping).
- **Defect.** `purgeFile` (`fileutil.PurgeFileWithDoneNotify`, `server.go:608`) deletes the oldest unlocked
  segments. `fsExt` has no lock state, so neither the purge nor `ReleaseLockTo`'s `unl` has content (`RI` gate 8).
  `Reopen` (`MinimalEtcdVersion`) releases every lock while the purge runs (suspected window, specgap §3.3).
- **Proposed change.** [user, `notes/wal-fsext-plan.md` §5 Q1] The lock model. Until then C6 states the purge as a
  hypothesis or drops it from the closed theorem.
- **Decision.** Proposed.

## 2026-11-15: the part's `WAL.ReleaseLockTo.spec` -- the post does not exclude an error, and the server panics on one (P9)

- **Spec.** `Sp/WAL__ReleaseLockTo.lean` (post `walOpenWF ∗ ∃ d, Q d` for every `err`).
- **Defect.** Too weak: `storage.Release`'s callers `lg.Panic` on any error (`server.go:1111,2151`). The only error
  is `parseWALName` rejecting a lock's file name, which the invariant rules out (every lock is a segment at a
  `walNameStr` name).
- **Proposed change.** Post `⌜err = GoInterface.nil⌝ ∗ walOpenWF ∗ ∃ d, Q d` (the proof's error exit refuted by
  `WalDirClaim`).
- **Decision.** Proposed (internal strengthening; no client yet).

## 2026-11-15: the part's `WAL.ReadAll.spec` -- the hard state and the entries come back read-only, and `ForceNewCluster` mutates them (P10)

- **Spec.** `Sp/WAL__ReadAll.lean` (`P.hsIn hp σ.hs`, `sl ↦*□ esL`).
- **Defect.** Too weak for `bootstrapWALFromSnapshot`'s `ForceNewCluster` path: `bwal.st.Commit = …`
  (`bootstrap.go:640,787`), and `append(wal.ents, ents...)` (`:781`) may write into the slice's capacity. `ReadAll`'s
  `state` is a fresh unmarshalled object (`w.state` is a clone, `wal.go:649`), so the client may own it.
- **Proposed change.** The success arm gives `HsO hp σ.hs` (owned; `WalHsOwn.freeze` turns it into `P.hsIn`) and the
  slice's ownership with its capacity.
- **Decision.** Proposed (low priority: `ForceNewCluster` only).

## 2026-11-15: `SP/storage/wal/Api.lean` (`Wal.Recs`, `walRecs`, `walWriting`, `walCreating`, `walPurgeRight`) and `SP/storage/storage__Close.lean` -- the trusted record model against the proved WAL (P11)

- **Spec.** SpecPlan's WAL vocabulary and its crash laws (`walRecs_crash`, `walWriting_crash`, `walCreating_crash`);
  `storage.Close.spec` (returns `walPurgeRight`).
- **Defect.** The model is trusted, yet the WAL is now proved. Its σ-level `Recs` updated by `save` is not
  compositional for the real read (`RI` §2: `walKeep` uses the history's final commit). `walWriting` and
  `walCreating` are two-step shapes that `fsExt`'s single commit replaces. `Close` returning the purge right is
  stronger than any user needs, and `fsExt` consumes it.
- **Proposed change.** `walRecs wd R := ∃ d, walDiskAt wd d ∗ ⌜view d = R⌝`, `walWriting` a mark below `|H|`, and
  `walCreating md := walDiskAt wd (walDurFresh md)` (`named = false`). The crash laws become lemmas: `walImg` with
  the invariant "every op past the mark is a commit-only `Save` or the write in flight" gives `Recs.crashed` and
  `crashedMid`. `storage.Close` consumes `walPurgeRight`. Coordinated with P1 (error arms).
- **Decision.** Proposed.

## 2026-11-15: `SP/storage/storage__Save.lean`, `storage__SaveSnap.lean` -- missing the WAL's premises (P12)

- **Spec.** As named, against `Sp/WAL__Save.lean`, `WAL__SaveSnapshot.lean`.
- **Defect.** SpecPlan too weak in its premises: the WAL needs every entry index `< 2^64-1`, every encoding
  `< 2^40`, the snapshot's index `< 2^64-1`, and its conf state set unless the index is 0. Raft's room fact and
  proposal limits must supply them, and a received snapshot's index has no bound yet (`RI` gate 5).
- **Proposed change.** Add them as premises of `storage.Save`/`SaveSnap`, discharged in `raftNode.start` from raft's
  invariants.
- **Decision.** Proposed.

## 2026-11-15: the part's WAL -- no specs of `WAL.LatestSnapshotEntry`, `WAL.Reopen`, `wal.MinimalEtcdVersion` (P13)

- **Spec.** None yet; `SP/storage/storage__MinimalEtcdVersion.lean` is the user.
- **Defect.** `storage.MinimalEtcdVersion` (downgrade, `schema.UnsafeMigrate`) calls them. `LatestSnapshotEntry`
  calls `ValidSnapshotEntries`, whose spec takes `walUnlockedTok`, which the open handle holds.
- **Proposed change.** A VSE spec over an open handle (the handle pins the segments), then the three. Low priority.
- **Decision.** Proposed.
## 2026-11-15: `os.File.WriteAt.specExt` (lean's chunked `WriteAt`) -- its post's `OsMeta` is false under the WAL track's page cache known zero (`OsMeta.cz`) (the `lean`/`wal-int` merge, branch `wal-lean`)

- **Spec.** `Spec/os/File__WriteAt.lean`'s `specExt` (lean `6342dfeb5d`, for the bbolt port): the post's
  `osMeta d.ino 1 (pwPost m off a j)`.
- **Defect.** `wal-int`'s change to the per-byte extension's program logic (P1 of
  `notes/axiom-review/eof-page.md`, pending the user's review: the page cache known zero `OsMeta.cz`, raised by a
  `pwrite` that lands all its data, `pwCz`) makes the `OsMeta` a chunked write
  leaves remember the last chunk that landed whole: after a first chunk landed whole and a later one short,
  the ghost `cz` is the first chunk's raise, not `pwPost`'s (`pwCz m off a j`, no raise unless the whole write
  landed). Lean's `specExt` was proved over the base semantics, without `cz`.
- **Evidence.** `Proof/os/WriteChunks.lean`'s `pwPost_chunk` leaves the goals
  `(pwPost (pwPost m off a j) (off + nn) cs k).cz = (pwPost m off (nn + cs) (max j (nn + k))).cz` (false when
  `j = a < nn + cs` and the first write raised `cz`) and the same for `rz`; the WAL track met the same in its own
  chunked spec and states it with `os.pwPostE m off A j E` (`Spec/os/WriteLong.lean`, `specLong`: `cz :=
  pwCz m off E E`, `E` the last whole chunk's end).
- **Proposed change.** `specExt`'s post as `specLong`'s: `∃ E, E ≤ j ∧ (j = a → E = a) ∧ ...` and
  `osMeta d.ino 1 (os.pwPostE m off.toNat a j E)` (and `rz` likewise, to check); `WriteChunks`' chunk lemma
  as `WriteLongStep.pwPostE_step` over `pwrite` anywhere; the bbolt port's six users of `specExt`
  (`Proof/go_etcd_io/bbolt/{Tx__write,Tx__write_ext,Commit/WriteRun,Commit/PwMeta,Commit/WriteExtRun,
  Commit/MetaBytes}.lean`) re-proved over `pwPostE`. Meanwhile `specExt`'s proof is split to
  `Proof/os/File__WriteAtExt.lean` (it does not build) so that the WAL does not wait on it.
- **Decision.** Restated as specLong's post; coordinator, 2026-11-15. Done on `wal-lean`: `specExt`'s post is
  `∃ j a E ys, ... E ≤ j ∧ (j = a → E = a) ∧ ...` with `osMeta d.ino 1 (os.pwPostE m off a j E)` (`rz` needed
  nothing: `pwPost` keeps it); `WriteChunks.pwPost_chunk` (false) is gone, replaced by
  `File__WriteAtExt.pwPostE_chunk` (with `pwCzE_stepG`, `pwCzE_step` for a write anywhere); the bbolt
  port's users (`Tx__write`, `Commit/WriteExtRun`, `Commit/PwMeta`'s `pwPostE_inside`) take the `E`; the
  others (`Tx__write_ext`, `Commit/WriteRun`, `Commit/MetaBytes`) needed nothing.

## 2026-11-15: `SP/storage/storage__MinimalEtcdVersion.lean` -- no panic under `diskOk`, false while the purge runs

- **Spec.** `storage.MinimalEtcdVersion.spec` (SpecPlan): returns without panicking under `diskOk`.
- **Defect.** `MinimalEtcdVersion` reopens the WAL (`w.Reopen`), releasing every segment lock, while the server's
  purge (`fileutil.PurgeFileWithDoneNotify`, `--max-wals`) may delete or lock segments the reopen needs; the
  reopen then panics.
- **Evidence.** `issues/etcd-storage-downgrade-reopen-purge-panic.md` (test reproduces the panic 5/5 at upstream
  main `260e4e0457aa`, 3/3 at the fork `3df9b265f`).
- **Proposed change.** Either the spec takes "no purge runs" (a premise the server's downgrade path would have
  to establish), or the fork reads the entries through `wal.OpenForRead` instead of reopening (the issue's
  proposed fix, untested), after which the spec stands.
- **Decision.** Proposed (with specgap's P8, the lock model, and P13).

## 2026-11-15: `LinuxFs/Spec/.../examples/etcd/wal/restartRead.lean`, `member__restart.lean` -- `m` not known non-nil

- **Spec.** `restartRead.spec`, `member.restart.spec` (the WAL tester).
- **Defect.** Unprovable: `restartRead` tests `m != nil`, and the field points-tos `m.[member, f] ↦ _` do not
  give `m ≠ null`.
- **Evidence.** `restartRead.wp_proof` (branch `wal-c-tester2`) needs it at the `if m != nil`.
- **Proposed change.** Premise `m ≠ null` on both (every caller allocated `m`: `Boot`'s `&member{...}`).
- **Decision.** Made (branch `wal-c-tester2`, `notes/wal-units/tester.md`, ninth session).
## 2026-11-15: the WAL invariant for `Create`'s cleanup (unit `create`, session 4; the coordinator's decisions)

- **Spec.** `LinuxFs/Proof/.../wal/Inv.lean` (`walNamesRes` takes `s`, the pending WAL unnamed; `WalsAt`
  weakened; `CreatingOk`'s `CreatingNew` guarded by `dir ≠ cleanKey`), `Ghost.lean` (`walCreatingAuth`'s
  cleanup pin, `walCreating` carrying `dir ≠ cleanKey`, `walCleanPin`), `CreateDefs.lean`/`CreateArea.lean`
  (`walAreaRes`/`AreaOk` exempt `BrokenSlot` names); the internal step lemmas `walInvBody_named`/`walInv_named`,
  `walInvBody_namedBy`/`walInv_namedBy` (take and return `walNamesFrag none`), `walInvBody_register`/
  `walInv_register` (premise `∃ J, hn.cur !! nm = some (.dir J)`), `walInvBody_mint`/`walInv_mint`
  (`dir ≠ cleanKey`), the area steps' `hT` (against `walUnlockedTokX`).
- **Defect.** `create_cleanupLaw` could not be proved: the rename's update could not find the invariant's half
  of its area claim (no pin), and a rename that took effect broke `WalsAt`, `walAreaRes`'s `SubCover` and, with
  the WAL possibly named, `CrashTo`.
- **Evidence.** `notes/wal-units/create.md`, sessions 3 and 4.
- **Change (made).** As listed; `Create` registers before it names. No client-facing spec changed.
- **Decision.** The coordinator's (decisions 1 and 2 of session 3); made, every importer rebuilt, both `sorry`s
  proved.

## 2026-11-15: the conf-state half of "canonical contents only (P5)" above -- withdrawn: the restarted server's `ep.confState` has `AutoLeave` set

- **Spec.** The entry above (`WAL.SaveSnapshot.spec`'s `walSnapAt`/`walCsCanon`), and the SpecPlan's
  `confStateFull` for `ep.confState` (`ApiApply.lean`'s `applyThread`, `raftNode__ApplyConfChange`,
  `EtcdServer__createMergedSnapshotMessage`, `EtcdServer__snapshot`).
- **Defect.** None: the reported one does not exist. `buildConfStateFromV3store`'s `ConfState` (`AutoLeave` nil)
  reaches the apply thread only through the `MemoryStorage`: `bwal.MemoryStorage()` → `ApplySnapshot`
  (`EnsureSnapshot`, then `proto.Clone`), and `run`'s `ep.confState` is `raftStorage.Snapshot()`'s
  (`EnsureSnapshot` again, a clone). `CreateSnapshot` clones it, so `SaveSnap` hands the WAL a full conf state.
- **Evidence.** `bootstrap.go:107-115, 571, 741-753`; raft `storage.go:119-126, 208-214, 218-237, 243-262`;
  `server.go:755, 803-809, 1175, 2053, 2132`. Measured against the pinned raft (`565c2bd`): bootstrap's `cs`
  has `AutoLeave` nil, `MemoryStorage.Snapshot()`'s and `CreateSnapshot`'s have it set
  (`notes/wal-units/autoleave.md`).
- **Proposed change.** None to the specs. P5 stays for entries only. The user's decision of 2026-11-15
  (generalize, do not insist on `AutoLeave`) was taken on the false reading: reopened as options in
  `notes/wal-units/autoleave.md` (recommended: keep the specs).
- **Decision.** Proposed (unit `autoleave`).

## 2026-11-15: `applyInit_ep.spec` (`SpecPlan/.../etcdserver/ApiApply.lean:724`) -- `ep.confState` from nowhere

- **Spec.** `applyInit_ep.spec`: `applyInit s γ p c ∗ ep's five fields ↦ … ∗ ep.confState ↦ cs ⊢ |==> applyThread s γ ep p`.
- **Defect.** Unprovable: `applyThread`'s realization holds `ep.confState` as a `RaftPb.confStateFull` listing the
  configuration at the consistent index (`confAt γ.raft ci m`), but `cs` is arbitrary and nothing is given about
  it. `run` has the `MemoryStorage` snapshot's `snapshotPts` (step 1) and drops it (step 5).
- **Evidence.** `ApiApply.lean:51, 97, 724-732`; `EtcdServer__run.lean` steps 1 and 5; Go `server.go:755, 803-809`.
  That the snapshot's conf state lists the configuration at `c` is bootstrap's doing (rebuilt from the backend,
  at `c`; `bootstrap.go:107-115`), which no SpecPlan statement carries to `run`.
- **Proposed change.** `applyInit_ep` also takes the conf state's holding, `RaftPb.confStateFull cs dq csm`
  (from `MemoryStorage.Snapshot`'s `snapshotPts` by `snapshotPts_unfold`), and a tie of `csm` to the configuration
  at `c`: either `applyInit` gains the membership (`applyInit s γ p c m`, with `⌜csm.Is m⌝` here; `start`'s
  `srvRunTok_intro` and `NewServer` supply `m` from bootstrap), or `applyInit` holds the `MemoryStorage`
  snapshot's model and the law takes `snapshotPts` itself. For batch 2d/2e's owners.
- **Decision.** Proposed (unit `autoleave`, found while answering where `ep.confState` comes from).
## 2026-11-15: error-free WAL specs under `NoIoErr` (unit `noioerr`) -- three obstacles

- **Spec.** The planned `WAL.SaveSnapshot`/`ReleaseLockTo`/`Close`/`Create` `.specNoErr` variants (none
  stated yet); `encoder.flush.specP`, `encoder.encode.specG`; `os.File.Write.wp_empty`.
- **Defect.** (1) `flush.specP`'s error arm is `B out pend` for any `pend`: with nothing pending (no write
  made, Go's `PageWriter.flush` returns `0, nil`) the spec still allows an error, so an error-free `sync`
  cannot be derived from it; `encode.specG`'s error arm likewise allows `b = []`. (2) An empty
  `(*os.File).Write`'s errno is arbitrary with no `fsExt` step (trusted model), which `NoIoErr` cannot
  exclude. (3) `ReleaseLockTo`'s only error is `parseWALName` on a lock's name, which the handle does not
  record as a WAL name: not an I/O error.
- **Evidence.** `notes/wal-units/noioerr.md`, "What is left".
- **Proposed change.** (1) Add "`pend = [] → err = nil`" to `flush.specP` (and "nothing written → `nil`" to
  `encode.specG`), proved from the page writer. (2) For the user (trusted model). (3) A handle fact: each
  lock's name is `walName seq idx`.
- **Decision.** Proposed.
- **Resolved (2026-11-15, unit `noioerr`, second session, `wal-c-noioerr2`).** (1) and (2) together, without
  changing a statement: new specs over a writer called only with bytes (`io.writerStreamPNE`;
  `PageWriter.flush/Flush/Write.specNE`, `encoder.flush.specPNE`, `write.specNE`, `encode.specGNE`,
  `saveCrc.specNE`), the old ones their instances. The page writer never writes an empty slice (Go:
  pagewriter.go:107-111, 86-88), so the trusted empty-`Write` branch is never reached on the WAL's paths: (2)
  needs no model change. (3) open (after `wal-c-locks`, which rewrites `walLockH`).

## 2026-11-15: `wal.Create.spec` (`LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/Create.lean`) -- the update from `walAbsent` only

- **Spec.** `Create(lg, dir, md)`: `AU <{ walAbsent dir }> … <{ walDiskAt dir (walDurFresh md), COMM Q }>`.
- **Defect.** Too strong a precondition for its clients: after `Exist` answers `false`, the state is
  `ExistFalseOk` (none, or a fresh unnamed WAL), and a generation may start with a fresh unnamed WAL (the
  trusted `walCrash` keeps `named = false`; `Create` failed after its rename, `cleanupWAL`'s move aside not
  fsynced). The tester's `Boot` then calls `Create` and cannot give `walAbsent` (the tenth session's B3, whose
  premise "a crash maps an unnamed WAL to absent" is false).
- **Evidence.** `LinuxFs/GooseLang/Ext/AbsDisk/Impl.lean:230-236` (`walCrash`); `Exist.lean`'s `ExistFalseOk`;
  `examples/etcd/wal/wal.go` `Boot`; S/wal.go `Create` (its `Exist` check before any effect, `renameWAL`'s
  `RemoveAll`).
- **Proposed change.** The update from `∃∃ o, walDirIs dir o ∗ ⌜wal.ExistFalseOk o⌝` (`wal.Create.specFresh`,
  stated as a hypothesis in `CreateFresh.lean`, taken by `Boot.wp_proof`); `Create.spec` is its `o = none` case.
  Proved by the WAL layer (the creating update generalized; the invariant lets the commit replace an unnamed,
  empty WAL whose directory is not at its name). Alternatives in `notes/wal-units/tester.md`, eleventh session.
- **Decision.** Proposed (unit `tester`); until then a hypothesis of `Boot`.

## 2026-11-15: `wal.Create.spec` generalized (`LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/Create.lean`) -- the update from any view

- **Spec.** `Create(lg, dir, md)`; follows the entry "the update from `walAbsent` only" above.
- **Defect.** The update from `walAbsent dir` only was stronger than needed; and `wal.Exist.spec`'s
  `false` arm, `ExistFalseOk o` (none or a fresh unnamed WAL), is weaker than what its proof shows
  (`o = none`: with the lock token held every present WAL is registered and `Exist` finds its segment).
- **Evidence.** `wal.Exist.wp_core`'s `b = false → od = none` (real state); `existFalseOk_of_le` only
  produces `o = none`; `notes/wal-units/fresh.md`.
- **Change made.** `Create.spec` takes `Pv : Option WalDur → Prop` and its update is from `∃∃ o,
  walDirIs dir o ∗ ⌜Pv o⌝` (given back by the error arm that commits nothing); `Create` finds the real
  state empty from its own `Exist` (`walAreaResFree`) and the lock token (`walCreating_absent`).
  `Create.specFresh` is its instance at `ExistFalseOk`, proved (`wal.Create.wp_specFresh`), no longer a
  hypothesis of `Boot`. Proposed, not made: `Exist.spec`'s `false` arm strengthened to `o = none`
  (closes specgap P6).
- **Decision.** Made (unit `fresh`, coordinator's option (a)); the `Exist` strengthening proposed.

## 2026-11-15: the WAL's internal file predicates and callee specs -- the lock semantics (unit `locks`, session 2)

- **Spec.** Internal to the part's WAL: the tail (`walTailW`, `walTailP`, `RepairTailDefs`, `tailWB`, `WAL.sync`'s
  error post), `walLockH`, `wal.rcFile`, `walClosable`, `walFileS`, `walOpenedFile`, `pipeFile`, `walLastOpen`,
  `walLockLeft`/`walLockIn` (`WAL__renameWAL`), the leftover-file posts of `WAL__syncC`, `WAL__cleanupWAL`,
  `WAL__CloseU`, and `RepairCallees` (`Truncate.specRepTail`, `Fsync.specRepTail`).
- **Defect.** Stated over 3-field descriptions and unlocked fds: false once `fsExt` has lock state (a locked
  segment's description has a lock field; `os.File.Close` takes its tokens).
- **Evidence.** The lock semantics (`notes/wal-units/locks.md` §2); the WAL did not build after it.
- **Change.** Each file a WAL predicate holds carries `fdLocks fd d` (its tokens, `lockToks`, and `fdKindOk d`:
  each lock it holds is of `fileutil`'s kind); the tail's description is `⟨i, rd, true, lo, lk⟩`; a segment opened
  by `openWALFiles` is `walSegFd write lo lk i`. No client-facing WAL spec changed.
- **Decision.** Made (unit `locks`, session 2).

## 2026-11-15: `WAL.Close.specFailed`'s error arm for the boot path's `Repair` (P7, continued)

- **Spec.** `Sp/WAL__CloseFailed.lean` (error arm `⌜err ≠ nil⌝`), `wal.Repair.specHeld` (new, proved).
- **Defect.** With the lock model, `Repair` on the held lock is provable (`Repair.specHeld`: `false`, nothing
  changed), but it needs what the failed handle still holds: the directory claim's share at the layout's names
  and the last segment's lock token (`osLock k gL.ino fd`, `fileutil.lockKind k`). `Close.specFailed`'s error
  arm gives nothing, and the spec is itself unproved (`walReadFailedF` is a stub).
- **Proposed change.** `Close.specFailed`'s error arm gives those resources (a `walCloseLeft`); with it, the server's
  restart (C6) composes `Close.specFailed` and `Repair.specHeld` on this path.
- **Decision.** Made (unit `locks`, session 3; the coordinator's approval, internal): the post is
  `(walUnlockedTok ∗ osCallPerm ½) ∨ (⌜err ≠ nil⌝ ∗ walCloseLeft R dir)` (`CloseLeft.lean`: the shared invariant
  and a path to `dir`, the claim's half at the layout's names with `Repair.specHeld`'s facts, the last segment's
  lock and `lockKind`, the call permission's half); the composition `wal.Repair.wp_afterCloseFailed`
  (`CloseFailedRepair.lean`, proved over `Repair.specHeld`). The tester's `restartRead` drops the new resources.
  `Close.specFailed` itself is still unproved (`walReadFailedF` a stub).

## 2026-11-15: the no-error WAL specs (unit `noioerr`, second session) -- `EFBIG` at `maxBytes` needs room

- **Spec.** The new `WAL.sync.specNoErr`/`specCNoErr`, `encoder.encode.specTailNoErr`, `WAL.Close.specNoErr`,
  `WAL.SaveSnapshot.specNoErr` (`LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/*NoErr.lean`).
- **Defect (of the first statement tried: `Close.specNoErr` from `walOpenWF`).** False: a flush whose bytes
  reach `maxBytes` (ext4's `s_maxbytes`, `fsExt`'s file size bound) fails with `EFBIG`, which `NoIoErr` keeps
  (no success exists at that offset), and `walOpenWF` bounds only `o0 + |out| ≤ sz ≤ maxBytes`, not the
  pending bytes; `SaveSnapshot` adds a frame.
- **Evidence.** `GooseLang/Ext/Fs/Premises.lean` (`NoIoErr`: a covered call succeeds when a success exists);
  `examples/osfs/semantics/data_maxbytes.go`; the ledger's 2026-11-14 entries (the stream-end fact withdrawn).
- **Change (made).** The no-error specs that write take a sealed handle with room, `walOpenWFR P Mr w dir k`
  (`HandleRoom.lean`: `o0 + |out| + |pend| + k ≤ maxBytes`; `walOpenWFR_wf`); `sync`'s internal no-error
  specs take `o0 + |out| + |pend| ≤ maxBytes`. Existing specs unchanged.
- **Decision.** Open, for the user: how a client obtains the room (`notes/wal-units/noioerr.md`, second
  session: room from `Create`'s and `Save`'s posts, a public measure of the tail, or a history-size premise).

## 2026-11-15: `WAL.Close.specFailed`'s proof (unit `closefailed`) -- `walCloseLeft`'s roots and `dir` bound, the lent tail's lock

- **Spec.** `walCloseLeft R dir` (`CloseLeft.lean`, `Close.specFailed`'s error arm), `CloseLeftOk`; the internal
  `walReadFailedF w dir` (sealed), `walTailP`/`walTailPE`/`walOpenedFile`/`walFileS`/`walLastOpen` (internal).
- **Defect.** (1) The path to `dir` the failed handle can give is the area's (`walInv_dirPath`, roots `R` of
  `walAreaOk`) only through an invariant look; the pipeline's path has its own roots and an arbitrary fraction,
  so `walCloseLeft R dir` with the spec's `R` is provable but only by that look, and nothing needs `R` fixed
  (`Repair.specHeld` is generic in it). (2) `CloseLeftOk`'s `dir.length < 2^59` is `Open`'s premise, which
  `walOpeningF`/`walReadFailedF` do not record: `ReadAll` cannot supply it. (3) The lock `walCloseLeft` hands
  over is the tail's, but no WAL file predicate recorded that a writable description holds a lock (`fdLocks`
  keeps the tokens of the locks it has, possibly none).
- **Evidence.** `WAL__CloseFailed.lean`'s error arm; `Spec/.../Repair.lean` (`specHeld` generic in `R`, takes
  the bound as a premise); `openWALFiles`/`openLast` (every writable WAL file is a `TryLockFile`/`LockFile`
  success, `lkFd_lk`).
- **Change (made).** (1) `walCloseLeft dir`: the roots existential (`Close.specFailed`'s post `walCloseLeft
  dir`). (2) The bound out of `CloseLeftOk`; `wal.Repair.wp_afterCloseFailed` takes it as a premise (its caller
  called `Open` with it). (3) `fdLocksW fd d := fdLocks fd d ∗ ⌜d.writable → d.ofd = some true ∨ d.flk = some
  true⌝` (`LockLemmas.lean`) in `walOpenedFile`, `walOpenedRc`, `walFileS`, `walLastOpen`, `walTailP`,
  `walTailPE` (`lkFd_openW`, `fdLocksW_held`); internal predicates only. Also: `walReadFailedF Mr w dir` (the
  marshaller, for the lent tail's write position), the ReadAll/Close.specFailed statements updated with it.
- **Decision.** Made (internal; the client-facing change is the error arm's `walCloseLeft dir`, which only
  `restartRead` (drops it) and `wp_afterCloseFailed` use).

## 2026-11-15: the WAL's trusted protobuf specs under `lean`'s trust gates (unit `lean-integration`, session 4)

- **Spec.** `proto.MarshalAppendCachedRecord.spec` (trust boundary); `pbSchemaOf` (`PbSchema.lean`, trusted);
  `WalEnc.recSchema`, `WalEnc.walSnapSchema`, the WAL's `walCsSchema`; `pbRecordC_reg`, `pbSnapC_reg`.
- **Defect.** None of substance: the WAL's registrations and trusted specs were written in the part `LinuxFs/`,
  outside the model-param, pbschema and axiom-tok gates. (1) `MarshalAppendCachedRecord.spec` keyed the
  registration premise by the constant `walpb.Record.ty`, which rule 1 does not read as tying the model `I` to a
  Go type (it wants `pbModelOf GF I.data.ty = some I`). (2) The WAL's schemas were not in `pbSchemaOf`'s table
  (the descriptor check could not read them), and `walCsSchema` duplicated raft's `csSchema` word for word.
  (3) No `Sat` theorem for `pbRecordM`/`pbSnapM` (rule 7).
- **Evidence.** `etc/model-param-check.py` (6 findings), `etc/pbschema-check.py`, at `033a5eafda`
  (`notes/wal-units/lean-integration.md`, session 3).
- **Change (made).** (1) `∀ I, pbModelOf GF I.data.ty = some I → I.data.ty = walpb.Record.ty → ...`: the same
  statement (its one user passes `pbRecordC_reg rfl`). (2) `pbSchemaOf` gains `walpb.Record ↦ recSchema`,
  `walpb.Snapshot ↦ walSnapSchema` (both moved into `PbSchema.lean`, same names and lists; `record.proto` at the
  pin), `walCsSchema` replaced by `csSchema`; `pbMsg` of a walpb type (none exists) now reads the real schema
  instead of `[]`. The descriptor check reads both roots (and `raftpb.ConfState` through `Snapshot.conf_state`)
  and runs `examples/stdlib/walpb`'s encoder and schema tests. (3) `pbRecordM_sat`, `pbSnapM_sat` proved.
- **Decision.** Made (no statement weakened or strengthened; the schema table's two entries are trusted text,
  for the user's review with the WAL's other trusted specs).

## 2026-11-15: the handle's half of the lock tie (unit `locks`, session 5) -- `WAL.ReadAll.spec`'s premise, the handle's locks

- **Spec.** `WAL.ReadAll.spec` (client-facing: the atomic precondition); internal: `walDirH` (new arguments: the
  non-tail lock list and the cuts), `walHandleIn`/`walHandleC` (the lock slot moved into `walDirH`), `walTailW`,
  `walLockIn` (`renameWAL.spec`), `wp_createSeg`, `walTailReg`, `walInv_readCommitReg`, `readAll_splitLeft`,
  `walInv_untailPend`/`walInv_untailKey`/`readAll_failPend`/`readAll_failSynced`/`walInv_readGive` (any range).
- **Defect.** `ReleaseLockTo`'s `unl` raise was bookkeeping (nothing tied the handle's locks to it), so the purge
  could not be proved: a purger must know that a segment it can lock ends at or before `unl`. The handle has to
  register its locked range (`walLksAuth`'s `b ≤ unl`, session 4) at the point it can show the range is within
  `unl`. For a restarted handle that point is `ReadAll`: `Open(s)` raised `unl` to `walOpenPos H s`, but nothing
  the proof holds between `Open` and `ReadAll` records it (`unl` is not in `absLe`, the history is not frozen by
  anything until the tail record is registered); only the client, which did that `Open`, knows it.
- **Evidence.** `OpenAtPin.lean` (`walInv_openAt` raises `unl` and keeps no witness); `ReadAllRegCommit.lean`
  (the registration's look sees the client's `d`); the tester's `restartRead` holds `tWalOwn γ (some
  (walOpenRaise pr dc))`, i.e. exactly `Open`'s raised state, at `ReadAll`.
- **Change (made).** (1) `WAL.ReadAll.spec`'s atomic precondition: `some s = walNewestPair … ∧ walOpenPos (d.H)
  s.1 ≤ d.unl` (the tester proves it from `walOpenRaise`, `restartRead.lean`). (2) Internal: `walDirLks` /
  `LkRel` / `walLockHI` (`Handle.lean`): the handle's non-tail locks with their segment names and inodes,
  exclusively locked, and its registered range; `walTailW` (and `walLockIn`, `wp_createSeg`'s post) carry
  `fdLocksW` (the tail's description is locked); the registration laws above. `WAL.ReleaseLockTo.spec{,NoErr}`
  unchanged: now proved with the raise meaning what its docstring said (the released locks' segments end at or
  before `walReleasePos`, `cutStart_le_releasePos`).
- **Decision.** Made (the client-facing change is a premise every caller meets by calling `Open` first; the
  server's `openWALFromSnapshot` does the same, not translated in the part).

## 2026-11-16: `purgeRound` restored in the tester (unit `locks`, session 10) -- `member.opOwnSnap.spec` takes the `lg`/`walDir` fields

- **Spec.** `etcd_wal.member.opOwnSnap.spec` (the tester's; `LinuxFs/Spec/.../examples/etcd/wal/member__opOwnSnap.lean`).
- **Defect.** With `purgeRound` restored (the user's approval, `notes/decisions.md` "WAL tester over fsExt: `purgeRound`
  restored"), `opOwnSnap` calls `purgeRound(m.lg, m.walDir, …)`, which loads the member's `lg` and `walDir` fields;
  `memLive` does not hold them (as for `member.restart`, whose spec takes them), so the old precondition does not
  allow the call.
- **Evidence.** `wal.go`'s `opOwnSnap`; `member.step.spec`, its only caller, holds both fields
  (`m.[member, "lg"] ↦ lg ∗ m.[member, "walDir"] ↦ tWalDir e.area`).
- **Change (made).** A binder `lg`; the precondition and the postcondition (both outcomes) take
  `m.[member, "lg"] ↦ lg ∗ m.[member, "walDir"] ↦ tWalDir e.area`, as `member.restart.spec`'s. `member.step`'s proof
  passes them through. New spec: `etcd_wal.purgeRound.spec` (the handle `walOpenWF`, the caller's repeatable commit
  `walPurgeAcc dir Pc` and its token `Pc`, `max < 2^63`; back the handle and `Pc`).
- **Decision.** Made (the tester's internal spec; the call needs the fields).

## 2026-11-15: the auth-on KV results at `kvStateOf log` -- unprovable once `kvInvOn` carries the lease table (auth-lease S3a)

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__Put.lean:63`,
  `EtcdServer__DeleteRange.lean:59` (`Q (kvStateOf x.log)`), `EtcdServer__Txn.lean`'s writing post (through
  `txnQhOn_res`), and the read side's conversion `client/v3/Results.lean:1052` (`readQ_of_ansM`: `kvStM true`
  is `kvStateOf (kvModelM true …)`, so a range's `□ Q (kvStateOf log)`), at `E.authOn = true`.
- **Defect.** S3a (Draft rev 5 §2, frozen) puts the lease table in `kvInvOn`'s state and keeps the clients'
  half in every lease mode, so a client's update fires at `kvStateOf (kvModelOn L) (kvLeasesOn L)`. These
  posts give `Q` of `kvStateOf x.log` (the table `[]`), true only while no lease is granted. The off mode
  proves its text by refuting a granting cluster from the client's half (`kvSt_client_lg`: `kvStQ` owns the
  whole variable at `γk.lg`), which S3a removes with auth on by design. Nothing on the request side
  (`isServerReqM true`, `putPermitM true`, `reqPropOkOn`) ties the mode to `none`.
- **Evidence.** The S3a port: `ReqOn.grantedRes_applied` (`kvRes γc Q (kvStateOf lb)` from `grantedRes` at
  `kvStateOf (kvModelOn L) (kvLeasesOn L)`), `ReadOn`'s `kvStOn` (must equal the invariant's state for the
  read deposits' firing, `ReadOn.lean:666`), `readQ_of_ansM`'s `by cases on <;> rfl`.
- **Proposed change.** (A) the posts give `Q` of the state with its table: `∃ lt, ⌜E.authOn = false → lt =
  []⌝ ∗ Q (kvStateOf x.log lt)` (or the model's table named through `modelOutM`), and the read side's
  `□ Q (kvStateOf log lt)`, followed through v3rpc (`ServerKVOn`) and the client's KV results; (C) a
  transitional tie of the auth-on request side to the lease mode `none` until S3b. Not in Draft rev 5 §7.
- **Decision.** (A), with the stronger guard `⌜E.authOn = false ∨ γ.kv.lm = .none → lt = []⌝` (etcd-grove-81, 2026-11-15): S3a Draft rev 6, §14 (recorded here 2026-11-15, S3a2 review r2 S7).

## 2026-11-15: the latest track's certificate premise for a leased put or transaction -- unprovable at a dead lease (auth-lease S3a §6)

- **Spec.** `apply.Apply.kvSpecL`, `apply.uberKVC`, `apply.uberApplier.Apply.kvSpecL`
  (`apply/ApplyFnKVL.lean:73,110`, `apply/ApplyKVL.lean:54`; exported as `apply_*_kv_latest`): the premise
  `certPreVW v3 E x.chain rq x.log (kvOutL …)`; through `certPreW_inner` (`apply/AuthApplyLatest.lean:238`, used by
  the latest Put/Txn/Revoke) it becomes the class track's `certPre E c rq log` (`apply/Chain.lean:1532`): a
  certificate `E.Nx` of the log after EVERY `chainStep backendStep` outcome.
- **Defect.** `backendStep`'s put case (`apply/Chain.lean:209`, kept unchanged by S3a's N1 (ii′)) admits
  `applied (log ++ [putChangeOf op …])` whatever the lease, and its transaction case an applied commit without
  `PathsLeaseOk`. The model (`backendLog`) keeps the log for a put of a lease not live (`leaseMissingIn`) and for a
  transaction whose path names one. With auth on, `E.Nx = kvNxOn` certifies only the models of committed raft logs,
  so the server cannot give the certificate of that outcome: Draft §6's KV branch ("as today, S2's latest triple
  ... no more `plainCover` discharge") is unprovable for an admitted leased put or leased transaction at the
  revocable mode, which a concurrent revocation makes reachable (a put proposed with a lease revoked before it
  applies). §3a's `leaseExactL` reaches the posts, not this premise. The backend's Put gets the certificate before
  its lease check (`applierV3backend__Put.lean:88-95`) and uses it only in the live branch.
- **Evidence.** `certPreW_inner`'s hypothesis `∀ oc, chainStep backendStep c rq log oc → X oc`; `kvNxOn`
  (`KVApplyOn.lean`); `kv_certPreW_on` (`ApplyEntryOn.lean`), which needs every admitted outcome to be the model's
  (`outcomeOn_of_kvOutLL` needs `leaseExactL` at the model's table, not available for the premise).
- **Proposed change.** (1) Restrict the class track's certificate to lease-exact outcomes at the live set `T`
  (`certPre` -> `certPreT … T`, outcomes with `leaseExactL T`; the class track's `leasesLive` at `T`, i.e. `kvOwnAt E
  log T`, split at the top from the two `ltHalf`s; the backend Put/Txn take `E.Nx` in their live branch), and the
  latest track's `X` with `leaseExactL T`; (2) `backendStep` over the live set (wider); (3) narrow S3a: no leased put
  or transaction admitted (`plainReqL lm := plainReq`), leased puts moved to a later stage with (1).
- **Decision.** (3) now, then (1) as its own stage S3a2 (etcd-grove-81, 2026-11-15): Draft rev 7, §15; `plainReqL lm :=
  plainReq`.

## 2026-11-15: txn.Txn's write wand is not told the lease check (auth-lease S3a2 §2)

- **Spec.** `txn.Txn.specSole` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/txn/Txn.lean:62-65`; frozen text,
  `notes/mvcc-api-clients/clients-txn.md` §8): the caller's write wand is told `PathsIgnOk (stateAfter log) br` only.
- **Defect.** Too weak for a caller whose commit certificate depends on the leases: `applierV3backend.Txn` builds
  the commit's witness `E.Nx` inside that wand, and S3a2's certificate at the live set (`certPreT … L`, ledger
  2026-11-15 option (1)) covers an applied transaction only with `PathsLeaseOk (stateAfter log) L br`.
- **Evidence.** Go: `checkTxn` (with `checkPut` → `checkLease`) runs before `kv.Write` (`server/etcdserver/txn/txn.go:54-67`,
  `put.go:71-72`). Proof: `Hlok : PathsLeaseOk L` is in scope at `Proof/…/txn/Txn.lean:182`, the wand called at
  `:256`. Probe: `Scratch/S3a2Probe.lean` (`Txn_wp_T` over a local copy of the strengthened spec).
- **Proposed change.** The wand's premise `⌜PathsIgnOk … br ∧ PathsLeaseOk (stateAfter log) L br⌝` (a weaker
  obligation on the caller); `txn.Txn`'s proof passes `⟨Hign, Hlok⟩`; `TxnSpecs.lean`/`clients-txn.md` §8 updated.
- **Decision.** Approved (etcd-grove-81, 2026-11-15, the S3a2 Freeze, decision 2): the wand gains
  `PathsLeaseOk (stateAfter log) L br`; `clients-txn.md` §8's frozen text noted as changed by this entry.

## 2026-11-15: authTie at a leased request -- false in the refused-implies-not-permitted direction (auth-lease S3a2 §4a)

- **Spec.** `authTie` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/ReqOn.lean:89-91`), in `resultIsWOn` and
  `modelOutM` (`:151`, `:221`), read by `EtcdServer.processInternalRaftRequestOnce`'s spec.
- **Defect.** `o = .rejected .auth ↔ ¬ kvGranted st rq`: `kvGranted` is the permission check only; the auth layer
  also refuses a leased put whose lease carries a key the principal may not write (`checkLeasePuts`,
  `apply/auth.go:198-219`; the model's `¬ kvGrantedL`). Once S3a2 admits leased puts with auth on, the `→` direction
  is false.
- **Evidence.** S3a2 review r3 F1 (`/shared/tmp/auth-lease-s3a2/review-r3.md`); the example: key `a` permitted, the
  lease carrying `b` not.
- **Proposed change.** (b) the iff at `kvGrantedL st (leaseItemsOf (stateAfter lb)) rq`, `authTie` gaining the log
  `lb` (recommended since S3a2 Draft rev 5, review r4; probed `Scratch/S3a2ProbeTie.lean`); alternatives (a) one
  direction, (c) the iff for requests without a leased put: S3a2 Draft §4a.
- **Decision.** (b) (etcd-grove-81, 2026-11-15, the S3a2 Freeze, decision 3): the iff at the model's `kvGrantedL`,
  `authTie` gaining `lb`.

## 2026-11-15: the 7f-5a Draft's store watch (independent re-review: M1, M2, m1, m2)

- **Spec.** `Draft.store.Watch.spec` and its vocabulary (`Proof/k8s_io/apiserver/pkg/storage/etcd3/Draft7f5a.lean`,
  unlinked; `notes/k8s-7f5a-draft.md` §10), before 7f-5a-P moves it to `Spec/`.
- **Defects.** (M1) the client may deliver a progress notification at the watch's start, `hdrRev = c` with
  `c + 1 = rev`, with no bound by a fired state (`watchStateRespOk`, `WatchStateDefs.lean:125-128`); the producer
  queues it as a bookmark, which `KRawTail.bm`/`KTail.bm` (`p ≤ σ.rev`) cannot hold. (M2) `kCancelPD` lacked the
  processing goroutine's own cancel (its `sendError`'s deferred `wc.cancel()`, watcher.go:559-562, 796).
  (m1) the post's error arm said only `err ≠ nil`. (m2) `kStartOk`'s `max m.req 1 ≤ st` needs `1 ≤ σ0.rev` in
  the legacy case, which neither `kvWf` nor a firing gives.
- **Evidence.** The re-review (etcd-grove-81, 2026-11-15); Go: watcher.go as cited; for M1, the driver check
  `watchOkL` rejects any event above the configuration's revision (`KWatch.lean:209`), and 7f-6's traffic draws
  future resource versions for legacy watches (`notes/k8s-7f-scope.md` §1), so a bookmark at a future start is
  one the consumer cannot accept; etcd does not send one (`progressIfSync` returns unless `rev ≥ w.startRev`,
  `server/storage/mvcc/watchable_store.go:539`): the client spec is looser than etcd.
- **Changes.** (M2) `kProcExited` set before the processor's `sendError`; `kCancelPD` gains it; `kInElem`'s no-gap
  fact gains it as a third disjunct (the processor refutes it). (m1) error arm `err ≠ nil ∧ sie = some false ∧
  uint.nat n = 0`. (m2) `kStartOk`'s watch-list arm `st = σ0.rev ∧ m.req ≤ st` (the `1` from the caller's `Q`).
  (M1) see the next entry. Was OPEN: the Draft-local fix (`bm` admitting `p = c` unbounded) does not serve the consumer (above); the
  alternative is the client's `watchStateRespOk` start disjunct gaining `hdrRev ≤ σ.rev` (an exported client
  spec), a stop for etcd-grove-81.
- **Decision.** M2, m1, m2: decided by etcd-grove-81 (2026-11-15; m2's form chosen by the agent). M1: open.

## 2026-11-15: the client watch's progress notification at the watch's start has no state bound (7f-5a M1)

- **Spec.** `client.watchStateRespOk` (`Proof/go_etcd_io/etcd/client/v3/WatchStateDefs.lean:125-128`), the element
  of `watcher.Watch.spec`'s channel (`watchStateElemP`), and the server-level `client.rawRespOk` (same file).
- **Defect.** Too weak: a progress notification at the cursor when the cursor is the watch's start
  (`hdrRev = c`, `c + 1 = rev`) carries no bound by the state `σ` (`watchStateRespOk`) nor a certified log
  (`rawRespOk`'s `c = hdrRev` arm). A consumer cannot exclude a progress notification at a revision etcd has not
  reached: the etcd3 store's watch queues it as a bookmark (`KTail.bm` needs `p ≤ σ.rev`), and 7f-6's driver check
  rejects a bookmark above the configuration's revision while its traffic watches from future revisions.
- **Evidence.** etcd sends a progress notification to a watcher only once the store reached its start
  (`progressIfSync`: `if rev < w.startRev { return false }`, `server/storage/mvcc/watchable_store.go:539` at
  `673da07c8f`). Proof: the server-level fact already has the log (`progCovd`: `sint.nat x.rev < L.length`;
  `cmpl_cov` gives `dd ≤ Lc.length` outright), which `cmpl_prog`'s at-the-cursor case drops.
- **Proposed change.** `rawRespOk`'s progress arm always carries `∃ L, □ W.histLb L ∗ ⌜hdrRev < L.length ∧
  rangeLogEvents L o (c+1) (hdrRev+1) = []⌝` (the `c = hdrRev` arm without a log removed); `watchStateRespOk`'s
  progress arm always `hdrRev ≤ σ.rev ∧ rangeEvents σ o (c+1) (hdrRev+1) = [] ∧ kvLogOkTo σ hdrRev` (the start
  disjunct removed: at `c = hdrRev` the range is empty). A stronger post of the exported client spec; `cmpl_cov`/
  `cmpl_prog` keep the log; `raw_to_state` fires at a state through it; the readers lose a case.
- **Decision.** Approved (etcd-grove-81, 2026-11-15): strengthen, land as its own unit before 7f-5a-P; no closed
  theorem statement changes, tcb stays 870/4; upstream's traffic kept.

## 2026-11-15: the server's lease requests with auth on (auth-lease S3b; Draft `notes/auth-lease-s3b-draft.md` rev 3)

One entry for the frozen texts S3b changes (Draft §6's table); the evidence of each is the Draft's section.

- **Spec.** `EtcdServer.LeaseGrant.spec`, `EtcdServer.LeaseRevoke.spec` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/`),
  `srvGrantsLeases`/`srvRevokesLeases`, `reqPropOkOn`, `putPermitOn`/`txnPermitOn`/`txnPermitM` (`ProposeOn`, `ReqOn`).
- **Defect.** No proposer of a grant, a revocation, a leased put or a leased transaction with auth on: the two lease
  specs and `srvGrants/RevokesLeases` require auth off, `reqPropOkOn` has no lease form, `putPermitOn` requires lease 0
  and `txnPermitM` `txnPlain`, though Go serves all four with auth on (`v3_server.go` `LeaseGrant`/`LeaseRevoke`,
  `requireAuthInfo` at `:447`; the apply side admits them since S3a/S3a2).
- **Proposed change.** Draft §1, §2, §4.2, §4.3: the auth-off conjuncts dropped; the specs at `isServerReqM E.authOn`
  with the client's update (`leaseGrantPermitM`/`leaseRevokePermitM`) and, on success, `authedOutB` and
  `leaseGrantResM`/`leaseRevokeResM`; `reqPropOkOn`'s write disjunct at `plainReqL lm ∨ grantPropOk lm ∨ revokePropOk lm`,
  `rqShape lm`, `grantIdOwn`; the permits' lease disjuncts at the revocable mode.
- **Decision.** Approved (etcd-grove-81, 2026-11-15, the S3b Freeze); D6: the v3rpc lease handlers' contracts and
  etcdstart's registrations at the mode in S3c.

## 2026-11-15: authTie says nothing of revocations or of a leased put's lease (auth-lease S3b D1)

- **Spec.** `authTie` and its carriers `resultIsWOn`, `entryWitOn`, `resultΨOn`, `modelOutM` (`ReqOn.lean`; frozen at
  S3a2 rev 6), read by `processInternalRaftRequestOnce.spec`/`raftRequest.spec` through `appliedOkM`.
- **Defect.** Guarded by `isKVKind` (excludes `.leaseRevoke`): a successful revocation cannot be shown granted. It
  carries no liveness: a successful leased put cannot be shown to have met a live lease (`backendStep` admits an
  applied put of a dead lease; the lease exactness is dropped at the KV arm).
- **Evidence.** Draft §3; probe `Scratch/S3bProbe.lean` (`authTieB_of_kvOutL`, `kvGrantedL_of_tieB`, `leaseLive_of_tieB`).
- **Proposed change.** Guard `authKVKind`; the post gains `plainCover rq ∨ apply.leaseExactL lt.ids rq lb o`; `authTie`
  gains the model's table `lt`, threaded through the carriers.
- **Decision.** D1 approved (etcd-grove-81, 2026-11-15).

## 2026-11-15: grantedAt is the permission check only (auth-lease S3b D2)

- **Spec.** `grantedAt`, `grantedAt_iff` (`ProposeOn.lean`), hence `writeGrantG`/`grantedRes` and the posts of
  `Put`/`DeleteRange`/`Txn.spec`.
- **Defect.** `kvGranted` omits the lease part of the model's verdict (`kvEntryOn`'s guard is `kvGrantedL`): a client's
  update cannot be refuted for a put permitted on its key but refused for its lease's keys (`etcd_authlease_safe`
  checks 2, 3, 5).
- **Proposed change.** `grantedAt` at `kvGrantedL … (leaseItemsOf (stateAfter (kvModelOn …)))`; `grantedAt_plain` keeps
  the old meaning for every request without a lease part.
- **Decision.** D2 approved (etcd-grove-81, 2026-11-15).

## 2026-11-15: Put.spec's success does not say the lease was live (auth-lease S3b D3)

- **Spec.** `EtcdServer.Put.spec` (frozen `Spec/` text), with the exported `put_applied`.
- **Defect.** The success's client result `Q (kvStateOf x.log lt)` does not exclude the state where `kvOpStep (.put op)`
  is `leaseMissing`'s identity, though Go's success means the lease was found (`checkLease`, `put.go:71`).
- **Proposed change.** The success post's pure conjunct gains `¬ (kvStateOf x.log lt).leaseMissing op.leaseID`.
- **Decision.** D3 approved (etcd-grove-81, 2026-11-15).

## 2026-11-15: txnAppliedOk does not say a leased transaction's leases were live (auth-lease S3b D7)

- **Spec.** `txnAppliedOk` (`InvRead.lean`, the writing post of `EtcdServer.Txn.spec`; frozen).
- **Defect.** As D3's for a transaction: a committed transaction's executed path's leases were live (`checkTxn`), the
  post does not say so.
- **Proposed change.** The pure conjunct gains `l ≠ x.log → txn.PathsLeaseOk (stateAfter x.log) lt.ids (t'.branch …)`.
- **Decision.** D7 approved (etcd-grove-81, 2026-11-15).

## 2026-11-15: a delivered watch event's pointers are not known to be non-nil (k8s 7f-5a-P, B)

- **Spec.** `EtcdGrove.eventAt` (`Proof/go_etcd_io/etcd/cache/v3/InvStore.lean`, exported through the client's
  `eventsAt`/`respAt`/`watchStateElemP`).
- **Defect.** It drops `ev ≠ null ∧ e.kv ≠ null`, which its producer has (`mvcc.evRd`), so the etcd3 watcher's
  `parseEvent` cannot be called on a delivered event: its `e.IsCreate()` reads the type and revisions through the
  getters, which answer defaults on a nil pointer (with `p = null` the model's `IsCreate` is `true`).
- **Proposed change.** `eventAt ev e` gains `⌜ev ≠ null ∧ e.kv ≠ null⌝`; produced by `WatchContent.evIs_facts`;
  `eventAt_elim` keeps its statement (a weakening).
- **Decision.** Approved (etcd-grove-81, 2026-11-15, (B)).

## 2026-11-15: a codec's decoding of empty data (k8s 7f-5a-P, C)

- **Spec.** `ObjCodec` (`Proof/k8s_io/apiserver/pkg/storage/etcd3/Contract.lean`), hence `kvWfHist`'s `dec v ≠ none`.
- **Defect.** Nothing excludes an empty stored value that decodes; for one, the watcher's `prepareObjs` drops the
  previous object (`len(e.prevValue) > 0` fails) and `transform` calls `filter(nil)`, where `kEvOfL` decodes it.
- **Proposed change.** A field `dec_nil : ObjCodec.dec [] = none` (Kubernetes codecs reject empty data), discharged
  for the examples' codec.
- **Decision.** Approved (etcd-grove-81, 2026-11-15, (C)).

## 2026-11-15: the client watch's close error has no known dynamic type (k8s 7f-5a-P, E2)

- **Spec.** `WatchResponse.Err.spec` (`Spec/go_etcd_io/etcd/client/v3/WatchResponse__Err.lean`; proved).
- **Defect.** Its post gives a non-nil error only nil-iff and `errStrOk`; the etcd3 watcher's `sendError` needs
  its type facts (`kErrOk`: `etcdError`/`grpcError`/`APIStatus` assertions, comparability).
- **Evidence.** `client/v3/watch.go:123-135`: `v3rpc.Error(closeErr)`, `ErrCompacted`, `v3rpc.Error(status.Error(
  FailedPrecondition, reason))`, `ErrFutureRev`; `rpctypes.Error`'s post keeps `clientErr`; the close error's
  sources carry it (`cliStreamErr`, `errorsNewOk`, `ctxErrClientAllW`), but for `io.EOF` (`eofIs` only) and
  `*status.Error`'s `isLeafError` (gaps). Review: `notes/k8s-7f5a-draft.md` §11.1.
- **Proposed change.** The post gains `clientErr err ∗ statusErrOk err` of a non-nil result (only conjuncts added;
  its six callers untouched; no `Results`/`Adequacy*`/`MainLinked` names it).
- **Decision.** Approved (etcd-grove-81, 2026-11-15, E2).

## 2026-11-15: GetCurrentResourceVersion's error arm is bare (k8s 7f-5a-P, E4)

- **Spec.** `store.GetCurrentResourceVersion.spec` (proved).
- **Defect.** Its error arm is `err ≠ nil` only; `startWatching` hands it to `sendError` (`watcher.go:456-460`, when
  `initialRev > 0 ∧ forceInitialEvents`), which needs `kErrOk`.
- **Evidence.** `store.go:741-742`: the client `Get`'s error, or `fmt.Errorf("the current resource version must be
  greater than 0")`; both branches in the proof.
- **Proposed change.** The arm gains `(clientErr err ∗ statusErrOk err) ∨ kFmtErr err` (the E3 form, an
  `*errors.errorString`, once E3's text is approved).
- **Decision.** Approved (etcd-grove-81, 2026-11-15, E4).

## 2026-11-15: interpretListError is specified only when not paging (k8s 7f-5a-P, E5)

- **Spec.** `interpretListError.spec` (proved; `paging` fixed to `false`).
- **Defect.** `syncPaginated` calls it with `paging = true`.
- **Evidence.** `errors.go:66-89`: paging and `ErrCompacted` go to `handleCompactedErrorForPaging` (`EncodeContinue`,
  whose error branch calls the untranslated `HandleError`, avoided when the caller shows `encOkL`).
- **Proposed change.** One triple over any `paging` (premise `paging = true → encOkL …` of the keys), post `listErr c e`.
- **Decision.** Approved (etcd-grove-81, 2026-11-15, E5).

## 2026-11-15: auth on implies no lease granted (auth-lease S3c; Draft `notes/auth-lease-s3c-draft.md` rev 6)

One entry for the frozen, exported and hub texts S3c changes (Draft §10's table); the evidence of each is the Draft's section.

- **Spec.** `srvGrantGuard` (+ `_expired`), `lease.bootCfg` (hub) and its laws, `lease.srvInvAt`'s body, `srvUberOn`,
  `srv_uberKVL(_on)` and the exported `server_uber_kvl(_on)`, the apply specs' `srvLessorNilM` premise, the auth component's
  `acLessor` (frozen, 2026-11-04) in `Start`/`start`/`applyAll.spec`, `isServerRunC`, `isServerBuilt_offC`;
  `EtcdServer.revokeExpiredLeases.spec`; `srvClusterBootOn_alloc` (+ exported restatement); etcdstart's `grpcUpOn`; the v3rpc
  lease handlers' specs and `quotaLeaseServer.LeaseGrant.spec`.
- **Defect.** Four couplings make "auth on" imply "no lease granted" (the guard `False` at auth on, `bootCfg`'s `on → m =
  none`, `srvInvAt`'s `srvLessorNil`, the apply specs' `srvLessorNilM`), though Go serves grants with auth on and the apply
  layer no longer reads `srvLessorNil` since S2 (`UberOn.lean:134`); the gRPC lease contracts are auth off only (S3b D6).
- **Proposed change.** Draft §1–§7: C1 guard `⌜lg = true ∧ (on = true → leasesNoExpiry)⌝`; `bootCfg`'s row `on = true → m =
  revocable → leasesNoExpiry`; `srvLessorNil(M)`, `acLessor` and their conjuncts deleted; `revokeExpiredLeases.spec` takes
  `E.authOn = false`; the auth-on allocation at a lease mode (C6); the `…M` contracts beside today's (C5′) and the auth-on
  `Md` registrations (C4, C7, C8).
- **Decision.** Approved (etcd-grove-81, 2026-11-15, the S3c Freeze, conditional on review round 5, which found no
  first-tier problem).

## 2026-11-15: store.Watch's revision bound (k8s 7f-5a-P step 5)

- **Spec.** The Draft's `store.Watch.spec` (`Proof/k8s_io/apiserver/pkg/storage/etcd3/Draft7f5a.lean`, not yet in `Spec/`).
- **Defect.** Its premise `uint.Z n < 2^63` admits `n = 2^63 - 1` for a watch without initial events, whose
  `startWatching` asks the client for `WithRev(n + 1)`, which wraps negative; the client's `Watch` spec needs `1 ≤ rev`
  (in Go etcd then answers a compacted or invalid watch: no panic, but the proof's start point is not a revision).
- **Evidence.** `watcher.go` `startWatching` (`clientv3.WithRev(wc.initialRev + 1)`); `kStartPre` (`WatchProd.lean`) asks
  `uint.Z r0 + 1 < 2^63` in that case.
- **Proposed change.** `uint.Z n < 2^63 - 1`; the Draft (§3) updated.
- **Decision.** Approved (etcd-grove-81, 2026-11-15).

## 2026-11-16: store.Watch without `concurrentDecodeOff` (k8s 7f-5b)

- **Spec.** `k8s.store.Watch.spec` (`Spec/k8s_io/apiserver/pkg/storage/etcd3/store__Watch.lean`; a hypothesis of the 7f-6 lines).
- **Defect.** Its premise `concurrentDecodeOff` (the default gate has `ConcurrentWatchObjectDecode` off) was the temporary
  premise of Q6 (`notes/k8s-7f5-scope.md`): only the serial branch of `processEvents` was planned for 7f-5a.
- **Evidence.** 7f-5b proves both branches of `processEvents` (`notes/k8s-7f5b-draft.md` §§2-4); `Enabled` of a queried
  feature returns some `b` under `featureGateOk` with no gate fact.
- **Second defect (found drafting 7f-5b, both branches).** The read laws (`kvWf`, `kvWfHist`, `kvKeysShort`) do not
  give `transform`'s premise `kRawDecOk`: an etcd event's value is the value right after its own change, so a value
  put and overwritten within one revision is in no state `kvWfHist` covers (etcd admits such revisions:
  `issues/etcd-txn-delete-then-ignore-put.md`, `issues/etcd-txn-check-intervals-sibling.md`). `notes/k8s-7f5b-draft.md` §7.
- **Proposed change.** (1) The precondition's `watchListOn ∗ rangeStreamOff ∗ concurrentDecodeOff ∗` becomes
  `watchListOn ∗ rangeStreamOff ∗`. (2) The first read law `Q lb σ ⊢ ⌜lb ≤ σ.rev ∧ kvWf c σ ∧ kvWfHist c σ ∧
  kvKeysShort σ⌝` gains `∧ kvWritesDec c σ` (every value a revision up to `σ.rev` puts under the store's prefix
  decodes). Nothing else. Uses of the spec as a hypothesis drop the gate argument and prove the new law.
- **Decision.** (1) planned by the Scope (Q6); (2) option (A), decided by etcd-grove-02, 2026-11-16; producer 7f-6
  (stage C's `KvOne` in `KvNext`). Both reported again at the land stop.
- **Third defect (found at 7f-5b step 1).** `transform` needs `0 ≤ sint.Z modRev` of each raw event (its proof uses
  `W64 (sint.nat modRev) = modRev`); nothing in the spec bounds `σ.rev` (`kvWfHist` bounds the unsigned `modRev`
  only, the client watch gives no `kvRevFits`). Without it the stream facts are false at `σ.rev ≥ 2^63` (`kEvOfL`'s
  `rv = sint.nat modRev = 0`; Go's `UpdateObject(obj, uint64(rev))` the wrapped value).
- **Proposed change (3).** The first read law also gains `∧ kvRevFits σ.rev` (`σ.rev + 3 < 2^63`).
- **Decision (3).** Decided by etcd-grove-02, 2026-11-16; producer 7f-6 (the reads its `Q` fires at give `kvRevFits`).

## 2026-11-16: the store's update report gains "one change per step" (k8s 7f-6 C, F1)

- **Spec.** `KvNext` (`Proof/k8s_io/apiserver/pkg/storage/etcd3/Updates.lean`), in the posts of `k8sAu1` and `k8sAuRW`
  (what a write's firing tells its caller); `kvNext_step`, `k8sAu1_kvAu1`, `k8sAuRW_kvAu1`, `k8sAusRW_kvAu1`.
- **Defect.** `KvNext` tells the caller only the next state, so its history (`oneKeyRevs`, over state differences) cannot
  exclude a revision of two changes of one key, where the store's watch (`kStreamOk`, over etcd's events, one per change)
  delivers two events and the driver's check one: the bridge to `StreamOkL` is false without it.
- **Evidence.** `notes/k8s-7f6c-plan.md` §2 (the counterexample); the store sends single-operation transactions
  (`putTxn`, `delTxn`, `OptimisticPut`/`OptimisticDelete`).
- **Proposed change.** `KvNext`'s step disjunct gains `KvOne σ σ'` (every revision the step adds has at most one change);
  `kvNext_step` takes it of the operation's step, `kvOne_optPut`/`kvOne_optDel`/`seedOp_one` prove it of every producer.
- **Decision.** Approved (etcd-grove-02, 2026-11-16, F1 option 1).

## 2026-11-16: auth-lease S4 Freeze rev 2 (review r2): D-h and the lessor law's threshold

- **Spec.** Freeze drafts (not yet in `Spec/`): `etcdLeaseGrantSpecOn`/`etcdLeaseRevokeSpecOn`'s D-h reply fact;
  `lessor_keys_of_read`'s threshold; `EtcdServer.LeaseTimeToLive.spec`'s no-keys arm (R1).
- **Defect.** D-h's `□ (E.authOn = true → ∃ info, principalBoundT …)` is false of Go (with auth disabled in the store,
  `requireAuthInfo` returns `nil` and a token-less grant succeeds; `E.authOn` is the component, not the flag). The law's
  threshold `log.length` over `readLogOk γr c log` is false (`log` may extend what the member applied; also off by one).
  R1's no-keys arm has no server spec to come from (`authedOutB`'s disabled arm is unanchored).
- **Evidence.** `/shared/tmp/auth-lease-s4/freeze-review-r2.md` (H1, S1, T1); `v3_server.go:1277-1280`;
  `kvStateOf_rev` (`KVModelDefs.lean:988`).
- **Proposed change.** Freeze rev 3 (§10 of `notes/auth-lease-s4-freeze.md`): `n`-relative `leaseCheckT … n` replies
  with a new `authedFrom` on `requireAuthInfo.specC`/`LeaseGrant.spec`/`LeaseRevoke.spec`; the law over the member's
  store floor `kvLogLb E.γs F`, threshold `F.length - 1`.
- **Decision.** Pending (Freeze review by etcd-grove-02 and the user).

## 2026-11-16: auth-lease S4 item 7b: the lessor window token threaded in place (thaw approved)

- **Spec.** The write chain from the apply loop to `lease.lessor.Attach`/`Detach` (the list, old → new, in
  `notes/auth-lease-handoff.md`, "7b plan").
- **Defect.** The per-member lessor law (`lessor_keys_of_read`, Freeze §5) cannot be proved for a snapshot pushed by
  the entry still being applied. Its fact must be stored in the lessor's invariant at push time, and `Attach`/`Detach`
  can prove it only with the entry's target item map (`questions.md`, "Item 7b").
- **Evidence.** The design review of 2026-11-16 (read only). Each encoding that skips a push-site premise fails: a
  frozen-item set, per-key tokens, a self-dropping window hidden in `leaseOwn`, epoch tags.
- **Proposed change.** Every statement of the chain takes `lease.leaseOwnW γl L I w` (`w : Option LWin`) in place of
  `lease.leaseOwn γl L I`, plus the premise `winStep w I I'`, which is trivial at `none`. `leaseOwn γl L I` becomes
  `leaseOwnW γl L I none`, so a client that holds `leaseOwn` discharges the new premise trivially: no client's
  statement gets weaker.
- **Decision.** Approved by the user, 2026-11-16, via etcd-grove-02: option 2 (in place; no `…specW` siblings). Limits:
  STOP if the change reaches a closed theorem's statement, needs an axiom, `sorry` or trusted text, or makes a thawed
  statement weaker for an existing client. `lessorLawMask` gains `lessorRdN` (the form approved with the Freeze).
- **Landed (step 1-2, lease, 2026-11-17).** Vocabulary: `lease.LWin`, `LWinRec`, `lastWin`, `winStep`, `winStable`,
  `winEnd`, `winsOk`, `itemsLive`, `winOwn`, `lessorWinTie`, `leaseOwnW γl L I w` (`leaseOwn γl L I` is now the
  abbreviation `leaseOwnW γl L I none`, as are `lessorUser`/`leaseOwnOpen`/`lessorUserOpen`/`lookupView`/
  `lookupViewAfter` of their `W` forms), `win_push` (open a window or a free marker). The `NewLessor` axiom's ghost
  allocation extended (decided by etcd-grove-03, soundness note in `questions.md`, "Item 7b step 1"); its post gains
  `lessorWinTie γl []`. Thawed, old → new:
  - `lease.lessor.Attach.spec`: `leaseOwn γl L I` → `leaseOwnW γl L I w ∗ ⌜winStep w I (insertAll I xs id)⌝`, post
    `leaseOwn γl L (insertAll I xs id)` → `leaseOwnW γl L (insertAll I xs id) w` (∀ `w`; at `none` the old spec).
  - `lease.lessor.Detach.spec`: the same with `deleteAll I xs`.
  - `lease.lessor.GetLease.spec`, `Grant.spec`: `leaseOwn γl L I` → `leaseOwnW γl L I w` in pre and post (`w` passed
    through; at `none` the old spec). `Lookup.spec`: `lookupView γl U`/`lookupViewAfter γl id l U` →
    `lookupViewW γl w U`/`lookupViewAfterW γl id l w U` (the same).
  - `Revoke.spec` unchanged so far (its deletes need `mvccDeleter`'s window form, step 3).
  - Closed results whose text is unchanged and whose meaning gets stronger (decided fine by etcd-grove-03,
    2026-11-17): `txn/Results.lean` `txn_runTxn` (`lessorUser`), `etcdserver/Results.lean` `server_kv_backend`
    (post `mvccDeleter`), `lessor_apply_contract` (`isApplyLessor`).
- **Step 3 (mvcc, 2026-11-17).** Decided by etcd-grove-03 (option (a) of `questions.md`, "Item 7b step 3"):
  **premise strengthened, discharged by every client.** Old → new:
  - `mvcc.isLessor le γl` (`InvStore.lean`): the `GetLease`/`Attach`/`Detach` clauses over `leaseOwn γl L I` →
    `∀ w`, over `leaseOwnW γl L I w` (`Attach`/`Detach` with `⌜winStep w I I'⌝`); `SetRangeDeleter` unchanged.
  - `txn.isTxnLessor le γl` (`txn/Defs.lean`): `isLessor` as above, and the `Lookup` clause over `lessorUser γl L I`
    / `lessorUserOpen …` → `∀ w`, over `lessorUserW γl L I w` / `lessorUserOpenW … w`.
  - Closed results whose premise text is unchanged and whose premise gets stronger: `etcdserver/Results.lean`
    `server_kv_backend` and its two siblings (lines 939, 1010, 1155: `mvcc.isLessor le γl`), `txn/Results.lean`
    `txn_runTxn` (`isTxnLessor`). Every client discharges them from the real lessor (`isLessor_of_lessorInv`,
    `isTxnLessor_of_lessorInv`, which the window-generic lessor specs prove at any `w`).
  - Form: `winStep w I I'` is now monotone (`I k = T k → I' k = T k`: an item at its target stays there), weaker than
    the step-1 form (an item changed goes to its target), so that `put`'s `Detach` then `Attach` of a key moving to its
    target are both steps; `Attach`/`Detach`'s premise gets weaker (their specs stronger). Above the lessor the callers
    take `winMove w I I'` (the step-1 form) for the whole write, which gives each lessor call's `winStep`
    (`winStep_pre`/`winStep_post`/`winStep_of_move`).
  - `mvcc.storeTxnWrite.{put,delete,deleteRange,Put,DeleteRange}.spec`, `metricsTxnWrite.{Put,DeleteRange}.spec`:
    `leaseOwn γ.leases L (pendItems ilog pend)` → `leaseOwnW … w` in pre and post (∀ `w`, last binder), plus the
    premise `⌜winMove w (pendItems ilog pend) (pendItems ilog (pend ++ ops))⌝` (`True` at `none`).
  - `mvcc.api.Txn.Put.contract`: the same (`leaseOwnW … w`, `winMove w (pendItems σ.log pend) (pendItems σ.log (pend
    ++ [.put k vv leaseID]))`). `Txn.DeleteRange.contract`: `leaseOwnW … w` and `⌜winDrops w (pendItems σ.log pend)
    (fun it => delSel (decide (endk = slice.nil)) k e it.Key')⌝` (the window drops the range's items: stated over the
    range, since the caller learns the keys found, `delKeys`, only after the call).
  - `lease.lessor.Revoke.spec`: `leaseOwn γl L I₀` → `leaseOwnW γl L I₀ w` in pre and both posts (∀ `w`, last
    binder), plus `⌜winDrops w I₀ (fun it => I₀.lookup it = some id)⌝` (the window drops the lease's items).
  - Not thawed (left at `leaseOwn`): `KV.Put/DeleteRange.contract`, `writeView.{Put,DeleteRange}.spec` (no apply-loop
    caller), `mvccDeleter` (the window is in the owner's resource, not in the deleter's transaction).
- **Step 4 (server txn, 2026-11-17).** Form accepted by etcd-grove-03 (`questions.md`, "Item 7b step 3 forms: reviewed").
  New vocabulary (`txn/ApiVocab.lean`): `txn.delSelOf o` (the items a delete's range selects), `txn.putItemsOf I o` (the
  item map after a put request), `txn.WinOp`/`txn.WinOps w s0 r s ops` (built as `OpsOk`: a put's `winMove` to the
  state its change leaves, a delete's `winDrops` over its range, a nested transaction's chosen branch); lemmas
  `winOps_none`, `winOps_append`/`_drop`/`_drop'`, `winOp_txn`, `winOps_gets`, `winOp_put_et`, `pendItems_putChangeOf`
  (`ApiLemmas.lean`). Thawed, old → new (each `∀ w`, last binder; at `none` the old spec):
  - `txn.put.spec`: `leaseOwn γl L (pendItems σ.log pend)` → `leaseOwnW … w` in pre and post, plus
    `⌜winMove w (pendItems σ.log pend) (pendItems σ.log (pend ++ [putChangeOf o …]))⌝`.
  - `txn.deleteRange.spec`: the same with `⌜winDrops w (pendItems σ.log pend) (txn.delSelOf o)⌝`.
  - `txn.executeTxn.spec`: `(⌜isRead k⌝ ∨ leaseOwn …)` → `(⌜isRead k⌝ ∨ leaseOwnW … w)` in pre and post, plus the pure
    conjunct `isRead k = true ∨ WinOps w s0 r (mstate k) ops`.
  - `txn.txn.spec`: `(⌜ro⌝ ∨ leaseOwn …)` → `(⌜ro⌝ ∨ leaseOwnW … w)`, plus `ro = true ∨ WinOps w s0 r s0 branch`.
  - `txn.Txn.specSole`: `lessorUser γl L I` → `lessorUserW γl L I w` in pre and both posts, plus
    `⌜WinOps w (stateAfter log) (W64 log.length) (stateAfter log) (t.branch …)⌝`. `specRead` unchanged.
  - `txn.Put.spec`: `lessorUser` → `lessorUserW … w` (pre, three posts), plus `⌜winMove w I (txn.putItemsOf I o)⌝`.
  - `txn.DeleteRange.spec`: `leaseOwn γl L I` → `leaseOwnW … w` (pre, both posts), plus
    `⌜winDrops w I (txn.delSelOf o)⌝`.
  - `txn.checkLease.spec`, `checkPut.spec`, `checkTxn.spec`: `lessorUser γl L I` → `lessorUserW γl L I w` (passed
    through; `isTxnLessor`'s `Lookup` is at any window since step 3).
  - Callers: `txn/Results.lean` `txn_runTxn` (statement unchanged, at `none`: `winOps_none`); the applier's
    `applierV3backend.{Put,DeleteRange,Txn}` at `none` until step 6.
- **Step 5 (2026-11-17).** `txn/WinLemmas.lean`: `winOps_of_nodup`, `winOps_txn_of_nodup` (a run whose changes have
  distinct keys is within the window targeting the items after it). No statement thawed.
- **Step 6, the permits (2026-11-17).** Decided by etcd-grove-03 (`questions.md`, "Item 7b step 6 decision"): **premise
  strengthened; every client (the v3rpc handlers) discharges it by `check_gives_nodup` from `siblingSafeL`/
  `noFromKeyDelL`.** New `txn.txnKeysNodup t` (`WorkloadDefs.lean`: the run's change keys distinct at every sorted
  start state, as `txnShape`), with `txn.delsPresent_srvOps` and `v3rpc.txnKeysNodup_of_check` (`CheckShape.lean`; no
  new client premise: the handler's `checkIntervals`, `txnNoZeroEnd` and `siblingSafeL`). Old → new:
  `txnPermit` (`InvRequest.lean`), `txnPermitOn`, `txnPermitM` (`ReqOn.lean`): `… ∧ txn.txnShape t⌝` →
  `… ∧ txn.txnShape t ∧ txn.txnKeysNodup t⌝`. Closed result whose premise text is unchanged and gets stronger:
  `etcdserver/Results.lean` `txn_applied` (`txnPermit`). `ServerKVOn.txnPermitM_of_dep`'s shape hypothesis gains it.
- **Step 6, the apply thread's premise (2026-11-17).** Form (agent; `questions.md`, "rqShape's conjunct: forms"):
  `apply.rqOk`'s transaction arm `txn.TxnPreA log t ∧ putOk log` → `… ∧ txn.txnKeysNodup t` (internal: no `Results`
  statement mentions `rqOk`; producers `rqShape_txnL`/`rqShape_of_txn` discharge it from the permits).
  `txn.txnKeysNodup` moved to `txn/TxnRun.lean`.
- **F1-F3, F2 (2026-11-17).** Accepted by etcd-grove-03: `txn.isTxnLessor` gains the window-witness clause (now named
  `lease.winWitOk`): premise of the closed `txn_runTxn` and of `server_kv_backend`'s chain strengthened, text unchanged,
  discharged by `isTxnLessor_of_lessorInv` (`lease.win_wit`). `lessor.Revoke.spec`'s begin payload `winWit … -∗ auEnd`.
  F2: `txn.putAU/delAU/txnBeginAU` = `…W none`, the commit under `lease.winWit … w (pendItems σ₀.log pend) -∗`;
  `txn.Put/DeleteRange/Txn.spec` take the `W` forms; `txn.DeleteRange.spec` gains `lease.winWitOk (mvccLeases γ)`; the
  `winMove`/`WinOps` premises of `txn.Put.spec`/`Txn.specSole` move into the begin payloads (forms in `questions.md`).
- **The applier at a window (2026-11-17, in progress).** `AEnv.win`/`AEnv.Wt` (defaulted fields), `winTgt` in
  `putPre`/`deletePre`/`txnPre`/`revokePre`, `envAus`' end builder at `∀ w` with the token, `revokeClause` and
  `isApplyLessor`'s `Grant` at `∀ w` (forms in `questions.md`, "Item 7b F2 and the applier at a window: forms").

## 2026-11-16: the auth read contract per bucket, the write contract's sessions (auth-schema-srv A0)

- **Spec.** `auth.authReadTxOk` (trusted: given by `authSchemaSrv`, `authSchemaSnap`, `authSchemaBoot` through
  `authBackendOk`), `authReadTxLocked`, `authReadTxLockedFrom`, `auth.passwordChecked` (`CheckPassword.spec`'s post);
  `authBatchTxLk`/`authBatchTxLkR` (trusted likewise, through `authWBackendOkR`), `commitRevision.spec`.
- **Defect.** The read contract promised every `RLock` one recorded auth state; Go's `batchTxBuffered.Unlock` writes a
  step's puts back and releases the read lock before it commits the step's deletes, so a reader sees a step half
  applied (`notes/auth-schema-srv-refuted.md`, "Second refutation"). `passwordChecked` ("the revision of a recorded
  state that has the user") is false of Go for the same reason.
- **Evidence.** `nonissues/etcd-auth-readtx-delete-window-mixed-state/zz_authschema_window_test.go` (fails);
  `zz_authschema_perbucket_test.go`: `TestAuthSchemaReadPerBucket` (the store's admin steps; 0 per-bucket violations in
  three runs of ~10-13k steps and ~1.1-1.5M reads, ~13-17k reads of no single state, the old text's control) and
  `TestAuthSchemaReadMixedBucketSession` (a batch that puts and deletes in one bucket: readers see the bucket in
  neither state, ~33k times in 20 s: the per-bucket reading needs the write side's discipline).
- **Proposed change.** Q1 (a): `RLock` gives a view `BkView` (a state per bucket: `auth`, `authUsers`, `authRoles`),
  `authViewSnap(From)`: each recorded (at an index ≥ the lower bound), the users' index ≤ the `auth` bucket's; each
  read at its bucket's state (`authReaderOkV`); the latest clause (with the write token) one state, `BkView.uni st`.
  `passwordChecked`: the user in a recorded state and `rev` the revision of a recorded state not earlier. The write
  contract gains a session token `Sw : AuthSess → IProp` (puts and deletes never in one bucket in one session).
- **Decision.** Q1 (a) approved by the user 2026-11-16 via etcd-grove-02; the session discipline is what makes Q1 (a)
  true (reported at the A0 stop).

## 2026-11-16: the watch's annotated object is not expressible for the driver (k8s 7f-6 D)

- **Spec.** `store.Watch.spec`'s vocabulary (`Proof/k8s_io/apiserver/pkg/storage/etcd3/WatchDefs.lean`):
  `WatchSpec.annotate : Obj → Obj`, `watchContractOk`'s second conjunct (`AnnotateInitialEventsEndBookmark`'s post
  `S.objAt x (W.annotate o) rv`), `wevAt` (`S.objAt v.Object' (if e.ann then W.annotate e.o else e.o) …`); through
  them `New.spec`'s `storeWatchOk` (given `watchContractOk S W codec`).
- **Defect.** No `W : WatchSpec DObj` satisfies `watchContractOk driverSpec W codec`, so the driver can never produce
  the `storeWatchOk` that `store.Watch.spec` takes (the 7f-6 closed theorems could not be linked). The driver's
  `driverSpec.objAt` is `objAtD x o rv := ∃ p n, … ∗ p ↦ o.toObj n`, and `DObj.toObj` sets `Annotated' := false`
  (`DObj` has no annotation; every stored object is unannotated). Go's `AnnotateInitialEventsEndBookmark` on the
  driver's `*Obj` calls `SetAnnotations`, which sets `Annotated = true` (`examples/k8s/etcd3/k8setcd3.go:306-314`):
  the post `objAtD x (W.annotate o) rv` is false for every `annotate`. For the same reason `toWEvent` cannot give the
  bridge's `kWEvRel e w` (`KWatchBridge.lean`, `kToWEv`: `Annotated' := e.ann`) from `wevAt` for the annotated bookmark,
  the event `watchOk` checks the annotation of (`watchListOk`).
- **Evidence.** Code reading of the three definitions and the Go driver; found writing stage D's `toWEvent` spec.
- **Proposed change.** `WatchSpec` describes the annotated object by an ownership predicate instead of a function on
  bodies: `structure WatchSpec (GF) (Obj) where annAt : GoInterface → Obj → GoString → IProp GF` ("`x` holds the body
  `o`, annotated, at `rv`"); `watchContractOk`'s annotate conjunct posts `W.annAt x o rv`; `wevAt` reads
  `if e.ann then W.annAt v.Object' e.o rv' else S.objAt v.Object' e.o rv'`. The driver's `W`: `annAt x o rv := ∃ p n,
  ⌜x = mkOk (*Obj) p ∧ p ≠ null ∧ rv = rvStr n⌝ ∗ p ↦ { o.toObj n with Annotated' := true }`. Users: `WatchDefs`
  (3 places), `watchChan__transform`'s spec and proof (the bookmark), `New.spec` (the `W` binder's type);
  `store.Watch.spec`'s statement changes only in `W`'s type. No trust-base change.
- **Decision.** Accepted as proposed, decided by etcd-grove-02, 2026-11-16; made by the 7f-6 stage D agent on `k8s-7f6`
  (7f-5's landed proofs: bodies only).

## 2026-11-16: three more closed theorems over the file extension (decision A, landing `wal-lean`)

- **Specs.** `etcd_leaseN_adequate`/`etcd_leaseN_safe`, `etcd_leaseexpiryN_adequate`/`etcd_leaseexpiryN_safe`,
  `etcd_authN_adequate`/`etcd_authN_safe` (new on `lean` since the last merge, `523c2a5495`).
- **Defect.** As the 25 earlier ones: the bodied `fileutil`'s package initializer probes `F_OFD_GETLK` over
  `fsExt`, so `[idIssueExt]` (`TrivialExt.lean`) no longer has the extension the server's initialization needs.
- **Change.** As `putgetN`'s: the extensions are `[idIssueExt, fsExt]` (`lib/etcdstart/FsExts.lean`), one new
  premise `Hfs : Fs.FsInit (extLocal Fs.fsExt σ.world)`; every other premise and the conclusion unchanged.
- **Decision.** The user's decision (A) of 2026-11-15 for this class of change; listed for the user's review
  with the earlier 25.

## 2026-11-17: the backend's hook step keeps the tracked buckets' write buffer and kinds (auth-schema-srv A1)

- **Spec.** `backend.hookStep` (`Model2.lean`): in the hooks' contract `hooksSpec`/`hookFnSpec` (inside `isBackend`),
  in `BackendHooks.OnPreCommitUnsafe.spec`'s post and the exported `cindex_hook_backend`
  (`etcdserver/Results.lean:1068`, post `⌜backend.hookStep P st st'⌝`).
- **Defect.** None of Go; a gap of the model: the hook step left the tracked buckets' contents (`rbData`) but not what
  the write buffer holds for them, so a hook could buffer a put there (one it then deletes) that a later write-back
  shows readers; A1's read model over the tracked buckets (`notes/auth-schema-srv-a1-scope.md`, D2) needs it excluded.
- **Evidence.** The server's hook (`BackendHooks.OnPreCommitUnsafe`) writes `meta` only (`storage/hooks.go`), not a
  tracked bucket (`mvcc.KBReal.P`'s `RB`: the rest buckets).
- **Change.** Old: `... ∧ dlR P st'.dl = dlR P st.dl ∧ st'.win = st.win`. New: the same `∧ (∀ n i, P.BT.lookup n =
  some i → P.RB n = true → bkOf st'.W.bks i = bkOf st.W.bks i) ∧ (∀ n, P.RB n = true → st'.tk n = st.tk n)` (`tk` the
  new ghost field `BSess.tk`, the session's bucket kinds). Stronger only: as a post (`cindex_hook_backend`,
  `OnPreCommitUnsafe`) it says more; as the hook's obligation it asks more of the hook, which the server's meets.
- **Decision.** Accepted by etcd-grove-03 (2026-11-17, A1 Scope decision 4); the user to be told by etcd-grove-03.
- **Addendum (A1.4, 2026-11-17, form decided by the agent, reviewed at checkpoint).** One more conjunct in `trkKept`:
  `∧ st'.cw = st.cw` (`cw` the new ghost field `BSess.cw`, the claimed buckets written through a claimed part). Same
  direction (stronger as a post, more asked of a hook: the server's writes `meta` through an unclaimed part, which
  keeps `cw`). Needed by `unsafeCommit`: the commit after the hook needs every claimed bucket still idle (or, from
  A1.5, handed to `Unlock`'s accessor), and the hook's batch lock is in the client-facing mode, which allows claimed
  writes inside the hook's window (`cwOk`).

## 2026-11-17: a nested auth message's size cache in an invariant, its `state` not held (auth-schema-srv A3)

- **Specs.** The predicates `auth.userOptsIs` (and through it `auth.userOptsAt`), `auth.ownPermW`, `auth.ownPermS`
  (`auth/Buckets.lean`); through them the trusted `proto.UnmarshalUser`, `proto.MarshalIRR`,
  `pbutil.MustUnmarshalMessage`, the gRPC models of `AuthUserAddRequest`/`AuthRoleGrantPermissionRequest`
  (`PerTypeAuth.lean`), and the exported `v3rpc.userAdd_end_to_end_on` (`api/v3rpc/Results.lean:794`, premise
  `auth.userOptsAt o b`; its only linked caller, `Results.lean:959`, still goes through).
- **Defect.** The predicates held the nested message's whole struct `↦□`, its `sizeCache` and `state` included: false
  of Go (`proto.Marshal` of a message holding it stores the nested size caches; `String()` and any `ProtoReflect` store
  a nested `state`), so no spec of `Marshal` (`proto.MarshalUser`/`MarshalRole`, A3) could be stated over them, and
  `MarshalIRR`'s precondition held read-only cells the call writes.
- **Evidence.** `examples/authpbmarshal/` (`TestMarshalWritesNestedSizeCache`, `TestStateWrites`,
  `TestConcurrentSharedNested`; the attack's `TestNestedOnlySizeCache`, `TestConcurrentEverything`); review
  `notes/axiom-review/auth-a3-marshal.md`; Draft `notes/auth-schema-srv-a3-draft.md` §1-§4.
- **Change.** Old: `o ↦□ {state' := st, NoPassword' := b, unknownFields' := uf, sizeCache' := sc} ∗ uf ↦*□ u` (and
  likewise the `Permission` of `ownPermW`/`ownPermS`, `ownPermW`'s unknown-field bytes not held). New: each wire field
  `↦□` (`NoPassword`, `unknownFields` with its bytes; `PermType`, `Key`, `RangeEnd`, `unknownFields`, with
  `ownPermW` now holding `∃ ub, uf ↦*□ ub`), `inv pbSizeCacheN (∃ sc, sizeCache ↦ sc)`, no `state`.
  `userAdd_end_to_end_on`'s premise text is unchanged; its meaning moves: old, the request's `Options` whole struct
  read-only; new, its wire fields read-only and its size cache in an invariant. Incomparable; both follow from a
  freshly allocated or decoded message, which is what gRPC's decoder and a client's literal give.
- **Decision.** Accepted by etcd-grove-03 (2026-11-17, A3 decisions 1-3, after the independent attack).

## 2026-11-17: the auth realization's premise hands out one reader ticket fewer (auth-schema-srv A6.1b)

- **Spec.** `authSchemaSrv` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/AuthSrv.lean`; trusted text, the closed
  auth theorems' named hypothesis `hD22`, discharged at A7).
- **Defect.** Not realizable as stated over the backend's specs: its write contract's reads (`authBackendReads`:
  `GetUser`, `GetRole`, `GetAllUsers`, `{{ T ∗ authOwn M hs }}`) take no reader ticket, while schema's code runs
  `ReadTx().RLock()`, which takes a reader slot (`backend.readTx.RLock.spec`'s `rdTok`); the realization's slots are
  the store's share `authRdSlots` (`backend.authRdN` of them) and the premise handed out `authRdN` tickets, each of
  which may be in use concurrently with the apply thread's read: `authRdN + 1` readers on `authRdN` slots.
- **Evidence.** questions.md "A6.1b" (the count); `RdPool.lean` (`rdAuth`: exactly `authRdN` `rdTok`s); the server
  never used the `authRdN`-th ticket (`AuthSrv.lean`, `srv_auth_tp_on`'s proof dropped it: `authRdSupply` is
  `authRdN - 1` copies, the auth applier reading with the write token).
- **Change.** Old: `([∗list] _x ∈ List.replicate backend.authRdN (), R)`. New: `([∗list] _x ∈ List.replicate
  (backend.authRdN - 1) (), R)`; the realization keeps one slot for the write token's reads (exchanged against `T`,
  exclusive). The premise promises less, so the closed theorems taking it are stronger; their text is unchanged.
  `authSchemaSnap`'s text has no ticket count (the boot's tickets work on every later backend): unchanged.
- **Decision.** Option (b), decided by etcd-grove-03 (2026-11-17), after the supply check: `authRdSupply`
  (`authRdN - 1` plain copies), `newAuthStore_on` (`N = authRdN - 1`), the server's 66: no consumer short.

## 2026-11-18: the auth realization's boot write contract takes the unset hook (auth-schema-srv A6, fix (A))

- **Spec.** `authSchemaSrv` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/AuthSrv.lean`; trusted text, the closed
  auth theorems' named hypothesis `hD22`, discharged at A7).
- **Defect.** False (`notes/auth-schema-srv-refuted.md`, third refutation): the boot write contract (persistent, at
  `authWTok γc`, hook `P f` chosen at boot) outlives the unset hook, which the constructor's wand gave back; a
  client that sets a panicking hook and calls the contract's `Lock` (schema: `LockInsideApply`, which runs the
  hook) gets a no-panic triple of a panicking call.
- **Evidence.** `batch_tx.go:113-120` (`LockInsideApply` runs `txPostLockInsideApplyHook`);
  `backend.batchTxBuffered.LockInsideApply.spec` takes `plHookAt γ dq f`; questions.md "A6 STOP".
- **Change.** Old: `authWBackendOkR … P f (authWTok γc) Wb`; `{{ authWTok γc ∗ Wb }} CreateAuthBuckets {{ authWTok γc
  }}`; the token `authWTok γc` handed out; `(Post -∗ bOpen d.γB qo ∗ plHook d.γB func.nil)`. New: at `T_b :=
  authWTok γc ∗ plHook d.γB func.nil` (the contract, the triple, the token handed out); `(Post -∗ bOpen d.γB qo)`.
  The premise is unchanged (still takes `plHook d.γB func.nil`). The contract now promises its `Lock` only to the
  holder of the unset hook; the hook comes back with the token rather than after `Post`. Server: passes `T_b` to
  `newAuthStore_on` and splits the token it gets back; `authApplyResPre` (internal) names the schema auth backend
  (`ablOn`) in place of the boot contract, `authApplyResB_of_pre` taking the contract at the frozen hook.
- **Decision.** Fix (A), decided by etcd-grove-03 (2026-11-18); for the A7 trusted-text list.

## 2026-11-18: the auth lend takes a revision of at least 1; the snapshot clause takes `permKeysOk` (auth-schema-srv A6, STOP 2)

- **Spec.** `authBkLend` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/AuthBkHook.lean`; trusted text, in both
  `authSchemaSrv` and `authSchemaSnap`) and `authSchemaSnap` (`AuthSnapKit.lean`; trusted text).
- **Defect.** (L) False (`notes/auth-schema-srv-refuted.md`, fourth refutation): `authSchemaSrv` hands out the lend at
  boot, before the auth buckets exist or hold a revision; its law promises `authBucketsAt bootState r` (which needs the
  `authRevision` key) of empty buckets; a client lends at `[bootState]` and runs `backend.Snapshot` with the lend's
  `RL`, whose post then claims it of the real data. (P) `authSchemaSnap` is not realizable as stated: the read
  contract's views need `authStateAt` (with `permKeysOk`) of the snapshot's state, which neither `authLockI st` nor
  `authBucketsAt st r` gives.
- **Evidence.** `backend.backend.Snapshot.spec` (the observation's `Q` of the committed data); a fresh backend has
  no auth bucket before `CreateAuthBuckets`; `auth.authStateAt` (`Model.lean`); questions.md "A6 STOP 2".
- **Change.** (L) `authBkLend`'s clause takes `⌜1 ≤ st.revision⌝` after `⌜hs.getLast? = some st⌝`; the consumer
  (`srvAuthApplyResB_lend`) discharges it from `bump bootState` and the monotone revision. (P) `authSchemaSnap` takes
  `⌜auth.permKeysOk st⌝` after `⌜authBucketsAt st r⌝`; its caller discharges it from `SnapAuthRecover.histWf`. Both
  ask less of the realization (weaker hypotheses).
- **Decision.** (L-rev) and (P2) approved by etcd-grove-03 (2026-11-18); for the A7 trusted-text list with fix (A).

## 2026-11-17: `proto.Marshal.spec` (KeyValue) -- the encoding's length unstated (S1b)

- **Spec.** `Spec/google_golang_org/protobuf/proto/Marshal.lean` (`proto.Marshal.spec`, a trust-boundary axiom).
- **Defect.** `mvcc.kvEncode` is opaque and the spec said nothing of its length, so no proof could show an
  entry mvcc writes (`revBytes`, `kvEncode kv`) within bbolt's `bboltEntryMax`, which the proved
  `Bucket.Put` takes (stage S1b of `notes/bbolt-integration-plan.md`).
- **Evidence.** `storeTxnWrite.put`/`delete`'s `UnsafeSeqPut` (`keyPutOk`'s new entry bound).
- **Change.** The post gains `⌜(mvcc.kvEncode kv).length ≤ kv.key.length + kv.value.length + 128⌝`: protobuf's
  wire format, six fields each a one-byte tag and a varint of at most 10 bytes (66 bytes of framing).
- **Decision.** Approved by the coordinator (2026-11-17, a true length fact); applied on `bbolt-putbound`.

## 2026-11-17: `schema.MustUnsafeSaveConfStateToBackend.spec` -- the JSON's length unstated (S1b)

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/storage/schema/MustUnsafeSaveConfStateToBackend.lean` (axiom).
- **Defect.** Its callback took any bytes, so the hook's put of the conf state could not be shown within
  `bboltEntryMax`.
- **Evidence.** `BackendHooks.OnPreCommitUnsafe`'s put (`batchTxBuffered.UnsafePut`'s new entry bound).
- **Change.** Premise `storage.csOkN n cs` (nil, or read-only with at most `n` ids); the callback gets
  `⌜vb.length ≤ 25 * n + 128⌝` (JSON of a `ConfState`: `null`, or four `omitempty` id lists and `auto_leave`,
  at most 86 bytes of names and punctuation, each id at most 20 digits and a comma). The hooks keep the
  bound (`csInv`: `csOkN csIdMax`, `csIdMax = 2 ^ 20`, the server's voters' bound `srvMemOk`).
- **Decision.** Approved by the coordinator (2026-11-17); applied on `bbolt-putbound`.

## 2026-11-17: `etcdKeyMax` -- `2 ^ 27` let a key and a value pass a bbolt entry (S1b)

- **Spec.** `Proof/go_etcd_io/etcd/cache/v3/EtcdModel.lean` (`etcdKeyMax`, in the statements of the client
  model's laws `etcdState_keys`/`etcdState_vals` and of k8s's and the client's specs).
- **Defect.** A key and a value of `2 ^ 27` bytes each, encoded, pass `bboltEntryMax = 2 ^ 28`.
- **Evidence.** mvcc's put (`storeTxnWrite.put`'s entry bound).
- **Change.** `2 ^ 27 - 2 ^ 19`, the bound the request check gives (`etcdMaxRequestBytesOk`:
  `MaxRequestBytes + 2 ^ 19 < 2 ^ 27`). Stronger client-side facts, the same proofs; the coordinator had
  proposed sum bounds (`k + v ≤ n`) in `ChPutsLe`/`irrPutsLe`/`TxnOp.putsLe` and `MarshalIRR`'s statement,
  which this replaces: no axiom statement and no definition but this constant changes.
- **Decision.** Applied on `bbolt-putbound` (2026-11-17); for the coordinator's review.

## 2026-11-17: `zap.Logger.Panic.spec` (and the mvcc `keyIndex` panics) -- a panic value no Go program raises

- **Spec.** `Spec/go_uber_org/zap/Logger__Panic.lean` (`zap.Logger.Panic.spec`, the axiom
  `zap.Logger.Panic.wp_proof`) and the plan's `SpecPlan/Spec/go_uber_org/zap/Logger__Panic.lean`; through
  it, the panics of `Spec/go_etcd_io/etcd/server/v3/storage/mvcc/keyIndex__{put,get,tombstone,restore,
  restoreTombstone}.lean`.
- **Defect.** False of the Go code: the post `r = PanicV #msg` is a panic with the bare string. Go's
  `panic(x)` (Perennial's `go.panic`, `wp_panic`) panics with the interface value,
  `PanicV #(interface.mkOk go.string #msg)`; zap's `WriteThenPanic.OnWrite` does `panic(ce.Message)`. The
  `keyIndex` specs inherit the bare string from it.
- **Evidence.** The reference implementation of zap in mit-pdos/etcd-refimpl (`Refimpl/go_uber_org/zap/`,
  `36ef0d5`) can meet the spec only with GooseLang's `Raise msg`, which no Go source translates to; with
  `panic(msg)` the proof fails at the final equality. `wp_panic` (Perennial, `Golang/Theory/Defer.lean`).
- **Second defect (same spec).** Its premise `⌜l ≠ null⌝` (kept by premise fixes 6, D4) admits loggers
  for which the axiom is false of zap v1.28.0 (`logger.go:283-357`, `terminalHookOverride`): a zero
  `&zap.Logger{}` panics with a nil-dereference runtime error (`log.core.Check` on a nil core), not
  `msg`; a logger built with `WithPanicHook(h)` for an `h` that returns makes `Panic` return normally.
  D4's reason (only a `recover` that inspects the value tells the panics apart) does not cover the
  second.
- **Proposed change.** `⌜r = PanicV #(interface.mkOk go.string #msg)⌝` in both zap specs; the same value
  at each `keyIndex` panic (`PanicV #(interface.mkOk go.string #(go!"…"))`). The premise `zapLoggerOk l`
  (as `Debug`/`Info`/`Warn`/`Error`/`Check`/`Fatal` have since premise fixes 6), and `zapLoggerOk lg` in
  place of `⌜lg ≠ null⌝` in `keyIndex.{put,get,tombstone,restore,restoreTombstone}` and
  `treeIndex.unsafeGet`; their callers have it from `isTreeIndex` (`#Hlgnn`). No trust-base change (the
  same axiom, restated). The plan's spec already has the premise (`isLogger l`).
- **Decision.** Accepted (the user, 2026-11-17: "fix the axioms ... and the proofs above that axiom");
  made on branch `zap-panic-iface`.
## 2026-11-17: raft's `Ready` hands out a canonical hard state (wal-link L1b, option (a))
- **Specs.** `raft.hardState.spec`; `RawNode.readyWithoutAccept.spec`, `RawNode.Ready.spec` (and its traced triple);
  the node API's `readyRest` (the post of `node.Ready`'s and `isReadyChan_recvAu`'s `Ready`), and the internal
  predicates carrying a `Ready`'s hard state (`ownRawNodeReady`, `readyData`, `freshOk`, `staleOk`,
  `ownRawNodeReady_abandon_keep`'s post).
- **Defect.** The WAL's state records hold protobuf-go's bytes of the hard state's wire content; `hsRO` leaves the
  unknown fields and the cells' presence free, so the bytes are not a function of the model and the WAL's crash
  invariant (over a model marshaller) cannot hold the server's records (`notes/wal-link-handoff.md`, "L1b by (iii)").
  Go's `r.hardState()` builds all three cells and no unknown fields (raft.go:504-510; its proof already showed it,
  `raft__hardState.lean`), and a `Ready`'s `HardState` is that pointer or `nil`.
- **Change (stronger posts only, no premise added).** `raft.hardState.spec`: post `hsRO p hs` → `hsROC p hs` (new,
  `InvPb.lean`: `hsRO` with the cells set and no unknown fields; `hsROC_hsRO`). `RawNode.readyWithoutAccept.spec`,
  `RawNode.Ready.spec`: post `"#Hhard" ∷ hsOpt rd.HardState' h` → `"#Hhard" ∷ hsOptC rd.HardState' h` (new,
  `InvPbLog.lean`: `nil` and zero, or `hsROC`; `hsOptC_hsOpt`). `readyRest` (`InvNode.lean`, `InvApi.lean`):
  conjunct `hsOpt rd.HardState' h` → `hsOptC rd.HardState' h`. Clients convert with `hsOptC_hsOpt` (kv, kvreconf,
  kvdurable, the server's `InvRaftNode`); premises unchanged (`acceptReady`, `IsEmptyHardState`, `MustSync`,
  `SetHardState` still take `hsOpt`). No closed statement's text changes; no trust-base change.
- **Decision.** Decided by etcd-grove-03, 2026-11-17 (conditions: no premise added, no closed etcd/k8s statement text
  changed, RaftTla regenerated); made by the wal-link agent on `wal-link`.
## 2026-11-19: the snapshotter's directory per execution (`isSnapshotter ss sd`; wal-link)
- **Specs.** `snap.Snapshotter.{DBFilePath,SaveDBFrom,ReleaseSnapDBs}.spec` (axioms), `storage.storage.Release.spec`,
  `isWalStorage`'s Release law and `rnNewStorageOk`, `storage.OpenSnapshotBackend.spec`, `EtcdServer.applySnapshot`'s
  `specSnapM`, `rafthttp.{Transport.Start,newSnapshotHandler}.spec`, `snapHandlerOk`, `bootstrappedRaft.newRaftNode.spec`;
  the vocabulary `snap.isSnapshotter`, `snap.snapDBPath`, `snapDirInv`; the bootstrap contracts' `bootOk`/`bootOkR`.
- **Defect.** `snap.snapDBPath : Loc → w64 → GoString` was opaque and pinned per run by `bootOk`'s `Hssp`: across runs
  every member's paths had to be one function, so the members' exclusive name claims (`Hsfree`, S5; `Hpath`, B1)
  collided and the multi-member boot premise was unsatisfiable (`notes/snapdir-crossworld.md`).
- **Evidence.** /shared/tmp/wallink/attack-b1.md §3 (the B1 attack).
- **Change.** `isSnapshotter ss sd` holds the `dir` field's cell `snapDirAddr ss ↦□ sd` and `⌜∃ dd, sd = snapDirOf dd⌝`;
  `snapDBPath sd i := sd ++ "/" ++ snapDBName i` (a definition); every spec over `sd`. Converges with `SpecPlan`'s
  `snap/Api.lean` (`isSnapshotter ss sd`, paths `dbPathOf sd i` over the directory).
- **Decision.** Approved by the user, 2026-11-19, via etcd-grove-03; made on `wal-link`.

## 2026-11-18: the batch lock's share of the auth history carries the states' permission keys (auth-schema-srv A6, STOP 3)

- **Spec.** `auth.authLockQ` (Model.lean), through `authLockI`: `authSchemaSrv`'s premise `authLockI (.on γa) bootState`,
  the write contract `authBatchTxLkR`'s `Lock` (gives it) and `Unlock` (takes it), `authSchemaSnap`'s lock share.
- **Defect.** Unprovable as stated, not false: at the write contract's `Unlock` the realization holds only the lock's
  quarter of the history; the write-back moves the auth buckets to the session's state `st`, which the invariant must
  record (`authStateAt`, which includes `permKeysOk st`, as the read contract's views hand it to readers), and nothing
  gives `permKeysOk st` (the quarter carried none; `roleEncode` opaque; `UnsafePutRole` allows an empty key).
- **Evidence.** `questions.md` "A6 STOP 3"; the store's history carries the fact (`authHist`, `authHistHalf`).
- **Proposed change.** `authLockQ γa hs := monoListAuthOwn γa.hist ¼ hs ∗ ⌜∀ st ∈ hs, permKeysOk st⌝` (P1'). Every
  producer goes through `authHist_split`; independent read-only check: no producer lacks the fact, nothing new for a
  client against the four forbidden laws. P2 kept (now redundant).
- **Decision.** Approved by etcd-grove-03, 2026-11-18 (on the A7 list); made on branch `auth-schema-srv`.

## 2026-11-19: `GetAllRoles` lists every role only below the range's implicit limit (auth-schema-srv A6, STOP 4, F-roles)

- **Spec.** `auth.rolesOut` (InvAuth.lean; the trusted write contract's `GetAllRoles` clause, `auth.authBackendReads`) and
  `auth.roleListOut` (Reads.lean; the post of the exported `auth.authStore.RoleList.spec`).
- **Defect.** Unprovable as stated: both listed every role of the state (`n ∈ names ↔ role ∧ roleListed n`). schema's
  `unsafeGetAllRoles` ranges with limit `-1`, which the backend's cursor reads as at most `2^63 - 1` entries
  (`backend.cursorRange`), and nothing bounds a recorded state's roles (the snapshot clause installs any state).
- **Evidence.** `questions.md` "A6 STOP 4"; `schema.rolesRangeEnts`, `mvcc.cursorRange_window`.
- **Proposed change.** `auth.rolesListed names st`: the names each once, each a role of `st` that `roleListed`, and every
  such role when `names.length < 2^63 - 1` (R-c); both texts use it. Weaker only in states with `2^63 - 1` or more roles.
- **SpecPlan.** W0's model answers `.roleList` with every role (`SpecPlan/Spec/go_etcd_io/etcd/api/v3/Model.lean`, ~l.1262),
  stronger than the code in two ways (F3's `0xff` names, this cap); not changed here (a SpecPlan entry for convergence).
- **Decision.** Approved by etcd-grove-03, 2026-11-19 (on the A7 list for the user); made on branch `auth-schema-srv`.

## 2026-11-19: `schema.authBucketsAre` holds a role's permissions in the state's order (auth-schema-srv A6, STOP 5, F-order)

- **Spec.** `schema.authBucketsAre` (etcdserver/InvAuthBackend.lean), through `authBucketsAt` (ImageOn.lean) in the trusted
  `authBkLend` (AuthBkHook.lean), `authSchemaSnap`'s premise (AuthSnapKit.lean) and the image certificates.
- **Defect.** False of ordinary runs: its roles clause said `st.roles.lookup n = some rr.toRole`, the bucket's record exactly
  the recorded state's role. Go's `RoleGrantPermission` appends and `sort.Sort`s by key (`server/auth/store.go:844-845`), the
  model's `grantPerms` (Steps.lean:222) appends: grant key `b` then `a`, the history says `[b, a]`, the bucket `[a, b]`. The
  write contract (`UnsafePutRole`) already allows a permutation; so the realization cannot prove `authBkLend` (the fifth
  refutation of `authSchemaSrv`'s text, `notes/auth-schema-srv-refuted.md`).
- **Evidence.** `questions.md` "A6 STOP 5" and its survey.
- **Proposed change.** (O-a) up to permutation: `∃ ps, st.roles.lookup n = some ps ∧ rr.toRole.Perm ps` (as `rolesAt`).
  (O-b, a sorting model) is not viable (Go's sort is unstable, equal keys); (O-c, a nondeterministic model order) is larger.
- **Decision.** (O-a), decided by etcd-grove-03, 2026-11-19 (on the A7 list for the user); made on branch `auth-schema-srv`.

## 2026-11-19: the auth records' size: the realization cannot meet `UnsafePut`'s entry bound (auth-schema-srv port, P5)

- **Spec.** The schema write contract's `UnsafePutUser`/`UnsafePutRole` clauses (`auth.authBatchTxLk`, `auth.authBatchTxLkR`,
  InvAuth.lean; inside `authSchemaSrv`'s text) and `authRecordsFit` (InvBoot.lean, opaque; a premise of
  `NewAuthStore`'s axiom, `NewServer.spec`, `NewServerR.spec` and the closed theorems' `Haf`).
- **Defect.** Since bbolt-integrate, `backend.batchTxBuffered.UnsafePut.spec` takes `kb.length + vb.length ≤
  bbolt.bboltEntryMax` (2^28). The realization's `lk_put` (AuthRealWr) puts `userEncode ur`/`roleEncode rr`, whose size
  neither the contract (key bounds only) nor `authSmall` (roles and permissions at most the revision, ≤ 2^61 + 2^48)
  bounds; `authRecordsFit` is opaque (no law). Known runtime finding: `nonissues/etcd-auth-record-too-large-fatal.md`.
- **Evidence.** Full timed build 20261119-190055-1577997 (`AuthRealWr.lean` l.1209, 1260); `questions.md` "BLOCKER
  (2026-11-19 h)".
- **Proposed change.** The user's option (1): the put clauses take `⌜name.length + enc.length ≤ bboltEntryMax⌝`;
  `authRecordsFit` gets content as a bound on the auth state the store keeps (a size field in `authSmall`, kept by every
  writer). Its concrete form: pending (questions.md "Option (1): concrete form").
- **Decision.** Option (1) chosen by the user, 2026-11-19, via etcd-grove-03.
- **Decision, revised.** Route (d') chosen by the user, 2026-11-19, via etcd-grove-03 (in place of option (1), whose
  parameterless content would have been false): the goosed bbolt fork's `Put` refuses an entry above `2^28` bytes
  (3f8520bd, branch `goose-lean-entrymax`, with a Go test); `bbolt.Bucket.Put.spec` in place (the size premise dropped,
  an oversized-error branch); `backend.batchTx.unsafePut`/`UnsafePut`/`UnsafeSeqPut` drop the premise and their posts
  say the entry was within the bound (else `lg.Fatal`); `batchTxBuffered.UnsafePut`/`UnsafeSeqPut` drop the premise.
  `authRecordsFit` and the schema contracts unchanged; A7 stays "only `hD22` removed".

## 2026-11-20: the error-free open/rename specs need the paths to fit (wal-fsfix merge of lean 94ea36b029)

- **Spec.** `Fs.wp_osOpenCreateSNE`, `wp_osOpenFileSNE`, `open_failure_eintr`, `wp_osRenameFileSNE`
  (`GooseLang/Ext/Fs/NoErrSpecs{OpenFile,Rename}.lean`) and the specs above them (`os.OpenFile.specCreateS`,
  `os.Rename.spec`, bbolt's `Open.spec`, the backend's glue, the server's snapshot backend).
- **Defect.** They build `IoCovers "Open"/"Rename"` for any path; since the user's A1 decision (2026-11-19)
  `NoIoErr` covers only paths that fit (`PathFits`: under 4096 bytes, no component over 255), so the specs are
  unprovable on wal-fsfix: a path call on an over-long path may fail with `ENAMETOOLONG` (`TestNoIoErrNameTooLong`).
- **Evidence.** The merge's build (2026-11-20): `NoErrSpecsRename.lean:214`, `NoErrSpecsOpenFile.lean`.
- **Proposed change.** `PathFits` premises on the four lemmas; the shared-mode name claims carry `PathFits path`;
  error arms `¬ FsNoErr ∨ ¬ PathFits p`; a bound on the member's data directory in `bootCfgFresh`, discharged in
  the examples from the member name (≤ 200 bytes).
- **Decision.** Option 2, the user, 2026-11-20, via etcd-grove-03; flock left to `NoMapLockErr` the same day.

## 2026-11-20: `checkMembershipOperationPermission` says nothing of its error's message (auth-mediation M2)

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__checkMembershipOperationPermission.lean`
  (post `adminOutC`); the membership contracts' handler answers `memChkAns`, `memCfgAns`
  (`MemberContracts.lean`).
- **Defect.** `PromoteMember` labels `learnerPromoteFailed` with `err.Error()`, which panics unless valid UTF-8;
  the guard's error carried no message fact (`adminWhy` is `True` with auth off), nor did the contracts' errors.
- **Evidence.** The proof of `EtcdServer.PromoteMember` (auth-mediation M2, 2026-11-20).
- **Proposed change.** The guard's post gains `authErrVarIs err` (its errors are `AuthInfoFromCtx`'s and
  `IsAdminPermitted`'s auth variables, `nil` with auth off; their messages are `auth.authErrMsgs` literals,
  `errMsgP_of_authErrVarIs`); the contracts' error answers gain `v3rpc.errMsgP err utf8Valid`.
- **Decision.** Decided by etcd-grove-03, 2026-11-20 (a stronger post on a proved spec).

## 2026-11-20: `EtcdServer.MemberList.spec` holds only with auth off (auth-mediation M2, found)

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__MemberList.lean` (and so
  `ClusterServer.MemberList.spec`), premise `isServerReq s E ρ`, which includes `⌜E.authOn = false⌝`.
- **Defect.** The client port's MemberList row (authenticated class) rests on it, but with auth on the spec
  says nothing: its guard's verdict (`authedRes`) is only stated for an auth-off server. `EtcdServer.Compact.spec`
  takes the same premise (its row's guard, `AuthAdmin.isPermitted`, is a separate spec, so that row is not
  affected the same way).
- **Evidence.** Reading the premise while writing the handler's spec (auth-mediation M2, 2026-11-20).
- **Proposed change.** Restate over `isServerReqM E.authOn`/`isServerReadM E.authOn` (as `EtcdServer.Range`),
  the proof taking the fields through `srvReqFieldsAtM`/`srvReadFieldsAtM`; then the row can be `e2e`.
- **Decision.** 2026-11-20, decided by etcd-grove-03 (a stronger proved spec: its premise generalized):
  restated IN PLACE (no twin) over `isServerReqM E.authOn`/`isServerReadM E.authOn`, the read's dependency
  at `kvStM E.authOn` (as `EtcdServer.Range`); `ClusterServer.MemberList.spec` the same; the row raised to
  `e2e` with the handler's spec in its specs.

## 2026-11-20: `grpclog.SetLoggerV2` panics on a component logger (prove-grpcsmall)

- **Spec.** `grpclog.SetLoggerV2.spec` (`Spec/google_golang_org/grpc/grpclog/SetLoggerV2.lean`), a trust-boundary axiom.
- **Defect.** Precondition `True` for any `l`; grpc v1.84.0's `SetLoggerV2` (`grpclog/loggerv2.go:35-41`) panics when `l`
  is a `*componentData`, which the exported `grpclog.Component` returns.
- **Evidence.** Code reading of the pinned grpc; `notes/axiom-review/setloggerv2.md`.
- **Proposed change.** `l : GoInterface` with the premise that its dynamic type is not `*componentData`; the one caller
  (`etcd3`'s `init`) discharges it from the `klogWrapper` conversion, whose axiom now names the interface it returns.
- **Decision.** Applied (prove-grpcsmall, 2026-11-20; a weakening of the axiom, the caller's obligation discharged).

## 2026-11-20: `v3rpc.isClientCtxErr` calls `status.FromError` without its premise (prove-grpcsmall)

- **Spec.** `v3rpc.isClientCtxErr.spec` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/isClientCtxErr.lean`), an axiom.
- **Defect.** Holds for any `err`; with `ctxErr == nil` the body calls `status.FromError(err)`, which calls `err.Error()`:
  an error whose `Error()` panics makes it panic. `status.FromError.spec` requires `statusErrOk err` and a stable `Error()`.
- **Evidence.** Code reading (`util.go`); `notes/axiom-review/setloggerv2.md`.
- **Proposed change.** Premise `⌜ctxErr ≠ nil⌝ ∨ statusErrOk err`. The receive-error callers have `statusErrOk`; the
  send-error callers (`sendLoop`, `leaseKeepAlive`) have only `streamErr` from `srvStreamIs`'s `Send`, which would have to
  carry `statusErrOk` too (true of grpc, but an extension of the trusted server model's assumption).
- **Decision.** Open: recorded only (the brief's "skip if discharging is hard"). Then applied by prove-grpcext
  (2026-11-20, next entry), with the spec plan's unconditional form (`errView err` there, `statusErrOk err` here).

## 2026-11-20: `isClientCtxErr` proved; the server stream's `Send` errors are status errors (prove-grpcext)

- **Spec.** `v3rpc.isClientCtxErr.spec`; the trusted server stream `srvRawStreamIs` (`Proof/google_golang_org/grpc/
  InvGrpcStream.lean`), its `SendMsg` clause, and the derived `srvRawStreamIsW`, `srvStreamIs`.
- **Defect.** The previous entry: `isClientCtxErr` had no premise and `FromError` needs `statusErrOk`; a send error had
  only `streamErr`.
- **Evidence.** grpc v1.84.0 `stream.go:1808-1860`: `serverStream.SendMsg` returns `prepareMsg`'s errors (`encode`'s and
  `compress`'s `status.Errorf`), `status.Errorf(codes.ResourceExhausted, ...)` for an oversized message, or
  `toRPCErr(ss.s.Write(...))`, which passes `io.EOF` through and makes `*status.Error`s of the rest (`rpc_util.go`); the
  same errors `RecvMsg` returns, for which the model already promised `statusErrOk` (premise fixes 7,
  `examples/premisefix/ctxvalue` `TestRealStreamErrors`). grpc-prometheus's `monitoredServerStream.SendMsg` and etcd's
  `serverStreamWithCtx` return the wrapped stream's error unchanged.
- **Proposed change.** `statusErrOk err` in `srvRawStreamIs`'s `SendMsg` error branch (a strengthening of the trusted
  model's promise, justified above) and in the derived predicates; `isClientCtxErr` takes `statusErrOk err` (as the spec
  plan's `errView err`); its callers (`watchServer.Watch`, from `recvLoop`'s post; `sendLoop`, `leaseKeepAlive`, from
  `Send`'s and `Recv`'s) pass it. `isClientCtxErr` translated (`v3rpc.toml`) and proved over `status.FromError`'s spec and
  `strings.HasPrefix`/`HasSuffix`: its axiom goes.
- **Decision.** Applied (prove-grpcext, 2026-11-20).

## 2026-11-20: grpc's generic stream wrappers relate their Lean types to their Go types (prove-grpcext)

- **Spec.** `grpc.Generic{Client,Server}Stream.{Send,Recv,Context}.spec`, `GenericClientStream.CloseSend.spec`
  (`Spec/google_golang_org/grpc/Generic*Stream__*.lean`), axioms until this change.
- **Defect.** Each quantified over the Lean types `V`, `W` of the wrapper's points-to (`structFieldRef
  (GenericClientStream V W) ...`) with nothing relating them to the Go types `T`, `U` of the method: the body's field access
  (`StructFieldRef (GenericClientStream.ty T U)`) is at `structFieldRef` of the Lean type that represents the Go type
  (`TypeRepr`), so for unrelated `V`, `W` the precondition's cell is not the one the body reads. And `Send`'s premise was the
  wrapped `SendMsg`'s WP for any postcondition, while the body returns its result through its named `error` result (a typed
  store and load).
- **Evidence.** The proofs (`Proof/google_golang_org/grpc/Generic*Stream__*.lean`, over the bodies the pinned Goose now
  emits for the generic types' methods).
- **Proposed change.** `[TypeRepr T V] [TypeRepr U W]` (with their `ZeroVal`s); `Send`'s premise's postcondition
  `v, ∃ err : GoInterface, ⌜v = #err⌝ ∗ Φ v` (as `Recv`'s already was). The two users (`srvStreamIs_of_raw`,
  `cliBidiStreamIs_of_raw`) take the instances, which their callers (the generated handler, the watch and keep-alive stubs)
  have for the messages' types; their `SendMsg` triples give `error` values.
- **Decision.** Applied (prove-grpcext, 2026-11-20): the seven axioms are theorems.

## 2026-11-20: `snap.Message.GetTo` takes raftpb's initialization (prove-grpcsmall)

- **Spec.** `snap.Message.GetTo.spec`, an axiom until this change.
- **Defect.** Not false, but unprovable: the body is raftpb's promoted getter, whose spec needs `isPkgInit raftpb` and the
  raft message's content, neither of which `msgIs` held.
- **Evidence.** The proof (`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/snap/Message__GetTo.lean`).
- **Proposed change.** `isPkgInit raftpb` in the precondition (the one caller, `sendMergedSnap`, gets it by `iPkgInit`);
  `msgRO` keeps the raft message's read-only content (`∃ st, msgOwn ml □ st`), which `NewMessage`'s precondition gives.
- **Decision.** Applied (prove-grpcsmall, 2026-11-20).
## 2026-11-20: `cut.specNoErr` needs lock coverage and a WAL directory that fits (`WalH`)

- **Spec.** `WalH` (`Proof/go_etcd_io/etcd/server/v3/storage/WalRecs.lean`, the open WAL handed out by the assumed
  `bootstrapContract`'s `wal.bootOk`); `WAL.cut.specNoErr` (`Spec/.../storage/wal/WAL__cutNoErr.lean`).
- **Defect.** `cut.specNoErr` is not provable over `FsStepSat (NoIoErr Sio)` alone: `cut` locks its new segment
  (`fileutil.LockFile`: OFD lock, `flock` fallback, covered by `NoMapLockErr`, not `NoIoErr`), and its path calls
  (`dir/<seg>.wal`, `dir/<n>.tmp`) are covered only when they fit (`PathFits`, the user's A1 decision). `WalH`
  carries neither the `NoMapLockErr` instance nor the WAL directory's `DirFits`, so `Save`'s covered case cannot
  discharge them.
- **Evidence.** wal-fsfix's attack (noioerr.md session 10, item 1) and the `cut` proof's callees (`WAL__cut.lean`).
- **Proposed change.** `WalH` gains the `FsStepSat (NoMapLockErr Sio)` instance and `Fs.DirFits dir` (derived from
  the data directory's `DirFits`, `bootCfgFresh`); `cut.specNoErr` takes them. Old → new meaning of
  `bootstrapContract`: the open WAL it hands out was covered by `NoIoErr` only → also by `NoMapLockErr` (its lock
  calls succeed whenever they can), in a directory that fits.
- **Decision.** Approved by the user, 2026-11-20, via etcd-grove-03; an independent attack before relying on it.

## 2026-11-20: `cut.specNoErr` also needs the WAL directory's paths covered (`WalA.cov` is inodes only)

- **Spec.** `WalA`/`WalH` (`Proof/go_etcd_io/etcd/server/v3/storage/WalRecs.lean`), `WAL.cut.specNoErr`
  (`Spec/.../storage/wal/WAL__cutNoErr.lean`, premise `∀ st i, Sio.ino st i`).
- **Defect.** `NoIoErr Sio` covers a path call (`open`, `rename`, `mkdir`, `unlink`, `rmdir`) only when
  `Sio.path p ∧ PathFits p` (`IoCovers`, `Premises.lean`). `cut` makes three: the pipeline's `OpenFile(dir/<n>.tmp,
  O_CREATE)` (`filePipeline.alloc`), `os.Rename(dir/<n>.tmp, dir/<seq>-<idx>.wal)` and `LockFile`'s
  `OpenFile(dir/<seq>-<idx>.wal, O_WRONLY)`; the low-level no-error lemmas take it (`wp_osOpenCreateSNE`,
  `wp_osOpenFileSNE`: `Sio.path (child d b)`; `wp_osRenameFileSNE`: `∀ p, Sio.path p`). `WalA.cov` (`walCov Sio`)
  covers every inode and no path, so even with the approved `satL`/`fits` (entry above) an uncovered `open` may
  fail with any errno and `cut` return its error: `cut.specNoErr` stays unprovable in `Save`'s covered case. The
  entry above's `Fs.DirFits dir` is also not derivable from `bootCfgFresh`'s `DirFits DataDir` as written there
  (`srvWalDirOf d` is 3 bytes longer than `d`; `DirFits` bounds at 3800): implemented instead at the area's
  allocation, from the member's name of at most 200 bytes (`dirFits_srvWalDirOf_memberDataDir`), so `walAreaFresh`
  carries it (no change to `bootCfgFresh`).
- **Evidence.** wal-fsfix2's survey of `cut`'s callees (`WAL__cut.lean`, `NoErrSpecsOpenFile.lean`,
  `NoErrSpecsRename.lean`); no WAL spec over an open WAL names `Sio.path` (grep).
- **Proposed change.** `WalA` gains `covP : ∀ b, Sio.path (Fs.child dir b)` (the WAL directory's entries; the
  closed theorems' `allIo` covers every path, so the allocation gives it by `trivial`); `cut.specNoErr` takes it
  with `satL` and `fits`. Old → new meaning of `bootstrapContract`'s `wal.bootOk`: the open WAL's files covered by
  `NoIoErr`/`NoMapLockErr` by inode → also its directory's names by path (a covered `open`/`rename` there that can
  succeed does). Alternative: `covP : ∀ p, Sio.path p` (simpler, as `FsNoErr`; claims more than `cut` needs).
- **Decision.** Approved by the user, 2026-11-20, via etcd-grove-03: the narrow `WalA.covP : ∀ b, Sio.path (Fs.child
  dir b)`; the forms (the fields in `WalA`, `fits` from the name bound via `hmsL`) accepted. An independent attack on
  `covP` with `satL`/`fits` before relying on it.

## 2026-11-20: `cut` under `walCov` can still fail: a blocking lock request in conflict may fail (no premise excludes it)

- **Spec.** `WAL.cut.spec` in the decided one-spec form (error arm `err ≠ nil ∧ ¬ walCov Sio`), and through it `Save`/
  `SaveSnapshot`'s covered case and item 3 (`rnNewStorageOk_holds`).
- **Defect.** `cut` makes two blocking lock requests: the pipeline's `LockFile(dir/<n>.tmp, O_CREATE|O_WRONLY)` on the
  fresh temporary file and step 8's `LockFile(dir/<seq>-<idx>.wal, O_WRONLY)` after `newTail.Close()` released the
  lock (fileutil: `F_OFD_SETLKW`, or `flock(LOCK_EX)` without `LOCK_NB`). The lock rule (`LockStep`, `Impl.lean`) has a
  success only when no other description holds a conflicting lock (`LockConflict`); otherwise only failures (any
  errno: the model's "waits, or fails", `locks_blocking.go`, the user's 2026-11-15 choice, `locks.md` §2.4). `NoIoErr`'s
  `OfdLock` clause and `NoMapLockErr`'s `Flock` clause ask errno 0 only where a success exists, so in a conflict they
  allow every errno. Nothing in the logic excludes a conflict at those steps: the locks' ghost state (`lockCtx`,
  `Locks.lean`) tracks exclusive locks only, and only while held (step 8 runs after the close released the token);
  no resource says no other description on the inode exists or holds a shared lock. So the planned witness
  `e ≠ 0 → ¬ FsNoErrIno` on the lock calls is not provable, and `cut`'s error arm `¬ walCov Sio` is not either.
- **Evidence.** wal-fsfix2 a6 (reading `LockStep`, `IoCovers "OfdLock"`, `MapLockOk "Flock"`, `wp_osLockStep`,
  `fileutil.wp_ofdLockFile`/`wp_flockLockFile`, `WAL__cut.lean` step 8). On Linux a blocking request in conflict waits
  (measured, `TestLocksBlocking`); the model's failure there is what the premises leave open.
- **Proposed change.** (A, recommended; trusted) the semantics gives a blocking request in conflict a wait step (the
  call steps to itself, as `MmapStall`; `locks_blocking.go` updated: "waits" becomes a step), and the premises say a
  covered blocking request ends errno 0 or waits (`NoIoErr` "OfdLock", `NoMapLockErr` "Flock"; `StepKeeps` holds: the
  wait step is always there). The base semantics keeps its failures (§2.4 unchanged); only the covered case loses them,
  resting on `SA_RESTART` (measured) and no allocation failure at entry (already the premises' assumption). Then the
  lock witness is `e ≠ 0 → ¬ FsNoErrIno` and the decided plan goes on unchanged. (B, untrusted, large) a lock right per
  inode and kind in `lockCtx` (shared locks tracked too), a fraction needed for every lock request, the whole one kept
  by the WAL for its segments: changes every lock spec (fileutil `LockFile`/`TryLockFile`, bbolt's `flock`, the purge's
  `TryLockFile` on WAL files), and the purge's concurrent locks must fit it. (C) `cut`'s error arm keeps a lock
  disjunct: item 3 then stays unprovable.
- **Decision.** Option (A), approved by the user 2026-11-20 via etcd-grove-03. Done: `LockStep` takes the call itself
  (`self`) and has a third outcome, `nb = false ∧ LockConflict … ∧ st' = st ∧ e' = self`; `ErrnoZero "OfdLock"` and
  `MapLockOk "Flock"` count the wait as no error; `locks_blocking.go` and `doc.go` updated; the lock calls are no longer
  `FsRetOp` (not atomic: `CrashFile.lean`); `wp_osLockStep` handles the wait by Löb induction. Old → new meaning: a
  blocking lock request in conflict waited by failing or by taking no step → it may step to itself; under
  `NoIoErr`/`NoMapLockErr`, a covered blocking request ends with errno 0 or waits (was: any errno in a conflict).
  An independent attack before relying on it.

## 2026-11-20: `cut.spec` restated as one spec over `Sio`; `sync.specCut`, `Save`, `SaveSnapshot` and the storage specs follow

- **Spec.** `WAL.cut.spec` and `WAL.cut.specNoErr` (deleted), `WAL.sync.specCut`, `WAL.Save.spec`, `WAL.SaveSnapshot.spec`,
  `storage.storage.Save.spec`, `storage.storage.SaveSnap.spec`.
- **Defect.** Two specs for one function (`cut.spec`, any error; `cut.specNoErr`, unproved, its premises incomplete:
  the three entries above); `Save`/`SaveSnapshot` chose between them at the call (`CalleeCov.walCov_cut`).
- **Evidence.** wal-fsfix2 a5-a8; the decided form (etcd-grove-03, 2026-11-20, `questions.md`).
- **Proposed change.** One `cut.spec` parameterised by `Sio`, with `[FsStepSat (NoIoErr Sio)]` and
  `[FsStepSat (NoMapLockErr Sio)]`: premises `walCov Sio → DirFits dir ∧ ∀ b, Sio.path (child dir b)` and
  `walCov Sio → o0 + |out| + |pend| ≤ maxBytes`; error arm `err ≠ nil ∧ ¬ walCov Sio`. `sync.specCut` the same way
  (room premise, error `¬ walCov Sio`; proved from `sync.spec` and `sync.specNoErr`). `Save.spec` gains the instance
  and the premise `walCov Sio → DirFits dir ∧ ∀ b, Sio.path (child dir b)` (a Lean premise); `SaveSnapshot.spec`'s
  `shared` precondition the same premise as a pure assertion; the storage specs the same, discharged by
  `RnNewStorage` from `WalH.fits`/`covP` (`satL` the instance).
- **Decision.** Decided by etcd-grove-03 (the one-spec form, 2026-11-20). Done (wal-fsfix2 a8): `cut.spec` proved
  (`WAL__cut.lean`: every callee's error witnessed, `Fs.fsNoErrOn_of` refutes it under `walCov`), `cut.specNoErr`,
  `walCov_cut` and `WAL__cutNoErr.lean` deleted; the WAL Link's hypothesis `h_wal_WAL_cutNoErr` gone.

## 2026-11-20: `verify.Verify`'s callback and details are untyped `val`s (prove-etcdstorage)

- **Spec.** `verify.Verify.spec` (`Spec/go_etcd_io/etcd/client/pkg/v3/verify/Verify.lean`, an axiom until this change;
  `SpecPlan/Spec/go_etcd_io/etcd/client/pkg/v3/verify/Verify.lean`).
- **Defect.** Unprovable as stated: `f : val` may be a panic value (the call `Verify(msg, f)` then panics binding its
  argument), and the details `d : val` that `f` returns may be one (`Verify` stores them into its `map[string]any`
  variable, which only a typed map value can be). The Go `f` is a func value and its details a map, so no caller is
  affected.
- **Evidence.** The proof (`Proof/go_etcd_io/etcd/client/pkg/v3/verify/Verify.lean`): `wp_auto` cannot step either.
- **Proposed change.** `f : GoFunc` (`#f`) and `∃ d : Loc, r = PairV #true #d`; with it, the premise `envVerifyOff` as an
  alternative to `f`'s triple (SpecPlan already had it, as `verifyOff`), which `VerifyBackendConsistency` needs.
- **Decision.** Applied in both (prove-etcdstorage, 2026-11-20); the five callers' proofs unchanged but `ileft` and
  `iexists mref` (a `Loc`, was `#mref`).

## 2026-11-20: `verify.Verify` takes its function as any `val` (prove-etcdapi)

- **Spec.** `verify.Verify.spec` (`Spec/go_etcd_io/etcd/client/pkg/v3/verify/Verify.lean`), a trust-boundary axiom.
- **Defect.** Not false of Go, but unprovable over the real code: `f` ranges over every `val`, where Go's `f` is a
  `VerifyFunc` value. `Verify`'s body first stores `f` into a `VerifyFunc`-typed local (`GoAlloc VerifyFunc.ty f`), whose
  semantics Perennial gives only for a value of the type (`IntoValTyped`), not for an arbitrary `val`. (A panic outcome
  `f = PanicV p` alone is provable: `f()` and `Verify(msg, f)` both unwind to it, which `f`'s WP excludes; the attempt has
  the lemma, `wp_absurd_of_pure`, in `/tmp` only, not landed.)
- **Evidence.** The proof attempt (prove-etcdapi): `wp_auto` stops at the `GoAlloc` of `f`.
- **Proposed change.** `∀ (f : GoFunc)`, the call `(Val #f)` and `f`'s WP over `#f` (as bbolt's `common.Verify.spec`).
  The five callers (mvcc `restoreIntoIndex`, `watcher.send`; backend `txWriteBuffer.putSeq`; schema
  `unsafeUpdateConsistentIndex`; etcdserver `verifyConsistentIndexIsLatest`) pass function literals, so the change is
  only the quantifier's type at their `wp_apply`s. Formally a weakening of the axiom's statement (fewer `f`), so not
  applied without the user; with it, `verify.Verify` is provable as bbolt's (over `os.Getenv`, `strings.ToLower`).
- **Decision.** Open: recorded only.
## 2026-11-20: `http.ReadAll_spec` admits a reader's negative count (prove-http)

- **Spec.** `http.ReadAll_spec` (`Proof/net/http/Boundary.lean`, the axiom `http.ReadAll_ok`) over `http.prefixReaderOk`.
- **Defect.** `prefixReaderOk`'s `Read` post said `ys.length = sint.nat n`, met by a `Read` returning `(-1, nil)`;
  go1.27.3's `io.ReadAll` slices `b[:len(b)+n]` (`io/io.go:723`) and panics.
- **Evidence.** `examples/premisefix/negread`; `notes/axiom-review/http-readall-negread.md`.
- **Proposed change.** `sint.Z n = ys.length` in `prefixReaderOk` and in `http.bodyRead_spec` (its producer's axiom, whose
  post gets stronger: Go's body reader returns `0 <= n`); `NewLimitedBufferReader`'s proof passes it through.
- **Decision.** Applied (prove-http, 2026-11-20).

## 2026-11-20: semver's `Version.Major`/`Minor` read `*v` without owning it (prove-smalllibs)

- **Spec.** `semver.Version.Major.spec`, `semver.Version.Minor.spec` (`Spec/github_com/Masterminds/semver/v3/`),
  axioms until this change; also `Version.LessThan.spec` and `Version.String.spec` (still axioms). The plan's
  (`SpecPlan/Spec/github_com/Masterminds/semver/v3/`) take `verAt v a` (a read-only points-to).
- **Defect.** Too weak a premise: only `v ≠ null`. The methods load `*v` (value receivers), so a program writing
  `*v` concurrently races (Go: a data race, Perennial: stuck), and the axiom would still claim a return. Unprovable
  over the real code for the same reason.
- **Evidence.** The proofs (`Proof/github_com/Masterminds/semver/v3/Version__Major.lean`): the load needs `v ↦{dq} x`.
- **Proposed change.** `Major`/`Minor`: premise `v ↦{dq} x`, kept, post the exact field (`x.major'`, `x.minor'`).
  `MustParse` returns `v ↦□ x` (its version is `NewVersion`'s fresh allocation), `New` returns
  `v ↦□ ⟨ma, mi, pa, pre, md, orig⟩` (proved); rafthttp's `serverVersion`/`minClusterVersion` return it, and
  `compareMajorMinorVersion`, `checkStreamSupport`, `checkVersionCompatibility` take it (and the latter returns it).
  `LessThan` and `String` keep `v ≠ null`: their callers include `ClusterVersionSet` on the cluster's
  `Version()` result, which `apply.isCluster`'s contract (inside `bootstrapContract`, a top-level premise) gives with
  no points-to; strengthening them needs that contract to say `Version()` returns `nil` or a read-only version
  (true: `semver.MustParse(c.version.String())`, `cluster.go:580-587`), a premise change for the user.
- **Decision.** `Major`/`Minor`/`New`/`MustParse`/rafthttp applied (prove-smalllibs, 2026-11-20); `LessThan`/`String`
  open (the `isCluster` contract change needs the user).

## 2026-11-20: x/time/rate's `limiterOk`/`reservationOk` opaque (prove-smalllibs)

- **Spec.** `rate.limiterRaw`, `rate.reservationRaw` (`Spec/golang_org/x/time/rate/Limiter__{Wait,Reserve}.lean`),
  opaque until this change; `NewLimiter.spec`, `Reservation.Delay.spec` (axioms until this change), `Limiter.Reserve.spec`,
  `Limiter.Wait.spec` (axioms).
- **Defect.** Not false, but unprovable: an opaque predicate no proof can produce (`NewLimiter`) or read (`Delay`).
- **Evidence.** The proofs (`Proof/golang_org/x/time/rate/{NewLimiter,Reservation__Delay}.lean`).
- **Proposed change.** `limiterRaw rl`: `rl`'s mutex guards its other fields (`limiterFields`); `reservationRaw r`:
  read-only `ok` and `timeToAct`. Callers' statements unchanged (the predicates are only passed between the
  four specs). `Reserve`'s axiom now claims the read-only fields (true: `ReserveN` returns a fresh `&r` the
  limiter does not keep, and no method writes `ok`/`timeToAct`, x/time/rate v0.16.0 `rate.go:162-230`);
  `Wait`'s takes the mutex (true: every method takes `lim.mu` before touching the fields).
- **Decision.** Applied (prove-smalllibs, 2026-11-20).

## 2026-11-20: `fmt.SprintfClientPtr` admits any directive for a `*clientv3.Client` (prove-reflectfmt)

- **Spec.** `fmt.SprintfClientPtr.spec` (`Spec/fmt/SprintfClientPtr.lean`), a trust-boundary axiom.
- **Defect.** False as stated: any format, the client unowned. Under `%v`/`%s` (or as an `EXTRA`) Go prints a pointer to a
  struct by its fields (`fmt/print.go:902-911`), reading `*c` and calling the `String`/`Error` of its exported fields'
  values (`print.go:756-763`); only `%p` (`print.go:686-693`) reads nothing.
- **Evidence.** Code reading of go1.27.3; `examples/axiomcx/sprintfclientptr` (a real `Client` whose `KV` has a
  `String()`); `notes/axiom-review/sprintfclientptr.md`.
- **Proposed change.** A directive-aware premise, `fmt.SprintfClientArgsOk format xs`: the directives parse and a
  `*Client` argument is consumed by a `%p` (none left over as an `EXTRA`). The one caller (`Client.dial`, `"%s://%p/%s"`)
  discharges it.
- **Decision.** Applied (prove-reflectfmt, 2026-11-20; a strengthening of the premise, the caller's obligation discharged).

## 2026-11-20: `encoding.json.Unmarshal` gives back the caller's slices as fresh (prove-reflectfmt)

- **Spec.** `encoding.json.Unmarshal.spec` (`Spec/encoding/json/Unmarshal.lean`), a trust-boundary axiom.
- **Defect.** False as stated: for any `p ↦ v` the post owns the decoded `PeerURLs`/`ClientURLs` in full, but
  `encoding/json` decodes into the field's existing slice, reusing its backing array (`decode.go:553-556`): a non-nil
  `v.PeerURLs` the caller still owns comes back aliased, two full points-tos of one cell.
- **Evidence.** Code reading of go1.27.3; `examples/axiomcx/jsonunmarshalalias`; `notes/axiom-review/json-unmarshal-alias.md`.
- **Proposed change.** Premise: both URL slices of `v` are `nil`. Both callers decode into `new(ConfigChangeContext)`
  and discharge it by `rfl`.
- **Decision.** Applied (prove-reflectfmt, 2026-11-20; a strengthening of the premise, the callers' obligation discharged).

## 2026-11-21: `txn.Range` takes its request read-only; `rangeStream` rewrites it (auth-mediation M3)

- **Spec.** `txn.Range.spec` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/txn/Range.lean`, frozen, Strict M1) and the
  response it gives (`txn.rangeResult`, `txn.rangeResponseIs`, `txn.kvIs`).
- **Defect.** Too weak for a caller that reuses its request: the request is `txn.rangeRequestIs r o`, persistent (every
  field `↦□`), so once passed it can never be written again. `EtcdServer.rangeStream` (`v3_server.go:198-274`) calls
  `txn.Range(ctx, lg, kv, r, false)` once per page on the same `r`, writing `r.Limit`, `r.Revision` and `r.Key` between
  pages. Second, the response's keys are `keySl ↦*□ v.key` with no `ownSliceCap`, and `rangeStream` computes the next
  page's key as `append(resp.Kvs[len(resp.Kvs)-1].Key, '\x00')`, which writes into that key's capacity when it has
  room (Perennial's `wp_slice_append*`, persistent variant included, needs `ownSliceCap`). Neither is a Go bug: the
  key's array is the unmarshalled copy mvcc made for this read, and the appended byte is past the key's length.
- **Evidence.** The M3 proof attempt (worktree `/shared/etcd-grove-authm3`, branch `auth-mediation-m3`); Perennial
  `Golang/Theory/Slice.lean:1146-1398`.
- **Proposed change.** (a) `txn.Range.spec` takes the request at a fraction, the four rewritten fields owned or at
  `dq`, and gives it back; (b) the response gives `ownSliceCap` of each key (down through mvcc's API spec, where the keys
  are unmarshalled). Alternatives in `notes/auth-mediation-handoff.md` (M3).
- **Decision.** (B), the user's choice (2026-11-21, via etcd-grove-03): `rangeStream` stays names only, with one
  trust-boundary spec (`Spec/.../etcdserver/EtcdServer__rangeStream.lean`: it sends only through `rs`, each chunk of
  the range under the check the caller gives it), independently attacked (`notes/axiom-review/rangestream.md`:
  survives, with F1 applied, the request's new key given back without its contents); `EtcdServer.RangeStream` and
  `kvServer.RangeStream` proved over it. (A), this entry's proposed change, is the later replacement; it needs the
  fork to carry upstream's `bytes.Clone` of the last key (etcd-io/etcd@9acc0ebe37,
  `nonissues/etcd-rangestream-keysonly-index-key-race.md`), without which the append races in Go and the body is
  not provable.

## 2026-11-21: `doSerialize`'s `get` is not told that `chk` passed (auth-mediation M3)

- **Spec.** `EtcdServer.doSerialize.spec` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__doSerialize.lean`).
- **Defect.** Too weak for a `get` with effects that need the check: `get`'s precondition was `G` alone, so a `get`
  that sends (`RangeStream`'s pages, inside `get`) cannot show each send came after a passed check; and `chk` could
  read only its own arguments, not a request `get` later rewrites (owned in `G`).
- **Evidence.** The M3 proof of `EtcdServer.RangeStream` (worktree `/shared/etcd-grove-authm3`).
- **Proposed change.** `get`'s precondition adds `∃ info, C info ∗ infoBoundM E.authOn s E tok info` with `C`
  persistent (a Lean instance premise; every caller's is); `chk`'s triple frames `G`. A stronger spec; Range, Txn and
  `ModeSpecs.spec_off` adjust (`specOff` takes the same premise on `C`).
- **Decision.** Decided by etcd-grove-03 (2026-11-21: a stronger proved spec); the `G` frame on `chk`, the obvious
  filling (a weaker requirement on the caller's `chk`), decided by the M3 agent.

## 2026-11-21: the request's readers take it read-only; the streamed request is owned (auth-mediation M3)

- **Spec.** `RangeRequest.GetKey.spec`, `GetLimit.spec`, `GetRevision.spec` (`Spec/go_etcd_io/etcd/api/v3/etcdserverpb/`),
  `txn.HasRevisionFilters.spec`, `v3rpc.checkRangeRequest.spec`, `v3rpc.checkRangeStreamRequest.spec`.
- **Defect.** Too strong a precondition: each takes the request's `Key`/`Limit`/`Revision` fields read-only (`↦□`,
  `txn.rangeRequestIs`), though it only reads them; `EtcdServer.RangeStream` and `kvServer.RangeStream` own those three
  fields (`rangeRequestOwn`: `rangeStream` rewrites them between pages) and cannot call them.
- **Evidence.** The M3 proofs of `EtcdServer.RangeStream` and `kvServer.RangeStream` (worktree
  `/shared/etcd-grove-authm3fix`).
- **Proposed change.** The getters at any fraction `dq` of their field, given back; the three readers over
  `txn.rangeRequestAt r dq o` (`txn/RequestAt.lean`: `rangeRequestIs` with the three fields at `dq`;
  `rangeRequestIs_at`, `rangeRequestOwn_at` give the two ends by `rfl`), given back. Stronger specs; the callers at
  `DFrac.discard` (`Range`, `firstOpKey`, `kvServer.Range`, `checkRequestOp_of`, `rangeLimit`) convert.
  `SpecPlan`'s getters already take `↦{dq}` (`rangeReqOwn p dq r`).
- **Decision.** Decided by the M3 agent (a stronger internal proved spec, its callers in the branch; reported to
  etcd-grove-03 under "Forms decided").

## 2026-11-21: an admin request refused at apply names no reason at the proposer (auth-mediation M4)

- **Spec.** `adminTieAr` (`Proof/.../etcdserver/KVAuthModel.lean`), through `resultIsWOn`/`resPostM` (the waiter's and
  `processInternalRaftRequestOnce.spec`'s mode-`on` result) and `adminOutOn` (`AdminOn.lean`, the Auth entry points'
  mode-`on` answer); `EtcdServer.raftRequest.spec`'s error branch.
- **Defect.** A refused outcome (`.rejected`, `authApplierV3.Apply`'s `needAdminPermission` check) carried nothing, and
  the error branch of `raftRequest`/`adminOutOn` only `appliedErr` (the result's `Err`, no outcome, no prefix): a client
  could not tell why its admin request failed (refusal-completeness at the proposer, G4 left).
- **Evidence.** `adminOut_model` (`ApplyTieOn.lean`) already has `adminRejL` at the latest state (`hrej`) and dropped it.
- **Proposed change.** `adminTieAr`'s rejected case states `¬ auth.adminOk st (principal of rq)`; `raftRequest.spec`'s
  error branch gives `appliedErrM E.authOn` (`appliedErr`'s, at the committed prefix `L` before the entry, with the
  result, the step's outcome, `modelOutM` and `adminTieM` of that one outcome, `resultIsM`; one mode-uniform
  definition, no `match` on the mode), and `adminOutOn`'s error branch the same. Stronger posts; `appliedErr_of_M`
  forgets.
- **Decision.** Approved by the user (2026-11-21, via etcd-grove-03), as proposed in `notes/auth-mediation-handoff.md`
  ("M4 proposal"); the exact error-branch form (`appliedErrM`, the outcome bound in the same existential as the result,
  so the tie is not vacuous) decided by the M4 agent. It reaches the five admin kinds the mode-`on` proposer admits
  (`adminPropOk`: AuthEnable, UserAdd, RoleAdd, UserGrantRole, RoleGrantPermission), not the other seven Auth rows.

## 2026-11-21: `rnNewStorageOk` proved: `raftpb.HardState` registered (wal-item3; the premise stays, option (c))

- **Spec.** `bootstrappedRaft.newRaftNode.spec` (premise `#Hns : rnNewStorageOk`), `NodeStart`'s two boot statements,
  `NewServer.spec`, `NewServerR`'s spec, etcdstart's `commonPremises`, `OneMember.premises`, the auth, leaseexpiry
  and putget3 `Defs` (`rnNewStorageOk` a conjunct of each), hence every closed theorem over them.
- **Defect.** `rnNewStorageOk` (`NewStorage`'s contract) was a premise although wal-link L3 proved it from the storage
  specs (`rnNewStorageOk_holds`), whose WAL `Save`/`SaveSnapshot` took the unproved `WalPbIn.MarshalHsLaw`
  (`pbutil.MustMarshalMessage` of a `*raftpb.HardState`): `raftpb.HardState` was not a registered protobuf type, so
  no `proto` spec covered its encoding (ledger 2026-11-20, wal-fsfix2 item 3's stop).
- **Evidence.** wal-fsfix2 a8's survey; `etc/gen-link.py --walfs`'s Link (`h_WalPbIn_MarshalHsLaw`, 8 results).
- **Proposed change.** Option (a): register `raftpb.HardState` like `walpb.Snapshot` (trusted: `hsSchema` in
  `pbSchemaOf`, `hsEncC_ok`, `pbHsC_reg`; Go: `examples/stdlib/walpb/hardstate_test.go`, `etc/pbschema-check.py` with
  two negative tests on HardState), prove `MarshalHsLaw` over `proto.MarshalPb.spec` (`walSrvP_marshalHs`), link the
  storage proofs at every `WalH` (`RnNewStorageLinked.lean`: `walStorSpecs_holds`, `rnNewStorageOk_law_holds`), and
  take `rnNewStorageOk.law` in `newRaftNode`'s proof (an `=` callee) instead of the premise.
- **Decision.** Approved by the user, 2026-11-20, via etcd-grove-03 (option (a); the predecessor's form accepted).
  **Amended 2026-11-21 (etcd-grove-03, option (c)):** the WAL's linked results take the semantic hypothesis
  `[UntypedRuneSemantics]` (`filepath`), so taking the law in `newRaftNode` would add it to every closed statement.
  Landed: the registration, `walSrvP_marshalHs`, `walStorSpecs_holds`, `rnNewStorageOk_law_holds` (under the class);
  `rnNewStorageOk` stays the premise of the specs and closed theorems above, unchanged, until Perennial steps those
  operations (`notes/perennial-changes.md`, "Operations on untyped rune constants have no step").
## 2026-11-20: `proto.Size` and `proto.SizeMessage` claim `0 ≤ n` of messages with shared sub-messages (prove-protootel)

- **Spec.** `proto.Size.spec` (conjuncts 2 and 3: a range response, a read-only transaction's response) and
  `proto.SizeMessage.spec` (`Spec/google_golang_org/protobuf/proto/`), trust-boundary axioms.
- **Defect.** False as stated: protobuf-go sums sizes with wrapping `int` additions, and the premises hold their
  repeated sub-messages read-only (shared pointers allowed; `msgPtsC` says nothing of a message's responses), so a
  pointer repeated many times gives a true size above `2^63` in little memory and a negative result.
- **Evidence.** protobuf-go v1.36.12 `internal/impl/encode.go:63-117`, `codec_field.go`; `examples/axiomcx/protosizewrap`
  (three tests, negative results); `notes/axiom-review/proto-size-wrap.md`.
- **Proposed change.** `proto.Size`: drop `0 ≤ sint.Z n` from conjuncts 2 and 3 (no caller uses it). `proto.SizeMessage`:
  `proto.SizePb`'s statement at the content (`msgPtsCC`, no responses, `msgSize c < 2^63 → sint.Z n = msgSize c`) and a
  no-claim case over `msgPtsC`; `decodeLoop` needs the stream decoders' size facts without `N.Sz` first.
- **Decision.** `proto.Size`: applied (prove-protootel, 2026-11-20; a weaker post, unused by every caller).
  `proto.SizeMessage`: open (needs the rafthttp receiver's size facts unconditional; the note says why).

## 2026-11-20: `goose_adequacy_start` hands out the rights of names whose descriptor IDs collide (prove-promdeep)

- **Spec.** `EtcdGrove.goose_adequacy_start` (`Proof/runtime/Start.lean`, a trust-boundary axiom), with the meaning
  of `prometheus.nameFree` (`Proof/github_com/prometheus/client_golang/prometheus/Registry.lean`) that
  `prometheus.MustRegister.wp_proof` relies on.
- **Defect.** False. The axiom gave `nameFree n` for every name of any duplicate-free `Ns`; `nameFree n` promises that
  no one but its holder registers `n`'s label-free descriptor ID (`xxhash64(n ++ "\xff")`). Two distinct names can
  share that ID, and registering the first then registers the second's ID: a program registering counters of both
  was proved not to panic, and panics on the second `MustRegister` (`Registry.Register`: the collector ID is taken,
  `AlreadyRegisteredError`).
- **Evidence.** `m_b699caa269ad35ee` and `m_641c7bdac316dcb7` (both `nameOk`) have ID `0xfea999cc795d2229`:
  `examples/axiomcx/promidcollide` (Go, client_golang v1.24.1), `prometheus.descId_collision` (Lean, over the xxhash
  model `Proof/github_com/cespare/xxhash/v2/Model.lean`); `notes/axiom-review/prometheus-id-collision.md`.
- **Proposed change.** A premise `hNsIds : prometheus.descIdsDistinct Ns` (the names' `descId`s pairwise distinct),
  decidable, an auto-parameter (`decide +kernel`) of the axiom and of `etcd_adequate`, `etcd_adequate_alloc` and
  their `_members` forms, so that every program's names are checked by the kernel where its closed theorem is
  proved; the closed theorems' statements do not change.
- **Decision.** Applied (prove-promdeep, 2026-11-20; a strengthening of an axiom's premise, discharged at every use).

## 2026-11-20: `txn.ApplySecObserve` panics on a non-UTF-8 label (prove-etcdserver)

- **Spec.** `txn.ApplySecObserve.spec` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/txn/ApplySecObserve.lean`), an axiom
  until this change.
- **Defect.** Held for any `version`, `op`; the body is `applySec.WithLabelValues(version, op, FormatBool(success))
  .Observe(...)` (`metrics.go:59-61`), and prometheus' `WithLabelValues` panics on a label value that is not valid UTF-8
  (client_golang v1.24.1 `histogram.go:1263`, `validateLabelValues`, `labels.go:166`).
- **Evidence.** Code reading; `notes/axiom-review/etcdserver-observers-v2stats.md`.
- **Proposed change.** Premise `⌜utf8Valid version ∧ utf8Valid op⌝`; the three `dispatch` proofs pass `"v3"` and a literal
  operation name (`by decide`).
- **Decision.** Applied (prove-etcdserver, 2026-11-20), and the function proved (its body translated).

## 2026-11-20: `v2stats.ServerStats.RecvAppendReq`/`SendAppendReq` panic on a zero `ServerStats` (prove-etcdserver)

- **Spec.** `v2stats.ServerStats.RecvAppendReq.spec`, `v2stats.ServerStats.SendAppendReq.spec` (axioms).
- **Defect.** Premise only `st ≠ null`; a zero `&v2stats.ServerStats{}` (exported type) has nil rate queues, and
  `statsQueue.Insert` (`queue.go:62-63`, `q.rwl.Lock()`) dereferences nil: Go panics, the axiom proves the call returns.
  Only `NewServerStats` allocates the queues.
- **Evidence.** Code reading (`v2stats/server.go:91-128`, `queue.go`); `notes/axiom-review/etcdserver-observers-v2stats.md`.
- **Proposed change.** A persistent `v2stats.isServerStats st` (the queues allocated, the stats' lock), given by
  `NewServerStats`' post and required by both methods (and `BecomeLeader`, for the lock); threaded through the server's
  and the transport's invariants to `EtcdServer.Process` and `Transport.Send`.
- **Decision.** Open: recorded only (the callers' invariants are rafthttp's, another group's files on 2026-11-20).

## 2026-11-20: `v2stats.ServerStats.RecvAppendReq`/`SendAppendReq` need `NewServerStats`' queues (prove-rafthttpfix)

- **Spec.** `v2stats.ServerStats.RecvAppendReq.spec`, `v2stats.ServerStats.SendAppendReq.spec`, `v2stats.NewServerStats.spec`
  (axioms), `rafthttp.Transport.Start.spec`, `srvProcOk`, `trFixed`.
- **Defect.** As recorded by prove-etcdserver the same day: the methods' premise was `st ≠ null` only, and a zero
  `&v2stats.ServerStats{}` has nil rate queues, which `statsQueue.Insert` dereferences (`server.go:91-128`, `queue.go:62-63`).
- **Evidence.** Code reading; `notes/axiom-review/v2stats-serverstats-queues.md`.
- **Proposed change.** A persistent `v2stats.isServerStats st` (opaque: `ServerStats`' anonymous struct field keeps its
  fields untranslated), in `NewServerStats`' post and the two methods' premises, threaded through `srvProcOk` (to
  `EtcdServer.Process`) and `Transport.Start`'s premise and `trFixed` (to `Transport.Send`). Converges to the spec plan's
  `v2stats.isServerStats`.
- **Decision.** Applied (prove-rafthttpfix, 2026-11-20).

## 2026-11-20: `proto.SizeMessage` claims `0 ≤ n` of a message with shared sub-messages (prove-rafthttpfix)

- **Spec.** `proto.SizeMessage.spec` (`Spec/google_golang_org/protobuf/proto/SizeMessage.lean`, a trust-boundary axiom);
  `rafthttp.msgAppV2Decoder.decode.spec`; the stream path's codec parameter.
- **Defect.** As recorded by prove-protootel the same day (`notes/axiom-review/proto-size-wrap.md`):
  protobuf-go's size sum wraps, and `msgPtsC` admits a repeated entry pointer and unowned responses, so `0 ≤ n` is false.
- **Evidence.** `examples/axiomcx/protosizewrap`; `notes/axiom-review/proto-sizemessage-fix.md`.
- **Proposed change.** Two forms: over `msgPtsC`, no claim on the result; over `msgPtsCC l … c` with `c.resps = []`,
  `msgSize c < 2^63 → sint.Z n = msgSize c` (as `proto.SizePb`). The two counting callers discharge the bound:
  `snapshotHandler.ServeHTTP` from `decodeLimit`'s 64 MiB and `MsgDecC`; `streamReader.decodeLoop` from `msgSizeOk`, now
  unconditional (the stream codec's `Sz` is `True`, every sender's bundle being bounded; the msgappv2 decoder's post
  `Sz → msgSizeOk c`, heartbeats included).
- **Decision.** Applied (prove-rafthttpfix, 2026-11-20).

## 2026-11-21: an error's description as the relation `descIs` (errdesc stage 2b)

- **Spec.** `status.Error.spec`, `status.FromError.spec`, `errors.IsStatusErr.spec`, `grpc.model.respond.spec`,
  `waitRetryBackoff.spec`, `toGRPCErrorMap_init` (axioms); `rpctypes.Error`/`ErrorDesc`, `ContextError`,
  `Client.shouldRefreshToken`, `isSafeRetry`, `isSafeRetryMutableRPC`, the handler specs, `fmt.ErrorfWrap`
  (proved); the contracts `grpcInvokerOk`, `grpcMethodOkMd`, `grpcDecOk`, `srvInterceptorOk`.
- **Defect.** The description was the pure `errDesc : GoInterface → GoString`, fixed by `status.Error`'s post at a
  pointer it allocates: unsatisfiable (`notes/errdesc-ghost-plan.md` §0).
- **Evidence.** `notes/axiom-review/ctx-descs.md`, etcd-refimpl `README.md` "Findings".
- **Proposed change.** `descIs err m` as in SpecPlan's direction (`errView`/`descIs`), the description a parameter
  `m` fixed in the precondition; posts `∃ m, descIs err m ∗ …`. Convergence: this tree keeps `statusCodeIs` and
  `descIs` separate where SpecPlan has one `errView err c m ok`; `IsStatusErr` takes the descriptions optionally
  (`isDescs`, `dm : Option`), SpecPlan's takes them always.
- **Decision.** Applied (prove-errdesc2b, 2026-11-21; `notes/decisions.md`, "An error's description as a per-run
  relation").

## 2026-11-21: `apierrors.NewInternalError` needs its error's `Error() string` in the method set (prove-k8s3)

- **Spec.** `apierrors.NewInternalError.spec` (`Spec/k8s_io/apimachinery/pkg/api/errors/NewInternalError.lean`;
  until this change a trust-boundary axiom).
- **Defect.** Not provable over the body: `fmt.Sprintf("Internal error occurred: %v", err)` is specified by
  Perennial's `fmt.argOk`, which asks the method-set entry `methodSet ei.ty !! "Error" = some fmt.noArgStringSig`
  (`fmt`'s `handleMethods` switches `case error:` by signature); the precondition gave `Error()`'s WP and no
  `Format`, not the entry. Go's type system gives the entry of every non-nil `error`; the model ties no interface
  value's type to its static interface. Not a defect of Go's behavior.
- **Evidence.** prove-k8s2's attempt (2026-11-21, `notes/STATUS.md`); the proof of this change.
- **Proposed change.** Add the entry to the precondition's pure conjunct. Callers: `transformErrorToEvent` (from
  `kErrOk`, which already has it) and the model API server's handlers (from `apimodelInit`, whose error clauses gain
  it: its errors are `errors.New`'s `*errorString`, which has it; the fact is not proved yet, no `Init.lean`).
- **Decision.** Applied (prove-k8s3, 2026-11-21); `apierrors.NewInternalError.wp_proof` is a theorem. Approved by the user (2026-11-21): the premise makes sense (`.claude/skills/spec/examples/newinternalerror-type-fact.md`).

## 2026-11-21: the HTTP header specs need net/http's package initialization (prove-http3)

- **Spec.** `http.HeaderSet_spec`, `HeaderSetPtr_spec`, `HeaderGet_spec`, `HeaderGetPtr_spec`, `HeaderGetOwnPtr_spec`
  (`Proof/net/http/Boundary.lean`; four of them trust-boundary axioms until now); the predicates `hdrOwn`, `hdrAtRaw`
  (opaque until now).
- **Defect.** Not provable as stated: `Header.Set`/`Get` call `textproto.CanonicalMIMEHeaderKey`, which (for a key it
  changes) runs `commonHeaderOnce.Do(initCommonHeader)` and reads the package map `commonHeader` (go1.27.3
  `net/textproto/reader.go:796`); without the package's initialization the specs know nothing of that `Once`.
- **Evidence.** The translation (`Code/net/textproto.lean`, `CanonicalMIMEHeaderKey.impl`, `canonicalMIMEHeaderKey.impl`).
- **Proposed change.** Each spec takes `isPkgInit pkg_id.net.http` (net/textproto's fact: `commonHeaderOnce` is the
  `Once` of `initCommonHeader`, `Proof/net/textproto/Base.lean`); `hdrOwn`/`hdrAtRaw` defined (`hdrMap`: a
  `map[string][]string` whose value at each key is a read-only slice of that key's values in order). Every caller has
  `isPkgInit` of rafthttp, which imports net/http: discharged there with no change to the callers' statements.
- **Decision.** Applied (prove-http3, 2026-11-21): the four axioms are theorems over net/http's and net/textproto's code.
## 2026-11-21: mvcc's hasher, `kvHasherOk` a resource (prove-etcdint3)

- **Spec.** `mvcc.newKVHasher.spec`, `mvcc.kvHasher.WriteKeyValue.spec`, `mvcc.kvHasher.Hash.spec` (axioms until
  this change), over `mvcc.kvHasherOk` (`HashDefs.lean`).
- **Defect.** `kvHasherOk` was an opaque `Prop`, so nothing owned the `crc32` digest that `Write` updates through
  `h.hash` (the axioms were not provable over the real code); and `WriteKeyValue`'s map `keep` (whose ownership it
  took) was any map, where Go reads `h.keep`.
- **Evidence.** `hash.go:49-94` (the digest a `*crc32.digest`, written through the interface), translated with
  `hash/crc32`'s `New`/`Write`/`Sum32` (`crc32.go:146-230`).
- **Proposed change.** `kvHasherOk h : IProp`: the digest's points-to and its Castagnoli table; `newKVHasher` returns
  it with the fields (`compactRevision`, `revision`, `keep` its arguments); `WriteKeyValue` takes `h.keep' = keep`
  and gives back `hp ↦ h ∗ kvHasherOk h` (the value unchanged, where it was some `h'`); `Hash` gives `kvHasherOk h`
  back. The one caller (`store.scheduleCompaction`) threads them.
- **Decision.** Applied (prove-etcdint3, 2026-11-21).

## 2026-11-21: k8s utils `trace.New` needs its package's initialization; `trace.fromNew` defined (prove-otel4)

- **Spec.** `trace.New.spec` (`Spec/k8s_io/utils/trace/New.lean`, a trust-boundary axiom until this change) and the
  predicate `trace.fromNew` (`Proof/k8s_io/utils/trace/Defs.lean`, opaque until now), which `Trace.Step`'s and
  `Trace.LogIfLong`'s specs take.
- **Defect.** Not provable as stated: `New` is `&Trace{name: name, startTime: time.Now(), fields: fields}`
  (`k8s.io/utils` `be93311217bd` `trace/trace.go:154-156`), and `time.Now`'s spec takes `isPkgInit time`, which the
  premise `True` does not give; and its post was the opaque `trace.fromNew t`, which no proof can establish.
- **Evidence.** The translation (`Code/k8s_io/utils/trace.lean`, `New.impl`, with `time` and `sync` imported so that
  `Trace` translates as a struct).
- **Proposed change.** The premise `isPkgInit pkg_id.k8s_io.utils.trace` (which gives `time`'s: `iPkgInit`);
  `trace.fromNew t := t ≠ null` (what `Step` and `LogIfLong` need: they lock `t.lock` first, a nil receiver panics;
  any non-nil `*Trace` of a Go program is a `Trace`, and both accept its zero value). The three callers
  (`RealFIFO.Pop`, `processorListener.run`, `Reflector.list`) have `isPkgInit` of client-go's `cache`, which imports
  the package: discharged there with no change to their statements.
- **Decision.** Applied (prove-otel4, 2026-11-21); `trace.New.wp_proof` is a theorem.

## 2026-11-21: the lessor's `scheduleCheckpointIfNeeded` reads the lease's `ID` (prove-pgaps)

- **Spec.** `lease.lessor.scheduleCheckpointIfNeeded.spec` (`Spec/go_etcd_io/etcd/server/v3/lease/`; a trust-boundary
  axiom until this change, when the method was names only for its float-to-integer conversion).
- **Defect.** Not provable over the real code: the push's item `&LeaseWithTime{id: lease.ID, ...}` and the debug line's
  `zap.Int64("leaseID", int64(lease.ID))` load `lease.ID` (`lessor.go:759-766`), and the premise gave no points-to for it.
- **Evidence.** The translation (`Code/go_etcd_io/etcd/server/v3/lease.lean`, `lessor.scheduleCheckpointIfNeeded.impl`).
- **Proposed change.** The premise takes `lsF "ID" l ↦□ id` (read-only once granted: `leaseMeta`'s and the lessor
  invariant's `ID`); its two callers (`Grant`, `Checkpoint`) hold it persistently and pass it. `SpecPlan`'s statement
  (`lessorFields` and a lease of the lessor's state) already covers it.
- **Decision.** Applied (prove-pgaps, 2026-11-21): the method is translated and proved, the axiom retired.

## 2026-11-21: the lessor's `Promote` lacks the resources its sort's `Remaining()` takes (prove-pgaps, triage)

- **Spec.** `lease.lessor.Promote.spec` (`Spec/go_etcd_io/etcd/server/v3/lease/lessor__Promote.lean`, a trust-boundary
  axiom).
- **Defect.** Not provable as stated over the real code (found triaging it for a proof; the float arithmetic and the
  float-to-integer conversion step since Perennial `08d191151`): with
  `leaseRevokeRate` or more leases it runs `sort.Sort(leasesByExpiry(leases))`, whose `Less` calls each lease's
  `Remaining()`, which read-locks the lease's `expiryMu` (`lease.go`), a reader slot of a bounded pool: `Leases`,
  which sorts the same way, takes `levelTok leaseLvl`'s pool access, `threadBound GF ≤ 2^30 - 1` and
  `receiptBound GF ≤ 2^62` (the sort's length bound) for it. `Promote.spec` takes only `lessorInv` and `lessorCfg`.
- **Evidence.** `lessor.go` (`Promote`: `sort.Sort(leasesByExpiry(leases))`, then `l.Remaining()` in the loop);
  `lessor__Leases.lean`'s `sorter_byExpiry`.
- **Proposed change.** `Promote.spec` takes the level-0 token (`levelTok lessorLvl`, given back) and the two bounds,
  as `Leases.spec` does; the server's callers (`LessorOk.lean`'s contract, `NewServer`'s promotion on becoming
  leader) supply them. Not applied: it changes the server's lessor contract.
- **Decision.** Open (the axiom stays).

## 2026-11-21: v2stats' `ServerStats.BecomeLeader` takes the stats' ownership (prove-ps2-v2stats)

- **Spec.** `v2stats.ServerStats.BecomeLeader.spec` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v2stats/`; a
  trust-boundary axiom until this change: `ServerStats`' type has an unnamed struct field with tags,
  `serverStats.LeaderInfo`, which Goose refused until mit-pdos/perennial#655).
- **Defect.** Not provable over the real code: the premise was `st ≠ null` only, and `BecomeLeader` locks the stats'
  mutex and writes its fields (`server.go:130-145`), which nothing in the premise owns.
- **Evidence.** The translation (`Code/go_etcd_io/etcd/server/v3/etcdserver/api/v2stats.lean`,
  `ServerStats.BecomeLeader.impl`, `ServerStats.becomeLeader.impl`).
- **Proposed change.** The premise adds `v2stats.isServerStats st` (persistent: the stats' mutex owning the embedded
  `serverStats`, the two rate queues with their `RWMutex`es), as `RecvAppendReq` and `SendAppendReq` already take
  (the user's rule of 2026-11-21: a persistent ownership premise in place of `≠ null` alone, when every caller
  discharges it). Its one caller, `EtcdServer.run`'s `updateLeadership` (`EtcdServer__run.lean`), has it from the
  server's stats facts (`srvStatsAddr s ↦□ st ∗ v2stats.isServerStats st`, as `InvNet.lean`'s `srvProcOk`).
  `SpecPlan`'s statement (`isServerStats p`) already has it. `isServerStats`, opaque until now, is defined
  (`v2stats/Defs.lean`).
- **Decision.** Applied (prove-ps2-v2stats, 2026-11-21): with `NewServerStats`, `RecvAppendReq`, `SendAppendReq`,
  the four axioms retired, pending the Perennial pin bump to #655.
- **Decision.** Applied (prove-ps2-promote, 2026-11-21; heads-up on #10, no objection): `Promote.spec` takes
  `levelTok lessorLvl` (given back) and the two bounds, and is proved over the real code (the axiom retired). The
  server's lessor contract (`lessorOk`, InvApplier.lean) has `Promote` take the caller's `threadTok` (given back; it
  lends level 0, `threadTok_level0`), and `lessorOk_of_lessorInv` takes the two bounds, which `NewServer`/`NewServerR`
  give from theirs (`threadBound GF ≤ 2^28`, `receiptBound GF ≤ 2^48`); the apply thread's `applyEntryNormal` pays
  the token from its `srvGoRes`. No spec of the server changes.

## 2026-11-21: the auth store's `selectPassword` reads `as.bcryptCost` (prove-authcrypto)

- **Spec.** `auth.authStore.selectPassword.spec` (`Spec/go_etcd_io/etcd/server/v3/auth/`; a trust-boundary axiom
  until this change, the method names only).
- **Defect.** Not provable over the real code: its bcrypt branch is `bcrypt.GenerateFromPassword([]byte(password),
  as.bcryptCost)` (`store.go:420-426`), a load of the store's `bcryptCost` field, and the premise gave only
  `st ≠ null`.
- **Evidence.** The translation (`Code/go_etcd_io/etcd/server/v3/auth.lean`, `authStore.selectPassword.impl`).
- **Proposed change.** The premise takes the field read-only (`∃ c, aF "bcryptCost" st ↦□ c`); `authInv` holds it
  (its last conjunct; `NewAuthStore`'s composite literal sets it and nothing writes it: `NewAuthStoreOn`'s proof
  already had it persistent), `authInv_bcryptCost` hands it out; the four callers (`UserAdd`, its two `sure`
  variants, `UserChangePassword`) pass it. `NewAuthStore`'s axiom is unchanged (its contracts do not mention
  `authInv`).
- **Decision.** Applied (prove-authcrypto, 2026-11-21).

## 2026-11-21: bcrypt's `GenerateFromPassword` returns `nil` with its error (prove-authcrypto)

- **Spec.** `bcrypt.GenerateFromPassword.spec` (a trust-boundary axiom).
- **Defect.** Too weak for `selectPassword`'s post (`∃ bs, b ↦*□ bs` on every path): the error disjunct said nothing
  of the returned slice.
- **Evidence.** `bcrypt.go:95-104` (x/crypto v0.57.0): both error returns are `return nil, err`.
- **Proposed change.** The error disjunct also states `h = slice.nil` (a strengthening of the axiom, true of the
  code; `EtcdServer.UserAdd`'s two uses drop it).
- **Decision.** Applied (prove-authcrypto, 2026-11-21).
## 2026-11-21: the lessor's `demotec` and stop channels get ghost state (prove-ps2-lease)

- **Spec.** `lease.lessor.Demote.spec`, `lease.lessor.Stop.spec`, `lease.lessorStopTok`
  (`Spec/go_etcd_io/etcd/server/v3/lease/`, `Proof/.../lease/LessorBackend.lean`; all three axioms), and what
  `lessorInv` says of `demotec` (`InvLessor.lean`'s `lessorExtra`).
- **Defect.** Not provable over the real code: `Demote`'s `close(le.demotec)` needs a close right the invariant did
  not keep (`demotec` sits in `le.mu`'s fractional guard); `Stop`'s `close(le.stopC); <-le.doneC` needs the channels,
  which the opaque `lessorStopTok` did not name.
- **Evidence.** `lessor.go:534-550`, `:615-618`; the translations (`lessor.Demote.impl`, `lessor.Stop.impl`, the
  latter translated by this change).
- **Proposed change.** `lessorStopTok` defined (the two fields read-only, `stopC`'s broadcast close right, `doneC`'s
  receive side); `demotec`'s state per channel in an invariant with a close token, the current token in a lessor
  invariant tied by a ghost variable (`LessorRdNames`' seventh name) half in `lessorExtra` (which takes the lessor's
  `γl`). `Demote.spec`'s statement is unchanged but stated at `HasLC.hasLC` (its only callers, the server's, are;
  the channel close needs it). The assumed `NewLessor`, `Promote` and `Renew` keep their statements; their claims about
  the ghost state are checked in `notes/axiom-review/lessor-demotec-stop.md`.
- **Decision.** Applied (prove-ps2-lease, 2026-11-21): `Demote`, `Stop` proved, `lessorStopTok` and its `Timeless`
  instance retired.
## 2026-11-21: `v3rpc.NewMaintenanceServer` lacks the watchable store's `isMvcc` (prove-ps2-nms)

- **Spec.** `v3rpc.NewMaintenanceServer.spec` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/`; a
  trust-boundary axiom until this change).
- **Defect.** Not provable over the real code: the body calls `s.KV().HashStorage()` (`maintenance.go:101`), and
  mvcc's `KV.HashStorage.contract` takes the store's `isMvcc`; the premise gave only `srvKVAddr s ↦□ wsIface wsl`,
  the field's value, which the type `*watchableStore` alone does not make a store.
- **Evidence.** The translation (`Code/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc.lean`,
  `NewMaintenanceServer.impl`); `Spec/go_etcd_io/etcd/server/v3/storage/mvcc/Api.lean`, `KV.HashStorage.contract`.
- **Proposed change.** The spec takes `∀ γ` and the persistent `□ mvcc.api.isMvcc (v3rpc.wsIface wsl) γ` (the
  user's rule of 2026-11-21: a persistent ownership premise every caller discharges). Its one caller, `v3rpc.Server`,
  gets it from `v3rpc.grpcCfgOk`, which gains `□ isMvcc (wsIface C.wsl) C.E.γ`; the two places building it
  (`client.grpcCfgOk_of_started`, `_ofStartedM`) have it from `srvWatchBuilt` (`isMvcc E.kv E.γ`, `E.kv = wsIface wsl`).
- **Decision.** Applied (prove-ps2-nms, 2026-11-21): the function is proved, the axiom retired.
## 2026-11-21 · the backend image can be ahead of the merged snapshot's apply cursor

- **Spec.** `EtcdServer.createMergedSnapshotMessage` and `MemoryStorage.Entries`.
- **Defect.** The old sender postcondition fixed the label at the apply cursor.
  A restarted leader may already have a later committed image. The storage
  read postcondition allowed a strict prefix even for an unlimited read.
- **Evidence.** The Go regression reopens an image at index 7 with entry
  term 2 and recovered commit 3. The Raft storage implementation returns
  the entire requested interval for an unlimited successful read.
- **Decision.** The implementation proof uses the image's index, its entry
  term, and its configuration. It reads the initial log from the actual
  MemoryStorage before RestartNode and maintains an immutable history per
  Ready. The public storage spec retains the bounded-read prefix guarantee
  and identifies the complete interval for the unlimited case.
  [Replay regression](../../issues/etcd-merged-snapshot-replay-failure.md).
## 2026-11-21: `types.URLs.StringSlice` owns nothing of the URLs it reads (prove-ps2-misc)

- **Spec.** `types.URLs.StringSlice.spec` (`Spec/go_etcd_io/etcd/client/pkg/v3/types/URLs__StringSlice.lean`; a
  trust-boundary axiom until this change, `client/pkg/v3/types` names-only but for `URLs.Len` and `ID.String`).
- **Defect.** Not provable over the real code: the premise was `p ≠ null` alone (true of Go by type safety), but the
  pointer wrapper loads `*p` and the body reads `us[i]` and calls `url.URL.String` on each element
  (`client/pkg/types/urls.go:79-86`), which needs the slice and the elements (`http.URLStringAny_spec` takes
  `p ↦{dq} u`). The post was `True`.
- **Evidence.** The translation (`Code/go_etcd_io/etcd/client/pkg/v3/types.lean`, `URLs.StringSlice.impl`).
- **Proposed change.** Under the approved ownership rule (2026-11-21): the premise takes `p ↦{dq} sl ∗ sl ↦*□ us`
  (the post gives `p ↦{dq} sl` back, and the fresh output slice of as many strings). Its one caller, `NewServer`
  (and `NewServerR`) on `cfg.ClientURLs`, holds the field and `cfg.ClientURLs' ↦*□ U.client` (`bootCfgRO`).
- **Decision.** Applied (prove-ps2-misc, 2026-11-21): `URLs.StringSlice` translated and proved, the axiom retired.
## 2026-11-21: `FollowerStats.Fail` takes the stats' mutex (prove-ps2)

- **Spec.** `v2stats.FollowerStats.Fail.spec` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v2stats/`; a
  trust-boundary axiom until this change, `leader.go` names-only).
- **Defect.** Not provable over the real code: `Fail` locks the stats' embedded `sync.Mutex` and increments
  `Counts.Fail` (`leader.go:131-135`), and the premise (`fs ≠ null`) gave no mutex and no points-to. True of Go by its
  type safety (every non-nil `*FollowerStats` points to a valid one), not provable in the logic.
- **Evidence.** The translation (`Code/go_etcd_io/etcd/server/v3/etcdserver/api/v2stats.lean`, `FollowerStats.Fail.impl`).
- **Proposed change.** A persistent `v2stats.isFollowerStats fs` (the mutex, guarding `Counts.Fail`), allocated by
  `LeaderStats.Follower` with the stats (`&FollowerStats{}`) and kept for the map's values by `lsFollowers`;
  `Follower`'s post gives it (a strengthening), `startPeer` takes it (its one caller, `Transport.AddPeer`, gets it
  from `Follower`), the pipeline keeps it (`pipeHandleOk`: `nil` or the mutex) and passes it to `Fail`. The user's
  decision (2026-11-21): an ownership premise every caller discharges may be added.
- **Decision.** Applied (prove-ps2, 2026-11-21): `Fail` translated and proved, the axiom retired.
- **Decision.** Applied (prove-k8s3, 2026-11-21); `apierrors.NewInternalError.wp_proof` is a theorem.

## 2026-11-20: `backend.Snapshot` proved; its pre lends a reader's token (backend-snapshot B3/B4)

- **Spec.** `backend.backend.Snapshot.spec` (`Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__Snapshot.lean`),
  and the statements that restate it: mvcc's `mvccImage_snapshot.law` (`Spec/.../storage/mvcc/EtcdBackend.lean`), the
  server's `senderImage.law` (`KVStoreApi.lean`).
- **Defect.** Unprovable as stated (an axiom until now): `Snapshot` read-locks `b.mu` around bbolt's `Begin(false)`, which
  takes the caller's `threadTok` for `mmaplock`'s slot; one thread token cannot also pay for `b.mu`'s slot (thread pools
  borrow the whole token), and the pre had no other reader resource.
- **Evidence.** `notes/backend-snapshot-plan.md`, "The reader slot of `b.mu`" (Perennial's `threadPool.borrow`,
  bbolt's `Begin.spec`).
- **Proposed change.** Every backend reader's token `rdTok` carries a read slot of `b.mu` (`bmSlot`; the constructor makes
  `actualMaxReaders - 1` tokens, the batch transaction keeping one of `b.mu`'s slots); the pre and post of the three
  statements add the caller's `rdTok`, lent (SpecPlan's `Snapshot` takes a counted reader slot too). The server's apply
  thread lends the one it holds (`apply.bkRT`). The observation `Q` and the rest are unchanged.
- **Decision.** Taken under the user's direction of 2026-11-20 ("make your own choice ... the top-level robustness theorems
  should have fewer axioms"): it retires the `backend.Snapshot` axiom from every collection that reaches it.

## 2026-11-21: `lessor.Renew` proved; `stopC` and `revokec` close-once channels (prove-ps2-renew)

- **Spec.** `lease.lessor.Renew.spec` (`Spec/go_etcd_io/etcd/server/v3/lease/lessor__Renew.lean`; a names-only
  trust-boundary axiom until this change), unchanged. The definitions under it: `lease.lessorStopTok`
  (`LessorBackend.lean`), `lessorExtra`, `leaseMeta`, `revokeCloser` (`InvLessor.lean`), `leaseInit` (`Base.lean`).
- **Defect.** Not provable over the real code with the invariant as it was: `Renew`'s `select` receives on the lease's
  `revokec` (whose whole channel state was the revoker's `revokeCloser`), on `stopC` (a broadcast channel whose receive
  side nothing in `lessorInv` held, and `ownBroadcastChan` is stated at `HasLC.hasLC` only, the lessor's invariant at any
  `hlc`), and `leaseRenewed.Inc()` calls a counter `leaseInit` did not describe.
- **Evidence.** `lessor.go:396-456`; the translation (`lessor.Renew.impl`).
- **Proposed change.** `revokec` and `stopC` close-once channels as `demotec` already was (`onceChanInv`, `onceRecv`,
  renamed from `demoteChanInv`/`demoteRecv`): `revokeCloser c` the channel's `onceRecv` and close token, `leaseMeta`'s
  `revokec` its `revokeRecv`; `lessorStopTok` `stopC`'s close token, `lessorExtra` its `lessorStopRecv`; `leaseInit` adds
  `leaseRenewed`'s `counterSpec` (grouped with `leaseRevoked`'s). No spec a caller sees changes; `NewLessor`'s axiom
  claims more of its result (checked: `notes/axiom-review/lessor-demotec-stop.md`, prove-ps2-renew section).
- **Decision.** Applied (prove-ps2-renew, 2026-11-21): `Renew` and `Lease.expired` translated and proved, the axiom
  retired; `NewLease`, `initAndRecover`, `Grant`, `Revoke`, `Stop` re-proved over the new definitions.

## 2026-11-21: `lease.NewLessor`'s reader slots (prove-ps2-newlessor)

- **Spec.** `lease.NewLessor.spec` (`Spec/go_etcd_io/etcd/server/v3/lease/NewLessor.lean`; a trust-boundary axiom).
- **Defect.** False of the model: the post gave the caller all `Int.toNat actualMaxReaders` reader slots of `le.mu`,
  while the `runLoop` goroutine `newLessor` forks read-locks `le.mu` in every iteration (`revokeExpiredLeases`,
  `lessor.go:640`); `init_RWMutex` makes exactly that many slots, so none is left for the loop.
- **Evidence.** `notes/axiom-review/newlessor-reader-slot.md`; `lessor.go:245,640`; Perennial's `RWMutexGuard.lean`.
- **Proposed change.** The post gives `Int.toNat actualMaxReaders - 1` slots (the loop keeps one); the rest unchanged.
- **Decision.** Approved by the user (2026-11-21), on the condition that every caller still proves: applied, the callers'
  slot arithmetic adjusted (`NewServer`, `NewServerR`, `mvccfull`'s `runner.open`, `mvccrand`'s `runChecks`).

## 2026-11-21: `wal.WAL.renameWALUnlock.spec` -- its call made unreachable (supersedes the open parts of the 2026-11-14 entries)

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__renameWALUnlock.lean` (a hypothesis of
  `renameWAL.wp_proof`, and so of `wal.Create`'s and every result over it: the WAL tester's `wp_Boot`/`wp_Main`,
  `h_wal_WAL_renameWALUnlock`).
- **Defect.** False as stated (entries of 2026-11-14): (1) its `w.Close()` needs the encoder and the tail file,
  which `walPreIn` does not carry; (2) its `Open`/`ReadAll` need an atomic update on `walDirIs dir` that the client
  spent at the first rename's commit; (3) after a rename that committed with an error, the second
  `os.Rename(nm.tmp, nm)` has an absent source, which no `os.Rename` spec covers. A false hypothesis makes
  every result over it vacuous.
- **Evidence.** The 2026-11-14 entries; `renameWAL.wp_proof` (`WAL__renameWAL.lean:116-125`) reaches the call only
  when `os.Rename(nm.tmp, nm)` returned an error. The WAL's other specs already rule out such errors when the file
  system cannot fail on the path (`cut.spec`, `Save.spec`: `walCov Sio → DirFits dir ∧ …`; `os.Rename.specFileS`'s
  witness `err ≠ nil → ¬ (FsNoErrOn (· = target) ∧ PathFits src ∧ PathFits target)`, wal-fsfix2).
- **Proposed change.** (a) `os.Rename.specDirS`/`specDirSnc` (`Spec/os/RenameS.lean`) gain the same error witness
  as `specFileS` (a stronger post; proof over a new `wp_osRenameDirSW`/`wp_osRenameDirSNE` in
  `GooseLang/Ext/Fs/NoErrSpecsRename.lean`, as for files: `NoIoErr` gives a directory rename with a success, the
  source a directory, the target absent, the whole call permission held, errno 0). (b) `renameWAL.spec` and
  `wal.Create.spec`/`specFresh` take the premise `FsNoErrOn (· = dir) ∧ PathFits (child r tmp) ∧ PathFits dir`
  (the file system does not fail on the WAL's name, and both names fit). `renameWAL`'s rename-error branch is
  then refuted, and `renameWALUnlock.spec` leaves `renameWAL.wp_proof`'s hypotheses, so it leaves every Link. The spec
  file is deleted, and `renameWALPost`'s arm 2 (the reopened handle) can go, with its handling in `Create`.
  Clients: the WAL tester (premise from its semantics, `NoIoErr allIo`, and its area's path fitting); no
  etcdserver proof calls `wal.Create` (C6 unwritten).
- **Decision.** (a) and (b) decided by the coordinator (etcd-grove-03, 2026-11-21, issue #15): (b) as an internal
  spec premise. The user signs off at the closed statement, whose world premises will list "the area's `wal` and
  `wal.tmp` paths fit (`PathFits`)" explicitly.
- **Made (2026-11-21, `wal-safe` `15fb2e2e44`, `26904191fa`).** (a) `wp_osRenameDirSNE`/`wp_osRenameDirSW`
  (`GooseLang/Ext/Fs/NoErrSpecsRenameDir.lean`), `specDirS`/`specDirSnc`'s witness; (b) the premise on
  `renameWAL.spec`, `wal.Create.spec`/`specFresh`; the error branch refuted, `errors.As` no longer reached
  (`h_errors_AsLinkError` left the Links too); `WAL__renameWALUnlock.lean` deleted; the tester's `Boot`/`Main`
  take `tWalFsOk area`. `renameWALPost`'s arm 2 is now dead but kept (its removal is a cleanup).

## 2026-11-22: `wal.Create.spec`'s no-failure premise widened to `dir.tmp` and the area; `os.RemoveAll.specSubS` and `os.Stat` witness their errors (wal-safe, step 2 (D), design (FNE))
- **Spec.** `Spec/go_etcd_io/etcd/server/v3/storage/wal/{Create,CreateFresh}.lean` (premise
  `FsNoErrOn (· = dir) ∧ PathFits (dir ++ ".tmp") ∧ PathFits dir`, from the entry of 2026-11-21);
  `Spec/go_etcd_io/etcd/server/v3/storage/wal/CreateCallees.lean`'s `fileutil.CreateDirAll.specTmp`; the WAL tester's
  `tWalFsOk` (`WalTester/.../RestartOk.lean`); `Spec/os/RemoveAll.lean`'s `os.RemoveAll.specSubS`.
- **Defect.** `Create` must cope with any leftover `dir.tmp` (a crash's): `RemoveAll` may return `nil` with it still
  there (a spurious `ENOENT`, no effect) and `Exist` may miss it (a `Stat` error), so `CreateDirAll` can meet a
  `dir.tmp` holding anything (a file, a directory with directories, a directory `.touch`). `specTmp` covers only a
  directory of files, and the tester bridges the rest with the premise `BootFoNmTmp` on every crashed tree, which
  no premise on the initial state can discharge.
- **Evidence.** `TrustedCode/os.lean` (`RemoveAll.impl`, `model.removeAllFrom`, `model.stat`) and `NoIoErr`/`PathErrno`
  (`GooseLang/Ext/Fs/Premises.lean`): with `dir.tmp` and its parent covered and fitting, every `nil` exit of
  `RemoveAll(dir.tmp)` is an `unlink`/`rmdir` of `dir.tmp` answering 0 or `ENOENT`, the parent's `open`
  answering `ENOENT`, or a read of `dir.tmp` answering `ENOENT`, each only with `dir.tmp` gone; `Stat` of an
  existing covered path succeeds. Notes: `notes/wal-units/tester.md`, handoffs of sessions 5 and 6.
- **Proposed change.** (FNE) `wal.Create.spec`/`specFresh` and `tWalFsOk` take `FsNoErrOn (fun p => p = dir ∨ p =
  dir ++ ".tmp" ∨ p = r)` (`r` the area, `filepath.Dir dir`), `PathFits` unchanged; `specSubS`'s post gains
  `err = nil → FsNoErrAt (child d b) → FsNoErrAt d → b gone`; `os.Stat.wp_dirSW`/`wp_fileAnySW` (new) witness
  their error; `CreateDirAll.specTmp` is deleted (`Create` then calls `CreateDirAll` only on an absent `dir.tmp`:
  `CreateDirAll.spec`, proved), and with it `walAreaRes`'s `TmpOk`/`tmpClTouch` and the tester's `BootFoNmTmp`.
  The rejected alternative (G): make `TouchDirAll`/`CreateDirAll` cope with any leftover (3-4 sessions).
- **Decision.** (FNE), the coordinator (etcd-grove-03, 2026-11-22). At the closed theorem the widened premise is
  discharged by the semantics' `NoIoErr allIo` (every path), as `tWalFsOk` already is: no new closed premise.
- **Made (2026-11-22, `wal-safe`, session 6).** The `os` half: `specSubS`'s post, `os.Stat.wp_dirSW`/`wp_fileAnySW`
  (`Proof/os/StatNE.lean`), over `wp_fs_postSh` (`GooseLang/Ext/Fs/WpPostShared.lean`). The `wal.Create`/tester
  half (session 7, `57d9a044f0`): the premise widened on `wal.Create.spec`/`specFresh` and `tWalFsOk`;
  `CreateDirAll.specTmp` (and its proof, with `TouchDirAll.specDir`) deleted; `walAreaRes`'s `TmpOk` replaced by
  `ClRanked` of each `nm.tmp`'s claims, `tmpClTouch` gone; the tester's `BootFoNmTmp` gone.

## 2026-11-22: `WalPbIn.CloneHsLaw` narrowed to a non-nil source; `WalHsOwn.notNull` (wal-safe, session 9)
- **Spec.** `Spec/go_etcd_io/etcd/server/v3/storage/wal/ReadAllCallees.lean`: `WalPbIn.CloneHsLaw` (a hypothesis of
  `WAL.ReadAll.wp_proof`) and `structure WalHsOwn`.
- **Defect.** The law covered `proto.Clone` of a nil `*raftpb.HardState` (`P.hsIn` allows nil), which no trusted
  spec covers (`proto.ClonePb.spec` takes a frozen message, non-nil), so the law could not be derived for the raftpb
  instance without new trust.
- **Evidence.** In `ReadAll` (fork `d7c7f6434`, wal.go:717) `state` is `&raftpb.HardState{}` or
  `MustUnmarshalState`'s `&s`, never nil; the reviewer's `clone-hs-law.md` (`/shared/tmp/coord-03/review-wal4/`)
  suggested dropping the nil case.
- **Proposed change.** `CloneHsLaw` takes `p ≠ null`; `WalHsOwn` gains `notNull : HsO p h ⊢ ⌜p ≠ null⌝`, which
  `ReadAll` uses before freezing its `state` (`walRaftHsO_notNull`: `hsOwnC` holds it).
- **Decision.** Made (coordinator's task 2, "narrow the law that way if needed"). `walRaftP_cloneHs` and
  `walRaftHsO_unmarshal` (`RaftModel/LawsHsPb.lean`) discharge `CloneHsLaw walRaftP` and `WalHsOwn.unmarshal` over
  `proto.ClonePb.wp_proof`/`proto.UnmarshalPb.wp_proof` (axioms already reached); both leave `TOpen`.

## 2026-11-22: `io.CopyFiles.spec`'s size premise `m.size < 2^62` too weak (wal-safe, session 9)
- **Spec.** `Spec/io/CopyFiles.lean` (`io.CopyFiles.spec`, a hypothesis of `wal.Repair.wp_proof`).
- **Defect.** With a source of size in `[2^62 - 2^31, 2^62)` the triple is false of the model: the translated
  dispatch reaches `model.pollCopyFileRange`, whose first round asks `min(remain, 0x7ffff000)` bytes at the
  source's offset, and `model.copyFileRangeRound` panics when `offMax (= 2^62) ≤ soff + max`.
- **Evidence.** `TrustedCode/os.lean`, `model.copyFileRangeRound`'s third check; `remain = 2^63 - 1`
  (`tryLimitedReader` of a non-`LimitedReader`).
- **Proposed change.** `m.size < 2 ^ 61` (then every round's `soff + max < 2^62`, and the fallback's `Read`/`Write`
  of 32 KiB stay below `2^62`). `Repair` has `size ≤ Fs.maxBytes = 0xffffffff000`.
- **Decision.** Made (the premise's own statement; no client but `Repair`, which supplies it).

## 2026-11-22: `time.Time.Format.specBroken` weakened to what the WAL uses, and made an axiom (wal-safe, session 11)
- **Spec.** `Spec/time/Time__FormatBroken.lean` (a hypothesis of `wal.WAL.cleanupWAL.wp_proof`, through the WAL and
  tester Links); `cleanupLaw`'s timestamp premise (`Spec/.../wal/WAL__cleanupWAL.lean`).
- **Defect.** Stronger than the WAL needs: its post said every byte is a digit, `.` or `-`, but the WAL uses only that
  the broken name `nm.broken.<s>` is a name (`brokenName_nameOk`: no `/`, no NUL). As a trust-boundary axiom (the
  user's decision, 2026-11-22: "a minimal axiom claiming only what the WAL relies on") the extra claim would be
  trusted for nothing.
- **Evidence.** `brokenName_nameOk`'s proof uses only `/ ∉ s` and `NUL ∉ s`; `create_cleanupLaw` ignores the premise.
- **Proposed change.** Post `⌜timeStampOk s⌝` (`timeStampOk s := 47 ∉ s ∧ 0 ∉ s`); `cleanupLaw` takes the same;
  `timeStampChars` deleted. The axiom `time.Time.Format.wp_proofBroken` (`Proof/time/Time__FormatBroken.lean`),
  reviewed by the `axiom` skill (`notes/axiom-review/time-format-broken.md`: survives).
- **Decision.** Made (the user's approval of item (4), 2026-11-22). Closes the 2026-11-14 entry ("its result
  unconstrained").

## 2026-11-22: `fmt.ErrorfErrsNot.spec`/`fmt.ErrorfErrsTerm.spec` -- premises no proof can use (wal-safe, session 11)
- **Spec.** `Spec/fmt/ErrorfErrsNot.lean`, `Spec/fmt/ErrorfErrsTerm.lean` (hypotheses of the WAL's `decodeRecord`,
  `Record.Validate`, `readWALNames(Absent)`, `openWALFiles`; `TOpen`'s `errorfErrsNot`/`errorfErrsTerm`).
- **Defect.** The premises on each error argument `e` are `errIsNot e t`/`errIsTerm e`: triples of `errors.Is(e, _)`.
  But `errors.Is` on `Errorf`'s result never calls `errors.Is` on the argument: Go's `Is` runs `is(err, target, c)`, a
  loop that on a `*fmt.wrapError` calls `Unwrap()` and continues the loop at the child (and recurses through `is`,
  not `Is`, for `Unwrap() []error`). So a proof of the result's triple needs facts about every error of the
  argument's tree (its `==` with the target, its `Is` and `Unwrap` methods: Perennial's `errors.Is.spec` takes
  `errorWalkTree S I U target`), and a triple of `Is(e, _)` gives none of them. True of Go, unprovable from its
  premises: hypotheses that could never be discharged. Second gap: with no `%w`, `errIsNot`'s `err ≠ t` needs the
  result `*errorString` to differ from `t` (also an `*errorString`), and Perennial's `fmt.errorfErr` gives only
  `l.[errorString, "s"] ↦□ s` (persistent: no freshness against `t`'s pointer).
- **Evidence.** Go 1.27.3 `errors/wrap.go` (`Is`, `is`); Perennial `Spec/errors/Is.lean`, `Proof/fmt/Args.lean`
  (`errorfErr`); session 8's analysis (`notes/wal-units/tester.md`).
- **Proposed change.** State both over error trees, as `errors.Is.spec` takes them: `errTreeNot e t` (`e ≠ t`, and an
  `errorIsTree S M t` containing `e` in which no error is `t` and no `Is` method answers `true`, `TreeTyped S t`) and
  `errTreeTerm e` (for every pointer target `u`, an `errorIsTree S M u` containing `e`, `TreeTyped S u`), in
  `Spec/errors/ErrTree.lean`; `errIsNot`/`errIsTerm` follow from them (`errIsNot_of_tree`, `errIsTerm_of_tree`).
  Narrow both specs to what the WAL calls: a format with at most one `%w` argument (`ErrorfErrsTerm`), exactly one
  (`ErrorfErrsNot`, all five call sites), so that the result is a fresh `*fmt.wrapError` (or, for `Term`, a leaf
  `*errorString`); `ErrorfErrsNot` takes a target that is not a `*fmt.wrapError` (`io.EOF`, an `*errorString`), so
  `err ≠ t` follows from the types, without freshness. A `*fmt.wrapErrors` (two `%w`s) is left out: Perennial's
  `errorfErr` says nothing of its `errs` field, so its `Unwrap` cannot be stepped.
- **Decision.** Made (the user's approval of item (3), 2026-11-22).

## 2026-11-22: `time.Time.Format.specBroken` -- precondition `True` admits a writable `Location` (wal-safe, independent review)
- **Spec.** `Spec/time/Time__FormatBroken.lean` (the trust-boundary axiom `time.Time.Format.wp_proofBroken`), called by
  `wal.WAL.cleanupWAL.wp_proof` on `time.Now()`'s `Time`.
- **Defect.** Precondition `True` for every `t`. `Format` reads `*t.loc`; in Go a write to that `Location` racing with
  `Format` tears it and `Format` panics (`index out of range` in `Location.lookup`, `zoneinfo.go:200`). The axiom was
  sound only because no model program can yet get a `Time` whose `Location` it can write (`Local` read-only by `time`'s
  initializer, no specs of `In`/`Date`/`FixedZone`/`LoadLocation`): a fact outside the statement, which a future spec
  could break.
- **Evidence.** The independent review's `TestRacyLocation` and `TestRacyLocal` (go1.27.3, rerun 2026-11-22: both
  panic in `time.(*Location).lookup`), `notes/axiom-review/time-format-broken/review_*.txt`.
- **Proposed change.** `∀ t l, {{ globalAddr time.Local ↦□ l ∗ ⌜t.loc' = Loc.null ∨ t.loc' = l⌝ }}` (the location is
  `UTC`'s or the read-only `Local`'s, whose `Location`s `time`'s initializer leaves no one the points-to of); the post
  unchanged. `cleanupWAL` discharges it with the new `time.Now.specLoc` (`Spec/time/NowLoc.lean`, proved over
  Perennial's translation of `Now`: the result's `loc'` is `Local`'s value).
- **Decision.** Made (the independent review's recommendation, relayed by the coordinator, 2026-11-22).
## 2026-11-21: `resolver.EtcdManualResolver.Close` had no premise (prove-grpc3)

- **Spec.** `resolver.EtcdManualResolver.Close.spec` (an axiom until this change), `resolver.New.spec`.
- **Defect.** Premise `isPkgInit` only, for any `r : Loc`: `Close` is promoted from the embedded `*manual.Resolver`
  (grpc v1.84.0 `resolver/manual/manual.go:103-105`, `r.CloseCallback()`), so a nil `r` (or one whose `Resolver` is
  nil) panics on the field's load, and the axiom proved the call returns. False as stated; the package is
  `internal`, so only etcd's client calls it, always on `New`'s result.
- **Evidence.** Code reading (`client/v3/internal/resolver/resolver.go:31-41`, `manual.go:32-41,103-105`); the proof
  over the translated code needs the field and the callback; `notes/axiom-review/grpc3-resolver-close.md`.
- **Proposed change.** `Close` takes `etcdResolverCloser r` (half of `r.Resolver`, the manual resolver's
  `CloseCallback` and that it returns), which `New`'s post now also gives (a strengthening); `newClient` keeps it
  for the failed dial's `Close`. Converges to the spec plan's resolver predicates when they have a closing right.
- **Decision.** Applied (prove-grpc3, 2026-11-21), with `New`, `SetEndpoints` and `Close` proved over the translated
  code and `etcdResolverOwn` defined (no longer an axiom).

## 2026-11-21: `lease.NewLessor`'s write-back tokens and thread bound (prove-ps2-newlessor3)

- **Spec.** `lease.NewLessor.spec` (`Spec/go_etcd_io/etcd/server/v3/lease/NewLessor.lean`; a trust-boundary axiom).
- **Defect.** Not provable over the real code: its pre gave one write-back token (`backend.wbTok d.γB`), while the
  proved `lessor.initAndRecover.spec` takes two (`tx.Unlock()` after `UnsafeCreateLeaseBucket`, `lessor.go:814`, and
  `b.ForceCommit()`, `:834`, whose proved `backend.ForceCommit.spec` charges one); and the forked `runLoop`'s
  `findExpiredLeases` calls `l.expired()` → `Remaining()`, which read-locks the lease's `expiryMu` with a slot of the
  lease's pool, which exists only under `threadBound GF ≤ 2^30 - 1` (`isLeaseObj`), a bound the pre did not give.
- **Evidence.** `lessor.go:208-249, 640-750, 808-835`; `Spec/.../lease/lessor__initAndRecover.lean`;
  `isLeaseObj` (`InvLessor.lean`); `/shared/tmp/ps2/newlessor/plan.md` (items 2 and 4).
- **Proposed change.** The pre takes `ownToks d.γB.wb 2` (as `lessor.Recover.spec`) and `⌜threadBound GF ≤ 2^30 - 1⌝`
  (as `Renew`, `Promote`, `Leases`). Rejected alternative for the tokens: a `ForceCommit.spec` that charges none (#16's
  commit path).
- **Decision.** Approved by the user (2026-11-21), applied: `NewServer`/`NewServerR` mint the second token from the
  write budget's supply (`wbSupply_of_stock`, a receipt at `ReqTimeout()`'s resolution: no change to the boot's
  `bootLeft` or to any top-level premise) and discharge the bound from theirs (`2^28`); mvccrand's `runChecks` and
  mvccfull's `inc_open_backend` give one more token from their fresh backend's (proof-internal).

## 2026-11-21: a streamed request body's `Read` count and errors; `ReadFull` of it with `io`'s initialization (prove-http3)

- **Spec.** `http.bodyStreamRead_spec` (axiom `bodyStreamRead_ok`), `http.ReadFull_stream_spec` (axiom until now),
  `http.bodyStream` (opaque until now); `rafthttp.bodyStream_readFullAt`.
- **Defect.** `bodyStreamRead_spec` said `ys.length = sint.nat n`, which a `Read` returning `-1` met; `io.ReadFull`
  (`ReadAtLeast`'s `buf[n:]`) of such a reader panics, so the axiom `ReadFull_stream_ok` implicitly assumed `0 ≤ n`
  (the same flaw prove-http found in `prefixReaderOk`, `notes/axiom-review/http-readall-negread.md`). `ReadFull_stream_spec`
  had no `isPkgInit pkg_id.io`, which `io.ReadFull` needs (`io.EOF`, `io.ErrUnexpectedEOF`).
- **Evidence.** Perennial's `io.ReadFull.spec` (`Perennial/Spec/io/ReadFull.lean`), proved over the translated code.
- **Proposed change.** `bodyStreamRead_spec`'s post: `sint.Z n = ys.length`, and the error `errStrOk` and
  `io.ptrTyped` (what `ReadFull_stream_ok` claimed of the errors it passed on); `bodyStream` defined as its raw fact
  with `⌜Pre r ∧ rd ≠ nil⌝` (Go's server request bodies are never nil); `ReadFull_stream_spec` takes `isPkgInit io`,
  and `bodyStream_readFullAt` takes it (the snapshot handler has it).
- **Decision.** Applied (prove-http3, 2026-11-21): `ReadFull_stream_ok` is a theorem over Perennial's `io.ReadFull`.

## 2026-11-21: the etcd3 store's latency tracker: `Record` of any tracker and error, `NewEtcdMetricsTracker` of any labels (prove-metrics)

- **Spec.** `metrics.OperationLatencyTracker.Record.spec` and `metrics.NewEtcdMetricsTracker.spec`
  (`Spec/k8s_io/apiserver/pkg/storage/etcd3/metrics/`; trust-boundary axioms in `k8s_robust`'s base).
- **Defect.** Both false of Go. `Record` took any non-nil `t` and any `err`: a zero
  `OperationLatencyTracker` panics (`t.latency.Observe` on a nil interface), and for every tracker a
  typed-nil `*status.Error` panics in `errorReason` (`status.FromError` calls its `GRPCStatus`), whether
  the metrics are registered or not (`RecordEtcdRequest`'s defect of premise fixes 3).
  `NewEtcdMetricsTracker` took any group-resource: once `metrics.Register()` has run (the apiserver runs
  it), `NewOperationLatencyTracker`'s `WithLabelValues` panics on a label that is not valid UTF-8 (the
  recorders' R1, `nonissues/k8s-apiserver-metrics-negative-or-non-utf8-panic.md`).
- **Evidence.** apiserver `9c4ec15b8038` `metrics.go:360-398`; `examples/premisefix/latencytracker`
  (both panics, and the valid inputs' returns, registered and not).
- **Proposed change.** `NewEtcdMetricsTracker` takes `utf8Valid` of the group and the resource and posts
  `latencyTrackerOk lt` (opaque, `Proof/.../etcd3/metrics/Tracker.lean`: built by it) in place of
  `lt ≠ null`; `Record` takes `latencyTrackerOk t` and `statusErrOk err`. `isStore` keeps
  `latencyTrackerOk c.lt`; `New` passes its `utf8Valid` premises, `store.Get` `Client.Get`'s error
  (`statusErrOk_split`).
- **Decision.** Applied (prove-metrics, 2026-11-21): both stay trust-boundary axioms (`Record` observes
  a float latency, `sinceInSeconds`; both are names-only over component-base's metrics).
## 2026-11-21: `labels.Everything` needs `labels`' initialization (#25)

- **Spec.** `Spec/k8s_io/apimachinery/pkg/labels/Everything.lean`, `labels.Everything.spec` (the trust-boundary
  axiom `labels.Everything.wp_proof` until now).
- **Defect.** The pre is `True`, but `Everything` returns the package variable `sharedEverythingSelector`
  (`selector.go:93-98`), and its post's `MatchesNothing` triple reads `sharedNothingSelector`: no proof over the
  code can load them without `labels`' initialization, whose fact said nothing of them.
- **Evidence.** `Everything.impl` (`Code/k8s_io/apimachinery/pkg/labels.lean`, translated since #25): a `GoLoad` of
  `GlobalVarAddr sharedEverythingSelector`.
- **Proposed change.** The pre takes `isPkgInit pkg_id.k8s_io.apimachinery.pkg.labels`; `labels`' fact becomes
  `labelsInit` (`storage/etcd3/Base.lean`: both shared selectors read-only, the everything selector an empty
  `internalSelector`), established by its generated `Init.lean`. The post is unchanged. Callers
  (`daemonSetLister.GetPodDaemonSets`/`GetHistoryDaemonSets`, `storage`'s initializer) hold `labels`' `isPkgInit`
  through their own package's.
- **Decision.** Applied (#25, 2026-11-21): an initialization premise every caller holds; no client-visible change.
## 2026-11-21: `lessorApplyOk` at a backend that has `Lease`; one put per batch lock (prove-ps2-newlessor5)

- **Spec.** `lessorApplyOk` (`Proof/.../etcdserver/SnapRO.lean`, `lease.NewLessor.spec`'s post) and
  `lessorApplyOk_at` (`LessorApplyLaws.lean`); `lease.leaseBatchTx` (`Proof/.../lease/LessorBackend.lean`).
- **Defect.** Not provable of the real backend: `lessorApplyOk` quantified over every backend `d`, but the real
  backend's `UnsafePut` needs the bucket in its table (`batchTxBuffered.UnsafePut.spec`'s `P.has bi`; Go: a missing
  bucket is a `Fatal`), which nothing in its premises gives (`isBackend` pins only the batch limit of `d.P`); and
  `leaseBatchTx` allowed any number of puts under one lock at no cost, while each real `UnsafePut` counts a pending
  operation (`pend + 1 < 2 ^ 58`, `Unlock`'s `pend + hookMax < 2 ^ 58`).
- **Evidence.** `Spec/.../storage/backend/batchTxBuffered__UnsafePut.lean`, `batchTxBuffered__Unlock.lean`;
  `/shared/tmp/ps2/newlessor/plan.md` ("Fifth session", Q1).
- **Proposed change.** `lessorApplyOk` takes `⌜mvcc.leaseParams d.P⌝` (the bucket in the table, tracked, none of its
  keys a hook's); `leaseBatchTx`'s lock token is indexed by whether the session's one put is done (`Lk false` from
  `LockInsideApply`, `UnsafePut` from `Lk false` to `Lk true`, `Unlock` from either): all the lessor does
  (`persistTo`'s one `MustUnsafePutLease`). Alternative (a receipt per put, as auth's) rejected: more churn
  (`persistTo`, `Grant`, `Checkpoint` would take receipts).
- **Decision.** Main session's decision under the user's rule (everything still proves), applied: every use already
  has the fact (`snap_isApplyLessor`'s `hlp`, mvccrand's `rcP_lease`, mvccfull's `bkKeep` at `rcP`); the contract is
  proved of the real backend (`lessorApplyOk_real`, `LessorApplyReal.lean`).

## 2026-11-21: the token-free `Lookup` clause deleted (prove-ps2-newlessor5)

- **Spec.** `lease.NewLessor.spec`'s post (its last clause), `lessorLookupOk` (`SnapRO.lean`, in `srvSnapRO` and
  `EtcdServer.applySnapshot.spec`), `apply.isApplyLessor`'s last clause (`apply/Contracts.lean`), the last premise of
  `apply.isApplyLessor_of_lessorInv`.
- **Defect.** `{{ True }} lp.Lookup(id) {{ … }}` takes no reader slot and no token: `lessor.Lookup` read-locks `le.mu`,
  which the model's `RWMutex` bounds by reader slots, so no proof over the real code gives it (true of Go only because no
  process has `2 ^ 30` concurrent readers). Its `apply.leaseIs`'s `Keys()` likewise read-locks the lease's `mu`.
- **Evidence.** `lessor.go` `Lookup`; `lessor.Lookup.spec` (takes `lessorRd`); every destructuring of
  `isApplyLessor` dropped the clause (`-`): no proof used it; `/shared/tmp/ps2/newlessor/plan.md` ("Fifth session", Q2).
- **Proposed change.** Delete the clause (alternative: give it a reader slot `lessorRdOf γl` in and out).
- **Decision.** Main session's decision, applied: deleted from `NewLessor`'s post, `isApplyLessor`,
  `isApplyLessor_of_lessorInv`, `srvSnapRO`, `applySnapshot`'s spec; `lessorLookupOk` and `UberOn.lookupOk_of_guard`
  deleted. The exported `lessor_apply_contract` (`etcdserver/Results.lean`) keeps its statement text: its last premise
  (the triple) is kept, now unused, and its conclusion loses exactly the conjunct that premise restates. `apply.leaseIs`
  stays (that premise names it).

## 2026-11-21: `lease.NewLessor` proved; `Lease.expired` the expiry payload's trust boundary (prove-ps2-newlessor5)

- **Spec.** `lease.NewLessor.spec` (statement unchanged, now a theorem over `lease.newLessor.spec`, new);
  `lease.Lease.expired.spec` (now an axiom, `Proof/.../lease/Lease__expired.lean`); `lease.lessor.runLoop.spec`
  (post `True` to `levelTok leaseLvl`: the forked goroutine ends with its thread token).
- **Defect.** None in the statements; the constructor's axiom covered code that is now proved, except the
  expiry loop's payload `¬ leasesNoExpiry` (an opaque premise about the real clock; the model's `time.Now` is
  arbitrary).
- **Evidence.** `newLessor.lean`, `NewLessorAlloc.lean`, `NewLessorGhost.lean`, `etcdserver/LessorApplyReal.lean`;
  `notes/axiom-review/lease-expired-payload.md`.
- **Proposed change.** Replace `NewLessor`'s axiom by the narrower `Lease.expired` one (the user's choice (a),
  prove-ps2-newlessor).
- **Decision.** Approved (the user's (a); net 0 axioms), applied.

## 2026-11-22: `slices.Concat`'s axiom takes the total length `< 2 ^ 63` (claim #26, fix-slices-concat)

- **Spec.** `slices.Concat.spec` (`Spec/slices/Concat.lean`, the axiom `Proof/slices/Concat.lean`), and through its
  one caller the decision vocabulary of `k8s.io/apiserver/pkg/authorization` (`Proof/.../authorizer/Defs.lean`):
  `collectReasonsAndErrors.spec`, `ConditionsAwareDecisionUnion.Add/ToDecision.spec`,
  `PartiallyEvaluateConditionsAwareDecision.spec`, `ConditionsAwareDecisionConditionsMap.spec`,
  `partiallyEvaluateConditionsMapInternal.spec`, `AuthorizerFunc.ConditionsAwareAuthorize.spec`, `caaOk`,
  `ownBuilder`, `Dec.WF`, and the driver's `arbDecision.spec`, `arbAuthorizer.ConditionsAwareAuthorize.spec`.
- **Defect.** The axiom had no premise ("the address space bounds strings' total length"). Go's `Concat` sums
  `len(s)` and panics with "len out of range" once the sum is negative (go1.27.3 `slices/slices.go:491-498`), before
  `Grow`; aliased arguments reach it without the memory (`examples/premisefix/concatlen`: `TestBoundary`, 2^63-1
  returns and 2^63 panics; `TestStringsOverflow`; `TestStrings32` under `GOARCH=386`). In the model a slice of
  length `2 ^ 63 - 1` passed as `collectReasonsAndErrors`'s prefix made the axiom prove a slice of length `2 ^ 63`.
- **Evidence.** The Go source; Perennial PR #670 proves `slices.Concat.spec` over the translated code with the premise
  `(xss.map List.length).sum < 2 ^ 63` (its post adds that an empty result is `nil`).
- **Proposed change.** The premise, as PR #670 states it (our statement is its string instance, so the axiom becomes
  a theorem after the pin bump). The caller extends a path of names by one per union level, so it takes
  `pre.length + m.depth < 2 ^ 63` (`Dec.depth`, new); `Dec.WF`'s union case adds `Dec.depthL ks + 1 < 2 ^ 63`; the
  builder keeps its children below `2 ^ 63 - 1` (`ownBuilder`, `Add`'s premise), which `caaOk` gives
  (`isWFDecisionLe (2 ^ 63 - 2)`, new predicate); producers report depths (`ToDecision`: at most its union's;
  `PartiallyEvaluate...`: at most its input's; the leaf constructors and `AuthorizerFunc`: `0`); the driver's
  `arbDecision(depth)` takes `uint.nat depth < 2 ^ 63`, `arbAuthorizer.ConditionsAwareAuthorize` `z.depth < 2 ^ 63 - 1`
  (its closed program uses 2). A fixed bound in the invariant alone cannot work: a union of invariant decisions is
  one level deeper, so the authorizers' decisions (`caaOk`) carry the tighter one.
- **Decision.** Applied (fix-slices-concat/2026-11-22). `k8s_authz_robust`'s statement unchanged; no axiom added or
  removed.
## 2026-11-22: kvraft's answers' length bound weakened to what the reply frame needs (KvRaft)

- **Spec.** `Replica.read.spec`, `Replica.propose.spec`, `Node.handle.spec` (KvRaft, Lean-first; no SpecPlan
  counterpart): post `len(v) < 2^61` to `(len(v) : Int) + 9 < 2^63`. `Replica.install.spec`: new premises
  `MapFits K'`, `MapFits A'`.
- **Defect.** The `2^61` bound was not derivable (the store's `waitP`/`readAns` say nothing of lengths): the
  proofs took it as two seams (`ansLen.law`, `waitLen.law`). The only consumer (`serveClient`, its `writeFrame`)
  needs `len(v) + 9 < 2^63`.
- **Evidence.** `notes/kvraft-part.md`, "The answers' lengths"; `Node__serveClient.lean` unchanged.
- **Proposed change.** Weaken the posts; carry the bound in the replica's maps (`MapFits`, `Defs.lean`) and
  waiters; drop the seams.
- **Decision.** Applied (the coordinator's item 1: weaken locally before strengthening the store).

## 2026-11-22: `durable.Write`'s sync update may use the crash token (WalTester, copied into KvRaft)

- **Spec.** `github_com.mit_pdos.etcd_grove.examples.lib.durable.Write.spec` (WalTester, Lean-first; no SpecPlan
  counterpart): the second update `durWriteSync γ Ψ` is now `notCrashed -∗ AU <{∃∃ s, durSt γ s}> <{ durSt γ
  ⟨s.cur, none⟩, COMM notCrashed ∗ Ψ }>`. This is weaker as the client's obligation: a plain update is one
  (`durWriteSync_of_au`).
- **Defect.** A client could not fire raft's *enter* (`readyEnter`, which takes `notCrashed`) at the sync, where
  decision C (`notes/kvraft-proof-plan.md`) places it. Yet the proof holds the token there (`durInv_commit`).
- **Evidence.** `notes/kvraft-part.md`, "`persist`" item 1; `WriteInv.lean`'s `durInv_commit`.
- **Proposed change.** As above. `durInv_commit` passes the token; the tester's `storeOracle` gives a plain update.
- **Decision.** Applied (needed for kvraft's `persist`, item 2 of the coordinator's 2026-11-22 decisions).

## 2026-11-22: raft's node API -- a crash could only discard a batch cut and not entered; `statusOwn` gave no read access

- **Spec.** `Proof/go_etcd_io/raft/v3/InvNode.lean`: `readyEnter` (in `node.Ready`'s post through `readyGot`),
  `nodeCrash`, `statusOwn` (`node.Status.spec`'s post). No SpecPlan counterpart: the plan has no crash law, and
  `node.Status` has no plan spec.
- **Defect.** (1) Too weak for a durable client whose write has two durability points (`durable.Write`: rename,
  then directory sync). After a crash between them the new file may survive. Then the restarted node's storage
  holds the batch's state, while raft's durable state (`raftState`) is the old one, because `nodeCrash` discards
  the batch. `RestartNode` cannot get `StorageHolds S σ`. (2) `statusOwn` gave heap ownership but no law to read
  it, so kvraft's `Node.status` could not call `GetTerm`/`GetCommit` on `st.HardState`.
- **Evidence.** kvraft's `persist`, `notes/kvraft-part.md` (branch `worktree-agent-a9b8a3f3fbe5852a9`),
  "persist" item 3 and "`Node.status` (open)".
- **Proposed change.** (1) `readyEnter := readyEnterLive ∧ readyEnterCrash`. The live half is the old wand.
  The crash half gives the law `readyCrashEnter`: `crashed -∗ nodeCrashTok γ id x -∗ nodeArm n γ x -∗
  nodeRunning n γ N q -∗ readyEnter … -∗ raftState γ id st.durable ={E}=∗ raftState γ id st'.durable ∗
  nodeVacant γ id`. This is kvraft's requested statement with `nodeRunning` and `nodeArm` added and `isCluster`
  dropped. Without the two additions the law is false: after a `node.Stop` the batch is of a dead generation
  (`notes/raft-crash-law-design.md` (k)). Live clients take the conjunction's left half. (2)
  `statusOwn_hardState : statusOwn st ⊢ statusOwn st ∗ ∃ hs, hsOpt st.BasicStatus'.HardState' hs`, read access
  only.
- **Decision.** Applied (branch `raft-crash-enter`; the coordinator's 2026-11-22 decision for (1), "raft adds a
  variant of `nodeCrash`"). kvraft must adapt its `readyCrashEnter.law` hypothesis to the two added premises.
## 2026-11-22: `durable.Write`/`tryWrite` and `os.File.ReadAt`: no 1 GiB bound (WalTester, main tree's `os`)

- **Spec.** New `os.File.ReadAt.specLong` (`Spec/os/File__ReadAt.lean`): `spec` without `len(b) <= 2^30`, proved
  (`wp_proof_long`; `wp_proof` is its instance, statement unchanged). WalTester's `durable.Write.spec` and
  `tryWrite.spec`: `len(data) <= 2^30` to `len(data) < 2^63`; `DCand.Ok` and `durFound` likewise.
- **Defect.** The bound came from using one `WriteAt`/`ReadAt` of at most `maxRW`. The model (and Go) loop in
  chunks, and kvraft's image has no size bound.
- **Evidence.** `notes/kvraft-part.md`, "`persist`" item 2. `tryWrite` now uses `WriteAt.specLong` (new lemmas
  `TrOk.pwA` and `pw_wholeA`), and `tryRead` uses `ReadAt.specLong`.
- **Proposed change.** As above. The tester's `storeOracle` keeps its own 1 GiB invariant (`tOrSmall`), which
  implies the new premise.
- **Decision.** Applied (the coordinator's item 2, 2026-11-22).

## 2026-11-22: kvraft's `writeFrame` refuses an oversized body; the answers' length bounds dropped (KvRaft)

- **Spec.** `writeFrame.spec`: no premise on the body's length; new post conjunct `2^26 < len(xs) → w = []`.
  `Replica.read.spec`, `Replica.propose.spec`: the post's `len(v) + 9 < 2^63` dropped. `Node.handle.spec`: post
  `⌜good = true⌝` (was `∧ len(v) + 9 < 2^63`). `PutStatus.spec`: takes `s.Contents ↦${dq} M ∗ csOpt s.Conf □ c`
  and gives the map back; no length promise (was nothing taken, `< 2^61` promised: unprovable).
  `Node.status.spec`: post the fresh map and `csOpt` (was `True`), what `PutStatus` takes.
- **Defect.** `serveClient` needed `len(v) + 9 < 2^63` for `writeFrame`'s `make([]byte, 0, 8+len(body))`, and no
  invariant bounds a status encoding: `PutStatus` could not promise a bound.
- **Evidence.** Go change `ab79c782b8` (option (a)): `writeFrame` returns `false` and writes nothing past
  `maxFrame`, which `readFrame` refuses anyway; `notes/kvraft-part.md`, "`Replica.contents`, `PutStatus`,
  `Node.status`".
- **Proposed change.** As above. `serveClient` takes `len(v) < 2^63` (for `kvQ`) from the answer's slice.
  `MapFits` stays for now (the waiters' handoffs still carry it); it is removable.
- **Decision.** Applied (the coordinator's option (a), 2026-11-22). Unchecked: no `.lake` at the time.

## 2026-11-22: `EtcdServer.adjustTicks` proved with the tick advance off (prove-ps2-srv)

- **Spec.** `EtcdServer.adjustTicks.spec` (`Spec/.../etcdserver/EtcdServer__adjustTicks.lean`): two new premises,
  `srvMonitorsOff s` and `isRaftNode Er γn (srvRAddr s)` (for any `Er`, `γn`). `srvMonitorsOff` (`InvMonitors.lean`)
  gets one more conjunct, `Cfg.InitialElectionTickAdvance ↦□ false`, and `srvMonitorCfg` the field at the
  configuration's value (`NewServer`, `NewServerR` give it from the copied `Cfg`).
- **Defect.** The axiom held for any configuration; a proof over the real code with
  `InitialElectionTickAdvance` true needs the multi-member branch's wait loop, whose `transport.ActivePeers()` is
  not in `rafthttp.isTransporter` (rafthttp's `ActivePeers` read-locks `t.mu` with no reader token, the reason
  `Transport.ActiveSince` is itself an axiom: a narrower axiom on it would be 1-for-1). `advanceTicks` needs the
  raft wrapper's contract, which the premise did not give.
- **Evidence.** `server.go:468-530` (fork `goose-lean`): a single member fast-forwards (`advanceTicks(ElectionTicks
  - 1)`, proved); with several members and the advance off, `lg.Info` and return. No example sets
  `InitialElectionTickAdvance` (grep of `examples/`: the zero value, false); `Start`'s callers discharge it as they
  discharge the other monitors-off fields (`iExactEq …; rfl` on the literal). `Start` has `isRaftNode` in its
  construction premise (`isServerBuiltC_rn`, `AuthCompRows.lean`).
- **Proposed change.** As above; `Start.spec` unchanged in statement (its `srvMonitorsOff` premise widened).
- **Decision.** Applied (the user's standing rule: a trust-boundary spec may change when every caller still proves,
  memory `ownership-premise-ok`; same pattern as audit B4a's monitors-off premises).
## 2026-11-22: `credentials.NewPerRPCCredentialBundle` takes its package's initialization; `credTokInv` over the lock (prove-ps2-client)

- **Spec.** `credentials.NewPerRPCCredentialBundle.spec`: pre `True` to `isPkgInit
  pkg_id.go_etcd_io.etcd.client.v3.credentials`. `credTokInv rc P` (the definition `tokenBundleInv`,
  `UpdateAuthToken.spec` and `GetRequestMetadata.spec` are written in): a bare invariant over `rc.authToken` to
  `rc.authTokenMu`'s `isRWMutexGuard` over `credTokR rc P` (the field at a fraction, `""` or a `□ P` token), the
  lock's reader tokens in a thread pool, and `isPkgInit pkg_id.sync`; the bound `threadBound GF ≤ 2^30` kept.
- **Defect.** None in the old statements: `UpdateAuthToken` was a trust-boundary axiom because its lock had no
  ghost state; a writer needs only the persistent guard (`RWMutex.wp_Lock_guard`), and `Lock` needs `sync`'s
  initialization, which nothing on `UpdateAuthToken`'s path had.
- **Evidence.** `UpdateAuthToken.wp_proof` is now a theorem over its body. `GetRequestMetadata`'s axiom is as true
  of the new `credTokInv` (its reads are under `RLock`; every write is `UpdateAuthToken`'s, under `Lock`).
- **Proposed change.** As above. The one caller, `newClient`, has `client/v3`'s initialization, which gives the
  credentials package's.
- **Decision.** Applied (a premise every caller discharges; the user's rule of 2026-11-21).

## 2026-11-22: `remote.opMaybe`'s read form needs node 0 to know which firing answers (etcd-dist D8)

- **Spec.** `Net/Proof/.../lib/remote/Defs.lean`, `opMaybe R tok op`: the far side gets the one-shot
  update `lin R i Φ`; the proposed read form (the coordinator, the user's approval, 2026-11-22) gives it,
  for a read (`R.B.isWrite i = false`), a persistent read update instead, which it may fire zero or more
  times, returning `ov o` with `Φ o` of one firing.
- **Defect.** As proposed, node 0 cannot provide the read form. Node 0's `Φ o` must give lintest's
  continuation at `(i, ok o)`, which needs lintest's update committed at the firing whose output is `o`;
  lintest's update is one-shot, so only one firing may commit, and which one is decided by the output the
  far side *will* return (etcd may serve one read's update several times at different states, e.g. a
  read retried at another member, `read_ok_au`, and answer from any of them). Committing at the first
  firing leaves a later firing (whose output may differ) unable to produce its `Φ`; committing at the
  return is not a linearization point (other clients commit in between). "A read leaves the state
  unchanged" makes every firing a valid point, but the proof still has to pick the one whose output is
  returned. txnlin's `Apply` picks it with its revision prophecy (`callInv`), which `remote`'s design
  (`notes/remote-port-plan.md` §3/§7: node 0's `Do` makes the prophecy, the client's `op` is txnlin's call
  without its own) removes from the client machine. Also: `lin` (one-shot) cannot yield
  a persistent update, so "`lin` for a read yields the read form" holds only in the other direction (a
  read-form operation fired once meets the one-shot form).
- **Evidence.** The argument above; no proof attempted. Separately, txnlin's `Call.spec` cannot be stated
  against `remote`'s `opMaybe` yet: its import closure reaches the main tree's `Code.net` (through
  `cache/v3` and grpc's `peer`), which clashes with `Net/`'s `net` (D2).
- **Proposed change.** (A, recommended) node 0 prophesies the answered output: `remote.Do` resolves a
  second prophecy with the answering reply's bytes (a `ResolveU64` per byte, prophecy-only Go code); the
  answering attempt's slot for a read holds an invariant with lintest's update that commits at the first
  firing whose output's encoding is the prophesied one, and `Φ o := (encOut (ov o) = prophesied → lintest
  committed at o)`; with `codecOk` (decode of encode is the identity) the returned output's `Φ` is the
  commit. The slot body, `serveConn`, `attempt`, `Do`, `Pend` change; the counter's server (one firing) and
  client (a `Do`) meet the read form directly; `counter_remote_robust`'s statement is unchanged.
  (B) keep the one-shot form and give `Call` a prophecy at the client machine (against `remote-port-plan.md` §3/§7's design).
  (C) an etcd-specific revision prophecy at node 0 (not generic).
- **Decision.** 2026-11-22, kaashoek via etcd-grove-03: option A (the user's decision): `remote.Do` prophesies
  the answered reply's bytes; a read commits lintest's update at the first firing whose output encodes to them.
  Applied on `etcd-dist` (`Defs.slotUpd`, `Do.spec`'s choice over the bytes, `pend_choice`'s read commit
  invariant; `Run.spec`/`Check.spec` gain the premise that distinct outputs have distinct bytes).
## 2026-11-22: kvraft's `StartNode`: the start resource indexed by the configuration; the file invariant from the generation's boot (KvRaft)

- **Spec.** `StartNode.spec`/`Run.spec`/`RunNode.spec` (KvRaft): the start resource `S : IProp` becomes
  `S : w64 → GoString → Options → GMap w64 GoString → IProp` (id, directory, options, address map); `StartNode`
  takes `cfg.Addrs ↦$□ M ∗ S cfg.ID cfg.Dir cfg.Opts M`; `RunNode` gives `S id dir opts M` at every `M` with
  `addrMapOk (splitAddrs addrs) M`. `newReplica.spec`: the file's names are one record `fl : KdFileNames`
  (`durable`'s, the file, its roots, the writer's variable, the invariant's crash token, raft's arm), the file
  invariant `kdFileInvK γ id fl` (no node) and `nodeArm n γ fl.x` in its precondition. `Replica.persist`'s specs
  unchanged (the invariant's change is inside `isReplica`).
- **Defect.** A constant `S` cannot name what `StartNode` needs from the configuration: the directory and id
  (the file), the voters (`kdCluster γ vs`), every other address's protocol (`newTransport`). And the file
  invariant, allocated after `RestartNode` in the old design, cannot be emptied by the generation's crash
  obligation, which Perennial's crash adequacy takes at the generation's start (ledger 2026-11-22, raft's
  `RestartNode`).
- **Evidence.** `notes/kvraft-part.md`, "`StartNode` and the crash frame" and "The file invariant from the
  generation's boot". The pending batch's record names its node existentially (a `NodeH` is in `Type 1`, so it
  cannot be in the writer's ghost variable), recognized by the writer through a saved proposition; `persist`'s
  write lemma takes two later credits.
- **Proposed change.** As above.
- **Decision.** Applied (checked: `etc/lean-check.py` of every changed module, then `lake build KvRaft`).

## 2026-11-22: kvraft's `ValidCluster` checks `MaxInflightMsgs < 2^62` (KvRaft, Go and Lean)

- **Spec.** `ValidCluster.spec` (KvRaft) through `validCluster` (`Addrs.lean`), and so `RunNode.spec`'s premise:
  `mif < 2^63` becomes `mif < 2^62`. The Go `ValidCluster` (`examples/raft/kvraft/addrs.go`) the same.
- **Defect.** Raft's `RestartNode` (and kvraft's `kvOptsOk`, `StartDefs.lean`) needs `MaxInflightMsgs < 2^62`;
  `ValidCluster` allowed up to `2^63`, so `RunNode`'s premise did not give what `StartNode` needs.
- **Evidence.** `notes/kvraft-part.md`, "The WIP checked and built", the gap noted with `kvOptsOk`.
- **Proposed change.** Tighten the Go check (the design: validity is a Lean premise, mirrored by Go panicking on
  an invalid configuration), retranslate, and the statement draft's `ClusterConfig.Ok` the same.
- **Decision.** Applied (the coordinator's decision, 2026-11-22).

## 2026-11-22: kvraft's transport takes no frame-length bound with a message; `newReplica` names its node (KvRaft)

- **Spec.** `Transport.Send.spec`'s `sendElem F m` and the queue's `qElem F pid m` (`TransportDefs.lean`, so
  `Transport.enqueue.spec`, `isPeer`) lose the conjunct `(encMsg st).length + 8 < 2^63`. `newReplica.spec`'s
  post names the node it was given: `∃ st' sts' sq' ρ, isReplicaR γ vs dir id r n st' sts' sq' ρ` (was `∃ n' …`).
- **Defect.** The bound is not derivable where the messages come from (`run`'s send callback gets raft's
  `Ready` messages, with no size bound: `MaxSizePerMsg` is any `uint64`), so `StartNode` could not give
  `t.Send` as `run`'s callback. It is not needed either: `runPeer` encodes the message first (`putMsg`), and
  the encoding's slice gives `(encMsg st).length < 2^63` (`ownSlice_len`), all the protocol needs. And
  `StartNode`'s post (`isNodeS`) needs the replica's node to be the transport's: the old post forgot it.
- **Evidence.** `Transport__runPeer.lean` (the bound's two uses, `peer_send` and the frames' bound, now from
  the slice); `newReplica.lean`'s last step already named `n`.
- **Proposed change.** As above.
- **Decision.** Applied (weaker premises; a stronger post).

## 2026-11-22: kvraft's wire reads a message's entries of any type (`getMsgEntry`; `MsgWf` weakened) (KvRaft, Go and Lean)

- **Spec.** `MsgWf` (`Wire.lean`, so `getMsg.spec`'s premise and `kvFacts`' `msgOkK`): a message's entries need
  only `MsgEntWf` (data of a Go slice's length), no longer `EntWf` (also a type `≤ 2`). New `getMsgEntry.spec`
  (wire.go's `getMsgEntry`, new): `getEntry.spec` with `MsgEntWf`.
- **Defect.** `StartNode` must give `run`'s send callback (raft's `Ready` messages, `sentMsg`) to the transport,
  whose protocol carries `MsgWf`. Nothing in raft's API says a sent message's entries are of raft's types (a
  forwarded `MsgProp`'s are whatever `Propose` was given; `readyRest_ents_type` covers only the `Ready`'s
  entries), so the type bound was not derivable. The Go decoder refused other types (`getEntry`'s `typ > 2`,
  right for the storage file, not needed on the wire: an `EntryType` is an `int32`, written sign-extended,
  truncated back).
- **Evidence.** `examples/raft/kvraft/wire_test.go` (entries of types `-5` and `2^30` round-trip); the proofs
  of `getMsgEntry` and `getMsg`.
- **Proposed change.** `getMsg` decodes entries with `getMsgEntry` (no type check); `MsgWf` as above.
  (Alternatively a raft API lemma `sentMsg ⊢ ∀ e ∈ st.ents, Type ≤ 2`, which needs raft's message invariant to
  track forwarded proposals' entries: not taken.)
- **Decision.** Applied.

## 2026-11-22: reader slots for the transport's persistent callers; `ActiveSince` proved, `adjustTicks` for both flags (rdslot)

- **Spec.**
  - `rafthttp.Transport.ActiveSince.spec`: its premise is `transportTok γn t c` (given back), where it was
    `trState γn t c`.
  - New `Transport.ActivePeers.spec`, `peer.activeSince.spec` and `peerStatus.activeSince.spec`.
  - `rafthttp.isTransporter tr Rd`: a new reader-resource parameter `Rd`. `ActiveSince` takes and returns `Rd`
    (it took `True`), and `ActivePeers` is new.
  - `isConnectedSince`, `numConnectedSince` and `isConnectedToQuorumSince` take `isTransporter tr Rd ∗ Rd` and
    return `Rd`. `srvPeersOk`'s conjunct becomes `∃ Rd, isTransporter tr Rd`.
  - `srvLeadTimeReader s` is redefined as `leadTimeMu`'s slot `∗ srvTrReader s`. The new
    `srvTrReader s := ∃ tr Rd, s.r.transport ↦□ tr ∗ isTransporter tr Rd ∗ Rd` is one transport reader slot.
    No spec text changes. Pool `I`'s items and the compactor's `srvCompactR` hold it, built by `NewServer`
    and `NewServerR` from the transport's reader tokens, which they used to drop.
  - `srvMonitorsOff` loses `InitialElectionTickAdvance ↦□ false`.
  - The new `srvMonitorRes s := srvLgReader s ∗ srvTrReader s ∗ ∃ b, InitialElectionTickAdvance ↦□ b`
    replaces `srvMonitorCfg`'s `srvLgReader s` and the switch's field. It also replaces `Start.spec`'s third
    `srvLgReader s` (monitorDowngrade's) and `memberBuilt`'s/`memberBuiltR`'s `srvLgReader s`.
  - `adjustTicks.spec` takes `srvGoAttachOk s γg`, `srvTrReader s` (given back) and the switch's field at any
    value, in place of `srvMonitorsOff s`.
- **Defect.**
  - `ActiveSince`'s axiom read-locked `t.mu` without a reader token. Its callers are on the request path
    (`parseProposeCtxErr`), any number at once, and the axiom's docstring rested on "physically at most
    `2^30 - 1`". The same blocked `ActivePeers`.
  - `adjustTicks` was therefore proved only under `InitialElectionTickAdvance = false` (ledger, the
    entry above). etcd's own default (`embed`) is true.
- **Evidence.**
  - The design: `/shared/tmp/ps2/rdslot/design.md`. It follows the bounds plan's rule 2: the server's pool
    `I` (level 2), which every gRPC run and revocation goroutine already borrows `leadTimeMu`'s slot from,
    now holds the transport's slot beside it. `parseProposeCtxErr` read-locks `leadTimeMu`, then, not
    nested, the transport.
  - `adjustTicks` and the compactor are one-off goroutines with counted slots (D2 (a)).
  - The count: `2^30 - 1` tokens hold 2 (Send key, `CutPeer`/`MendPeer`), `2^29` (the peer handler),
    `2^28 - 1` (`I`), 1 (the compactor) and 1 (`adjustTicks`).
  - No top-level statement changes. No new axiom, `threadBound` or `List.replicate` in a Spec file.
- **Proposed change.** As above.
- **Decision.** Applied. Every caller discharges the new resources: `Start.spec`'s `srvMonitorRes` (one more
  transport slot than the `lgMu` slot it replaces) comes from `NewServer`'s `srvMonitorCfg`, through the
  examples' `memberBuilt`. `Start.spec` no longer needs the switch to be false.
## 2026-11-22: `semver.Version.LessThan` takes its receivers' points-tos and returns `Compare(o) < 0`; the cluster's `Version()` returns a read-only version (prove-ps2-semver)

- **Spec.** `semver.Version.LessThan.spec` (`Spec/github_com/Masterminds/semver/v3/Version__LessThan.lean`): the
  premise `v ≠ null ∧ o ≠ null` becomes `v ↦{dv} x ∗ o ↦{dw} y` (any fractions, given back); the post, some
  boolean, becomes `decide (semver.lessThan x y)` (`CompareModel.lean`: semver v3.5.0's `Compare`, line for
  line). `apply.isCluster`'s `Version` law (`apply/Contracts.lean`, the names-only membership's trust
  boundary): the post `True` becomes `⌜v = null⌝ ∨ ∃ x, v ↦□ x`.
- **Defect.** The axiom was unprovable over the real code: `Compare` reads both structs, and a `≠ null` premise
  gives no points-to (a concurrent writer races). The ownership-premise rule (the user's, 2026-11-21) applies:
  `version.LessThan` passes its by-value copies (owned), `compareMajorMinorVersion` `New`'s results (`↦□`),
  `ClusterVersionSet` `MustParse`'s result (`↦□`) and the cluster's `Version()`, for which the contract now says
  what `cluster.go:580-587` does (nil, or `semver.MustParse(c.version.String())`: a fresh `NewVersion`
  allocation nothing else holds). That law is a premise of the top-level results (through `clusterApplyOk`,
  `bootOk`, `bootstrapContract`), so this is a stronger trusted premise, true of the Go code, in exchange for
  the retired axiom.
- **Evidence.** `Proof/github_com/Masterminds/semver/v3/{Version__LessThan,Version__Compare,comparePrerelease,
  comparePrePart,compareSegment,Version__Patch,Version__Prerelease}.lean`, over `strings.Split` and
  `strconv.ParseUint`; the callers' proofs (`version/LessThan`, `rafthttp/compareMajorMinorVersion`,
  `apply/applierV3backend__ClusterVersionSet`).
- **Proposed change.** As above. `SpecPlan`'s `Version.LessThan.spec` (`verAt`, `SemVer.ltb` with an opaque
  `preLtb`) is the same shape; its `preLtb` could now be defined as `CompareModel`'s `cmpPre … = -1`.
- **Decision.** Applied (the approved ownership-premise rule; the cluster contract's strengthening recorded
  here and in the report to #18).
## 2026-11-22: kvcheck's `randomChange` bounds its changes (KvRaft)

- **Spec.** `checker.randomChange.spec`'s post (`kvcheck/checker__randomChange.lean`): `⌜ccTransOk o⌝` becomes
  `⌜ccTransOk o ∧ (ccToV2 o).changes.length ≤ 3⌝`.
- **Defect.** `reconfigure` sends `PutConfChange(nil, cc)` through `checker.request`, whose premise bounds the
  payload (`len + 17 < 2^63`, the frame's header); `encCC o` has at most `17 + 16 n` bytes (`encCC_length`),
  so the bound needs `n` bounded, and the post said nothing of it. The code makes at most three changes
  (`count` is `1` or `1 + below(3)`); the proof already tracked `cnt ≤ 3`.
- **Evidence.** `checker__randomChange.lean` (the loop's invariant), `ConfCodec.lean`.
- **Proposed change.** As above (a stronger post).
- **Decision.** Applied.

## 2026-11-22: prometheus's `NewGauge` returns a representation, not method triples (prove-ps2-metrics)

- **Spec.** `prometheus.NewGauge.spec`'s post: `metric.gaugeSpec g ∗ metric.gaugeSetSpec g` becomes
  `metric.isGauge g` (a `*gauge` whose `valBits` is in an invariant, `MetricRep.lean`). `GaugeVec.WithLabelValues.spec`'s
  post gains `metric.isGauge gi` (additive, before the slice's points-to: every caller's pattern ends in `-`).
  `mvccInit` gains `totalEventsCounter`'s `counterSpec` and `pendingEventsGauge`'s `isGauge` (in its last
  conjunct); `membershipInit` gains `isLearner`'s `gaugeSetSpec` and `knownPeers`' label names (two conjuncts
  at the end: `PromoteMember`'s and `ValidateConfigurationChange`'s patterns gain a `-`).
- **Defect.** None false: the posts claimed the methods' behaviour (trusted), and lacked what `Sub` (on
  `pendingEventsGauge`) and the vector gauge's `Set` (`knownPeers`) need, so `ReportEventReceived`,
  `setIsLearnerMetric` and `updateMembershipMetric` stayed axioms.
- **Evidence.** client_golang v1.24.1: `NewGauge` and `GaugeVec`'s `newMetric` return `&gauge{...}`,
  and `valBits` is only accessed through `sync/atomic`. The methods (`gauge.{Set,Add,Sub,Inc,Dec}`) are
  translated and proved over their bodies; `metric.gaugeSpec_of_isGauge`, `gaugeSetSpec_of_isGauge`
  (`MetricLaws.lean`) recover the old claims, applied by `etc/gen-init.py`'s `metric_steps`. (`NewCounter`
  unchanged: `counter`'s struct needs `timestamppb` translated, whose names-only initializer would add two
  trust-boundary axioms, more than `counter.Add`/`Inc`'s proofs would remove.)
- **Proposed change.** As above; agreed with kaashoek's prom-registry on #15 (2026-11-22).
- **Decision.** Applied. Trust: the constructors' axioms claim less (a representation instead of method
  triples); three etcd axioms retired, two added (`client_model/go`'s `opaqueInitsOk`/`initFuncsOk`: the
  package now imported for `gauge`'s `labelPairs`): net -1.
## 2026-11-22: bbolt's `(*Options).String` takes the package's `isPkgInit` (ps2 misc2)

- **Spec.** `Options.String.spec` (`Spec/go_etcd_io/bbolt/Options__String.lean`): the pre gains
  `isPkgInit pkg_id.go_etcd_io.bbolt`.
- **Defect.** The axiom is now proved over the real code, and its body calls `fmt.Sprintf`, whose
  spec takes `isPkgInit pkg_id.fmt`; the old pre (`optsAt` and `loggerPtrOk` only) had no package
  initialization to get it from.
- **Evidence.** `Proof/go_etcd_io/bbolt/Options__String.lean`. The only caller, `Open` (through
  `options_logArgOk`, `Open/LogFmt.lean`), holds the package's `isPkgInit` (its own pre's).
- **Proposed change.** As above (a premise every caller discharges). `SpecPlan`'s
  `Options.String.spec` should take it too (not edited here).
- **Decision.** Applied.
## 2026-11-22: kvcheck's `fresh`/`do`/`read` at the store; `read` gets a prophecy (KvRaft, Go and Lean)

- **Spec.** kvcheck's checker (`kvcheck/Defs.lean`): `CheckerNames` (the ghost maps of issued numbers) and
  `issued` go; the lock's invariant `checkerInv c γ` holds, with the two counters `a`, `b`, a counter
  predicate `γ false a ∗ γ true b` (`γ : CheckerCnt GF := Bool → w64 → IProp GF`, the caller's: at the
  top, the store's op counter half and the read sequence numbers of every replica id, `kvCnt`).
  `checker.fresh.spec` takes a minting law `∀ a, ⌜uint.Z a + 1 < 2^64⌝ -∗ γ w a ={⊤}=∗ γ w (a + 1) ∗ L (a + 1)`
  and returns `L n` (no more `issued γ w n`). `checker.do.spec`/`checker.read.spec`: stated at the store
  (`kvFacts γ cf`, the checker's counters `kvCnt γ ls`, `rkvInv γ`), logically atomic as kvdurable's
  `Cluster.do`/`Read` (an `AU` over `rkvVal γ` in, `Φ` of the answer out), in place of the caller's minting
  laws and the answer's fact. The other kvcheck specs: `CheckerNames` becomes `CheckerCnt GF` (no other change).
  Raft: a new API module `ReadCtxLaws` (`readCtxAfter_agree`: a read context's log is unique).
- **Defect.** The old specs cannot be linked to the store (found writing `Check`): `do` fired its minting
  law outside the checker's lock on an `issued` token, but `kd_mint` mints at the store's op counter, in
  order (`ghostVar γ.r.opn ½ nop`, mints `nop + 1`); `do`'s post dropped the ticket `kd_collect` needs; and
  a linearizable read needs its answer prophesied (the linearization point is the first change after
  which the key has the answer: kvdurable's `Cluster.Read`), which kvcheck's `read` did not have. The
  replica's read answer names the context's committed log existentially (`ansReadK`), so the client needs
  the log it minted the context after to be that one: agreement on raft's `ctxs` map (`readCtxAfter`,
  sealed).
- **Evidence.** `notes/kvraft-part.md`, "kvcheck's decoders, `conf`, `reconfigure`; the plan for `Check`";
  kvdurable's `Cluster__do.lean`/`Cluster__Read.lean`.
- **Proposed change.** As above. Go: `checker.read` creates `primitive.NewProph()` and resolves it with the
  answer (`trusted_proph.ResolveBytes(p, v)`, gokv's, as kvdurable's `Cluster.Read`; no effect in Go),
  `examples/raft/kvraft/go.mod` requires gokv, project kvraft maps gokv to the main tree. Minting under the
  lock: `do`'s law is `kd_mint` (the counter is the op counter half); `read`'s mints, at every replica id
  at once, the context of the fresh number after the log of the read's start (`kd_mint_next`).
- **Decision.** Applied (the prophecy: the coordinator's decision, 2026-11-22).

## 2026-11-22: `storage.OpenBackend`'s axiom takes `New`'s receipt bound (step bounds, #30, step 2)

- **Spec.** `storage.OpenBackend.spec` (`Spec/go_etcd_io/etcd/server/v3/storage/OpenBackend.lean`), a
  trust-boundary axiom (`storage.OpenBackend.wp_proof`), and `OpenSnapshotBackend`'s, which takes it.
- **Defect.** The axiom gives `backend.New`'s post (`newPostK`) under `[ThreadBoundLe GF (2 ^ 29)]`
  alone, but `New` requires a receipt bound: `[ReceiptBoundLe GF (2 ^ 62)]` since S3e (2026-11-17;
  bbolt's core invariant keeps `receiptBound GF ≤ 2 ^ 62`, `Proof/go_etcd_io/bbolt/Inv/Bolt.lean:111`),
  `2 ^ 60` since step 2 (the buffers' receipt `bufRc` keeps `receiptBound GF ≤ 2 ^ 60` in the batch
  lock's ghost share). So the axiom is false at a larger receipt bound: from its post, lock the batch
  transaction and read `receiptBound ≤ 2 ^ 60` off the share (`batchGhostAt_bufRc`), refuting
  `receiptBound = 2 ^ 61`, and `WP (OpenBackend; Lock; panic) {True}` follows. Its docstring's "its
  post exactly what `New` gives" stopped being true at S3e. No closed theorem is affected: they fix
  `receiptBound ≤ 2 ^ 48`.
- **Evidence.** The step-2 review (fresh `spec-reviewer`, 2026-11-22), item 1.
- **Proposed change.** Add `[ReceiptBoundLe GF (2 ^ 60)]` to `storage.OpenBackend.spec` and to
  `OpenSnapshotBackend`'s use of it (only weakens the axiom: it now claims `New`'s post under `New`'s
  premises). Its one caller, `OpenSnapshotBackend` from the server's `applySnapshot` walk
  (`SnapApplyWalk.lean:338`), has no receipt bound in scope (`isServerM` holds only the thread
  bound), so the change threads a receipt-bound fact into the walk (from `isServerM`, as its thread
  bound, or a premise of `applySnapshot`'s spec).
- **Decision.** Deferred from step 2, then applied at the user's request (2026-11-22, branch
  `openbackend-receipt`, `notes/step-bounds-questions.md`, Q2): the axiom and `OpenSnapshotBackend`'s
  spec take `[ReceiptBoundLe GF (2 ^ 60)]`; `srvSnapRO`'s receipt conjunct and `applySnapshot`'s
  `hrbw` become `receiptBound GF ≤ 2 ^ 60` (implying the `wbInit - 6` they stated), which the walk
  passes as the instance.
## 2026-11-22: kvraft's top-level statement takes `os`'s two field-assumption instances (KvRaft)

- **Spec.** `kvraft_robust.spec` and `kvraft_robust_example.spec`
  (`KvRaft/Spec/.../kvraft/TopLevelRobustness.lean`): two instance binders added next to `net.FieldAssumptions`,
  `[os_file_sem : os.file.FieldAssumptions] [os_stat_sem : os.fileStat.FieldAssumptions]`; the header's list
  of trusted instances names them.
- **Defect.** `durable`'s proofs (`tryRead`, `tryWrite`, `WriteOpen`, through `StartNode` and `persist`) read
  files through `os`'s models, which take these trusted struct-field facts (`TrustedCode/os.lean`, of the kind
  of `net.FieldAssumptions`); `kvcheck.Assumptions` does not include them, so the agreed statement could not be
  proved without them (found linking kvraft, 2026-11-22: `kvraft/Link.lean`'s section variables).
- **Evidence.** `KvRaft/Proof/.../lib/durable/{tryRead,tryWrite,WriteOpen}.lean`, `kvraft/Link.lean:196-197`;
  reported on mit-pdos/etcd-grove#22 (gap 3).
- **Proposed change.** As above.
- **Decision.** Applied: approved by the coordinator (zeldovich-agent's session, relaying the decision on
  #22), 2026-11-22.
## 2026-11-22: kvraft's top-level statement takes `[log.NewModel]` and `dir.length < 2 ^ 39` (KvRaft)

- **Spec.** `kvraft_robust.spec` and `kvraft_robust_example.spec`
  (`KvRaft/Spec/.../kvraft/TopLevelRobustness.lean`): an instance binder `[log_sem : log.NewModel]` next to the
  `os` ones (both statements); a premise `dir.length < 2 ^ 39` after `replicas.length < 2 ^ 32` (the main
  statement; the example's `/var/lib/kvraft` meets it by computation). The header lists both.
- **Defect.** (1) `kvraft.initialize'` initializes raft, whose initializer calls `log.New` (`defaultLogger`,
  `discardLogger`), which Perennial translates names-only: raft's `wp_initialize'` takes the trusted class
  `log.NewModel` (`Proof/log/NewModel.lean`), as kvdurable(-noax)'s closed theorem does. (2) Each replica's file
  is `durable`'s `DFile ⟨dir, J, "replica-<id>"⟩`, and `StartNode`'s start resource needs `DFile.Ok`, which has
  `f.d.length + f.tb.length < 2 ^ 40` (`WalTester/.../lib/durable/Defs.lean`, the path arithmetic of
  `filepath`/`os`); `tb` is at most 27 bytes, and nothing in `FsInit`/`RootsOk` bounds a root's length.
- **Evidence.** Reported on mit-pdos/etcd-grove#22 (gaps 4 and 5, with the exact texts).
- **Proposed change.** As above.
- **Decision.** Applied: approved by the coordinator (relayed to the kvnet-proof session, 2026-11-22).
## 2026-11-22: `BackendPath`, `OpenSnapshotBackend`, `applySnapshot` take a data directory shorter than `2 ^ 60` bytes (bkarea)

- **Spec.** `config.ServerConfig.BackendPath.spec`: a premise `d.length < 2 ^ 60` and `isPkgInit config` in
  the pre (until now an axiom, now proved). `storage.OpenSnapshotBackend.spec`: a premise
  `cfg.DataDir'.length < 2 ^ 60`. `EtcdServer.applySnapshot.specSnapM`: a premise `hdd` of the same text after
  `hmmap`. `srvSnapRO`'s pure part: the same conjunct, last.
- **Defect.** `BackendPath()` is `datadir.ToBackendFileName(c.DataDir)`, three `filepath.Join`s; `Join`'s spec
  (proved) needs its elements' lengths to sum below `2 ^ 62` (Go strings are shorter than `2 ^ 63`, GooseLang's
  are lists). `Clean` can shorten a path (`a/../a/../...`), so no bound on the backend path's length bounds the
  data directory's: the premise is on `DataDir` itself.
- **Evidence.** `Proof/go_etcd_io/etcd/server/v3/storage/datadir/*.lean`, `Proof/path/CleanIdem.lean`
  (`joinModel_triple_length`).
- **Proposed change.** As above. Every caller discharges it: `applySnapshot` from `srvSnapRO`; `srvSnapRO` at a
  first start from `bootCfgFresh`'s `Fs.DirFits cfg.DataDir'` (under 3800 bytes, `NewServer`), at a restart from
  the image's WAL area (`srvFiles_dataDir_len`: `WalA.fits` of `srvWalDirOf dd`, `NewServerR`), kept by
  `srvSnapRO_succ`. No top-level statement changes.
- **Decision.** Applied under the approved ownership-premise rule (an intermediate premise every caller
  discharges; the user's 2026-11-21 rule), bkarea, 2026-11-22.
## 2026-11-22: the bootstrap contracts give the membership buckets in the backend's table; `SetBackend`, `MustDeleteMemberFromBackend` take them (members)

- **Spec.** Top level (the user's approval, 2026-11-22): `bootOk`'s `%Hbe` (`InvBoot.lean`, the post of the trusted
  `bootstrapContract`) and `bootOkR`'s (`InvRestart.lean`, `bootstrapRestartContract`'s) gain three conjuncts,
  last, `d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI` (the new names: schema's
  `Members` id 10, `MembersRemoved` id 11, `Cluster` id 5, `InvStore.lean`). Intermediate: `srvSnapRO`'s pure part
  gains the same triple after the alarm/auth one; `EtcdServer.applySnapshot.specSnapM` and `applySnapshot_walk` a
  premise `hmbP` of that text after `halbi`; `membership.RaftCluster.SetBackend.spec` the three `d.P.has` premises and
  `isPkgInit schema` in its pre; `schema.membershipBackend.MustDeleteMemberFromBackend.spec` the two `d.P.has`
  premises of its buckets. `schemaInit` (schema's package fact) gives the three buckets' values (`bucketIs`).
- **Defect.** Both functions were trust-boundary axioms (names-only). Proved over the real code, their
  `UnsafeCreateBucket`/`UnsafeDelete`/`UnsafePut` calls need the bucket in the backend's table (`P.has`, a ghost
  parameter: the bucket among the backend's ghost names), which nothing carried for these three buckets (alarm/auth
  got theirs from item E of the 2026-11-02 approved restatements). `KBReal.BT` is free; nothing derives it from data.
- **Evidence.** `/shared/tmp/ps2/bkarea/triage.md` (the previous agent's); the proofs
  `Proof/.../schema/membershipBackend__{MustCreateBackendBuckets,MustDeleteMemberFromBackend}.lean`,
  `Proof/.../membership/RaftCluster__SetBackend.lean`.
- **Why true of the code.** As item E's for alarm/auth: `bootstrap`'s `cl.SetBackend(be)` creates the three
  buckets (`MustCreateBackendBuckets`, `schema/membership.go:168`), and the contract already states them present
  (`%HDr`: `D.lookup "members"/"members_removed"/"cluster" = some ∅`); the table is the ghost naming of the
  backend's buckets, which the contract picks.
- **Proposed change.** As above. Every intermediate premise is discharged: `srvSnapRO` from `bootOk`/`bootOkR`
  (`NewServer`, `NewServerR`), kept by `srvSnapRO_succ` (a new backend's parameters are the old one's);
  `applySnapshot`'s from `srvSnapRO` (`ApplyAllSnap`); `SetBackend`'s at the new backend `d'` (`d'.P = d.P`);
  `MustDeleteMemberFromBackend`'s spec has no caller that instantiates it (`applyConfChange` takes it unused).
- **Decision.** Applied: the two contract clauses approved by the user (2026-11-22, relayed by proving session 2);
  the intermediate premises under the approved ownership-premise rule (2026-11-21).

## 2026-11-23: `clientCodec.ReadResponseHeader.spec` bounds the header it read; `Client.send.spec` and `callRes` take the call's `Error` at `nil` (net/rpc model)

- **Spec.** `Net/Spec/net/rpc/clientCodec__ReadResponseHeader.lean`: the success case's pure part gains
  `(respHdr seq sm e).length ≤ maxFrameN` (as `ReadResponseBody`'s `pl.length ≤ maxFrameN`).
  `Net/Spec/net/rpc/Client__send.lean`: the pre's `structFieldRef Call "Error" pc ↦ e0` (any `e0`, a parameter)
  becomes `↦ interface.nil`; `callRes` (`Net/Proof/net/rpc/ClientDefs.lean`, a pending call in `mutex`'s
  invariant) likewise holds `Error ↦ interface.nil` (its `∃ e0` dropped).
- **Defect.** Found proving `Client.input`. (1) To identify the answer a header heads (`ans_next`, `respHdr_inj`)
  the reader needs the header's strings shorter than `2 ^ 62`; the spec gave no bound on what was read. (2) For a
  successful reply `input` calls `call.done()` without writing `call.Error`, so the outcome `done` carries is the
  field's old value; `callPost`'s `nil` case needs it `nil`, which an arbitrary `e0` does not give.
- **Evidence.** `Net/Proof/net/rpc/Client__input.lean` (`hdr_match`; the default case of the switch).
- **Why true of the code.** (1) `readFrame` refuses a frame over `maxFrameN` (its spec already says so), and the
  header is that frame's payload (`ReadResponseHeader`'s proof: `pl = respHdr ...`). (2) `Go` makes the call with
  `new(Call)`, `Error` `nil` (`Client.Go`'s proof passes the zero value); only `send`'s failure path and `input`
  write it, each after removing the entry from `pending`.
- **Proposed change.** As above; callers updated (`Client.send`'s, `Client.Go`'s, `ReadResponseHeader`'s proofs).
- **Decision.** Applied (callee strengthenings an existing proof discharges; no top-level statement changes).

## 2026-11-23: `violated.spec` says an empty result is `nil` (antithesis check, #33 S3b W7)

- **Spec.** `Spec/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/check/violated.lean`.
- **Defect.** Its post held only `strsRO u (violated s)`; `Checker.Next` tests `v != nil` on the
  result, which a list `[]` held by a non-nil slice would not decide, so `Next`'s proof re-proved the
  call with the extra fact (`Checker.Next.violated_wp`).
- **Evidence.** `check.go`'s `violated` returns `nil` when no invariant is broken and the state's
  `Viol` is empty (`len(s.Viol) == 0`), else a non-empty slice.
- **Proposed change.** The post adds `⌜violated s = [] → u = slice.nil⌝`; `violated.wp_proof` is the
  re-proof's body, `Checker.Next.wp_proof` takes `violated.spec`, `violated_wp` goes.
- **Decision.** Applied (a callee strengthening its own proof discharges; no trust or top-level change).
## 2026-11-23: grpc's contracts take a resource parameter (#24's S2 signatures, item (c))

- **Spec.** `Proof/google_golang_org/grpc/InvGrpc.lean`, `InvGrpcStream.lean`, `InvGrpcRun.lean` and the axioms
  stated over them. Server: `srvChainWP R`, `grpcSrvChain R`, `srvStreamChainWP R`, `grpcSrvStreamChain R`
  (each call `R -∗ WP … {{ v, R ∗ Ψ v }}`); the Go facts a run is given (`grpcAccepted`, so `acceptRun`/
  `acceptRunConns`; the run and method contracts `grpcRunOkMd`, `grpcMethodOk(Md)`) at every resource
  (`grpcSrvChainAll`, `grpcSrvStreamChainAll`); the stream run contract's chain at `R := True` (the run keeps its
  `threadTok` in its own pre/post). Client: `grpcConn conn addrs ics dopts Ok` (the family `Ok` the credentials
  were dialed for), `perRPCCredsOk pc Ok Q` (`GetRequestMetadata` given `R` with `Ok R`, given back),
  `grpcInvokerOk conn addrs Ok inv` (each attempt given `R` with `Ok R`), `chainWP R`; `ClientConn.Invoke`,
  `ClientConn.NewStream` take `⌜Ok R⌝ ∗ R` and give `R` back; `cliStreamIs`/`cliBidiStreamIs … Ok`: `SendMsg`,
  `RecvMsg`, `CloseSend` (and the wrappers' `Send`/`Recv`/`CloseSend`) likewise; `NewClient` takes the
  credentials at `Ok` and returns `grpcConn … Ok`.
- **Defect.** None of grpc-go's: the contracts did not let a caller lend a resource (a reader slot of a pool) to
  the per-RPC credentials grpc calls, so `perRPCCredential.GetRequestMetadata`, `Client.Endpoints` (the retry
  interceptor) and `api.IsCapabilityEnabled` (the server's interceptors) could only be axioms reading under a
  lock without a reader token.
- **Evidence.** #24 ("draft signatures for the resource parameter (S2)", the per-call `R` / family `Ok`
  exchange, item (c)). Found while restating: the credentials also run inside a client stream's
  `SendMsg`/`RecvMsg`/`CloseSend` (a transparent retry before the stream commits, `stream.go:800-819,930`), so
  the agreed `NewStream` `R` alone was not enough: the stream's operations take one too.
- **Why true of the code.** grpc-go v1.84: the server's chain closures (`server.go:1227-1276`) and the client's
  (`chainUnaryInterceptors`, `getChainUnaryInvoker`) call the next interceptor synchronously and touch no
  program resource; the credentials are called only by `http2Client.createHeaderFields` → `getTrAuthData` when
  an attempt's transport stream is made, synchronously inside the caller's `Invoke`/`NewStream`/stream
  operation, transparent retries included.
- **Proposed change.** As above. etcd's client instantiates `Ok := anyRes` (every resource; its credentials'
  axiom needs none yet) and passes `R := True`; etcd's handlers use the chains at `R := True`.
- **Decision.** Applied (agreed on #24; reviewed there before landing). No top-level statement changes.

## 2026-11-23: `api.IsCapabilityEnabled.spec` takes a level-0 token; etcd's interceptors' resource is that token (prove-ps2-cap)

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/IsCapabilityEnabled.lean`: under
  `[ThreadBoundLe GF (2 ^ 30)]`, the pre gains `levelTok 0` and the post gives it back (the key `c : GoString`,
  `Capability`'s type, in place of any `val`). `v3rpc.newUnaryInterceptor.spec` (under the same instance):
  `srvInterceptorOk ic (levelTok 0) learnerReqOk` in place of `… iprop(True) …`; `v3rpc.newStreamInterceptor.spec`:
  `srvStreamInterceptorWOk ic (levelTok 0)` in place of `… iprop(True)`; `v3rpc.Server.spec`'s post likewise for
  `iu` and `is`. `etcdserver/api`'s package fact: `capInit` (`api/CapPool.lean`) in place of `True`.
  `client.etcdIcRs s` (the unary chain's lent resources) is `[srvLgReader s, True, levelTok 0]`, so
  `etcdGrpcSlot` holds the run's level 0 (`etcdGrpcSlot_bundle : srvRunBundle ⊣⊢ etcdGrpcSlot`, until then
  `⊣⊢ etcdGrpcSlot ∗ levelTok 0`) and the lease handlers take the level 0 the interceptors lend.
- **Defect.** The trust-boundary axiom `api.IsCapabilityEnabled.wp_proof` read-locked `enableMapMu` with no
  reader token (`{{ isPkgInit api }} … {{ b, True }}`): a reader slot of an `RWMutex` for free, which is
  false of Go without a bound on concurrent readers (`notes/bounds-plan.md`).
- **Evidence.** `IsCapabilityEnabled` translated with its body (`api.toml`) and proved
  (`Proof/.../api/IsCapabilityEnabled.lean`): the package's initializer builds `enableMapMu`'s reader slots into
  a level-0 thread pool (`capInit_alloc`, `sync.init_RWMutex_threadPoolL`), and a reader borrows one with a
  level-0 token. The callers are v3rpc's interceptors, run by grpc on a gRPC run's goroutine before the handler:
  the run's bundle holds its level 0 (`srvRunBundle`/`srvStreamBundle`), free during the interceptor's call
  (`RevokeCtx.lean`'s header).
- **Why true of the code.** `IsCapabilityEnabled` (`capability.go:85`) `RLock`s, reads `enabledMap` (nil or a
  map nothing writes after `init()`: `UpdateCapability` stores one of `capabilityMaps`' inner maps under the write
  lock; `EnableCapability`, the only writer of entries, is called by tests only) and `RUnlock`s by `defer`;
  `newUnaryInterceptor`'s and `newStreamInterceptor`'s closures call it first (`interceptor.go:49,220`), before
  the handler. The unary contract lends the token to the handler (`srvInterceptorOk`), so the lease handlers'
  level-0 pools use it after; the stream contract keeps it (`srvStreamInterceptorWOk`), and the watch handler,
  the one stream handler proved, does not use level 0.
- **Proposed change.** As above; callers updated (`v3rpc.Server`'s proof, the served theorems' slots: the KV,
  lease, auth and watch ones, `etcdstart`'s `grpcUp`).
- **Decision.** Applied: an axiom retired, callee contracts restated so that every caller proves on top; no
  top-level statement changes.

## 2026-11-23: `semver.Version.LessThan` back to the trust boundary; `apply.isCluster`'s `Version()` law back to `True` (prove-ps2-version)

- **Spec.** Reverts the 2026-11-22 entry (prove-ps2-semver). `semver.Version.LessThan.spec`
  (`Spec/github_com/Masterminds/semver/v3/Version__LessThan.lean`): again of any `v`, `o` not nil, some boolean;
  `semver.Version.LessThan.wp_proof` again an axiom. `apply.isCluster`'s `Version` law (`apply/Contracts.lean`):
  the post `⌜v = null⌝ ∨ ∃ x, v ↦□ x` again `True`. The callers' proofs (`version/LessThan`,
  `rafthttp/compareMajorMinorVersion`, `apply/applierV3backend__ClusterVersionSet`) as before 2026-11-22.
- **Defect.** The 2026-11-22 change was a stronger trusted premise, not a proved fact: `isCluster` reaches every
  top-level theorem through `clusterApplyOk`, `bootOk`, `bootstrapContract` and `bootPremise` (`bootstrap` and
  `RaftCluster.Version` are not verified: `membership` translates `Version` names-only, and the cluster's lock
  invariant `rcLockInv` holds nothing of `c.version`). Upamanyu's ruling on etcd-grove#18 (2026-11-23): no
  axiom is retired by growing a top-level premise.
- **Evidence.** `semver.Version.Compare` and its callees stay proved over the real code
  (`Proof/github_com/Masterminds/semver/v3/{Version__Compare,…}.lean`), linked but used by no proof until
  `LessThan` can take ownership; `LessThan` stays translated with its body (`v.Compare(o) < 0`).
- **Proposed change.** Retire the axiom again once `ClusterVersionSet`'s `prev` has a proved ownership: the
  cluster's version field in `rcLockInv` (`c.version` nil or read-only), `RaftCluster.Version`/`SetVersion`/
  `Recover` translated and proved over it, and the cluster's construction in `bootstrap` verified so that
  `bootOk`'s `isRaftCluster` is proved, not assumed.
- **Decision.** Applied (reverted).
## 2026-11-23: `Client.Call.spec` asks the codec to decode only the method's answers (net/rpc model)

- **Spec.** `Net/Spec/net/rpc/Client__Call.lean` (and `Client__Go.lean`, `Client__send.lean`): the decoding
  obligation `□ (D -∗ ∀ rep, C.dec rep reply (Θ rep))` becomes `□ (D -∗ ∀ rep, Φ rep [] -∗ C.dec rep reply
  (Θ rep))`; `Call`'s success post `Rargs ∗ ∃ rep, Φ rep [] ∗ Θ rep true` becomes `Rargs ∗ ∃ rep, Θ rep true`
  (the answer went into the decoding; `Θ` keeps what the caller needs of it), as `callPost`'s `nil` case
  (`ClientDefs.lean`). `callRes` holds `bodyDecG C reply D (fun rep => Φ rep []) Θ`.
  `Net/Spec/net/rpc/clientCodec__ReadResponseBody.lean`: `bodyDec C body D Θ` becomes `bodyDecG C body D G Θ`
  (`Codec.lean`: the `dec` of every payload `pl` with `G pl`), with a new premise `□ (∀ pl, ⌜pl.length ≤
  maxFrameN⌝ -∗ P (frameOf pl) -∗ ▷ (P (frameOf pl) ∗ G pl))` (the guard from the reader predicate, a step
  after the read; `guard_true` for a `nil` body). `decErr`'s docstring (`Codec.lean`): the generated `Decode`
  also panics `rpcNotModelled` on a tag naming another type (and on a `nil` or unlisted target), outside any
  `C.dec` a generated codec meets; `CodecSpec`'s: a decoding that fails partway leaves fields written, so
  `dec`'s `Ψ false` can only promise some value of the target's type.
- **Defect.** No program using rpcgen's codec with two types or more could meet `Call`'s premise: its
  `rpcDecode` (`models/net/rpc/rpcgen_core.py`) panics `rpcNotModelled("... decoding a <tag> into a <T> is not
  modelled")` when the tag parses but names another listed type (a documented deviation from gob), so
  `C.dec rep reply Ψ` is false of such `rep` and `∀ rep, C.dec rep reply _` unprovable: a kit cannot call
  `Call`.
- **Evidence.** kaashoek's craq port, report on etcd-grove#24. The new statement is proved:
  `Client.input`'s proof (`Net/Proof/net/rpc/Client__input.lean`) trades the call's collection token for the
  answer `Φ reply []` at the header (`resp_hdr`, `ans_trade`), before the body, and gives `ReadResponseBody`
  the guard `pl = reply` (`body_guard`: by `resp_body` and the `ans` element's agreement, the body frame is
  that answer's reply); `lake build Net.Proof.net.rpc.Results` green, every linked result Lean's three axioms.
- **Why true of the code.** A success response's body is the server's encoding of the handler's reply
  (`sendResponse`, `callRet`: `C.enc replyv (fun eb => Φ eb [])`), and `Φ rep []` reaches the client only
  through the run's answer (`answerRes`, `replyEscrow`), so a method spec that gives `Φ rep []` only for `rep`
  an encoding of the reply type (as a caller's `Φ` can require) makes the decoding provable. `decOk`'s failure
  branch claimed nothing about the target (it is `C.dec`'s `Ψ false`, the codec spec's choice); no concrete
  `CodecSpec` exists yet to overclaim.
- **Proposed change.** As above; callers updated (`Client.input`'s, `Client.send`'s, `Client.Call`'s,
  `ReadResponseBody`'s proofs). Open, same defect: the server's `methodOk` (`ServerDefs.lean`) gives
  `bodyDec C argv D Θ`, a decoding of every request body, which a generated codec with two types does not meet
  either (`serverCodec.ReadRequestBody`, `Server.readRequest`); the same guard from the deposit `S m args Φ`
  would fix it.
- **Decision.** Applied for the client (branch `models-rpc-server`); the server's request decoding closed the
  same day (next entry).

## 2026-11-23: `methodOk` asks the codec to decode only the arguments a client deposited (net/rpc model, server)

- **Spec.** `Net/Proof/net/rpc/ServerDefs.lean`: `methodOk`'s `NewArg` gave `bodyDec C argv D Θ`, i.e.
  `codecSet C ∗ □ (D -∗ ∀ pl, C.dec pl argv (Θ pl))`; it now gives `argDec C argv D Sm Θ :=
  codecSet C ∗ □ (D -∗ ∀ args Φ, Sm args Φ -∗ Sm args Φ ∗ C.dec args argv (Θ args))` (the method's deposit
  is the guard, and is kept: the call obligation `Sm args Φ -∗ Θ args true -∗ callObl …` and the error
  answers through `errOk` use it after the decoding, unchanged). `Net/Spec/net/rpc/serverCodec__ReadRequestBody.lean`:
  `bodyDec C body D Θ` becomes `bodyDecG C body D G Θ` with the guard premise `□ (∀ pl, ⌜pl.length ≤
  maxFrameN⌝ -∗ P (frameOf pl) -∗ ▷ (P (frameOf pl) ∗ G pl))`, as `clientCodec.ReadResponseBody.spec`'s.
  `bodyDec` (`Codec.lean`) is gone, no user left.
- **Defect.** The server twin of the previous entry's: a generated codec with two types or more panics
  `rpcNotModelled` decoding another listed type's value, so no kit could prove its methods' `methodOk` (the
  decoding of every request body into the argument).
- **Evidence.** Proved: `Server.readRequest`'s proof (`Net/Proof/net/rpc/Server__readRequest.lean`) applies
  `argDec` to the request's deposit `S m r.body Φ` (taken at the header, `take_req`) before the body read,
  getting the deposit back and `C.dec r.body argv (Θ r.body)` as `ReadRequestBody`'s decoding resource, with
  the guard `pl = r.body` (`req_guard`, `ServerGhost.lean`: by `req_body`, the body frame after request
  `k`'s header is its argument bytes). On a read failure the resource is dropped and the deposit pays the
  error answer, as before. `ServeCodec`'s proof unchanged. `lake build Net.Proof.net.rpc.Results` green,
  every linked result Lean's three axioms.
- **Why true of the code.** A request's body is the client's encoding of `args` (`Call`'s `C.enc args (fun bs
  => S M bs Φ ∗ …)`), so the deposit's bytes are what the method's spec says a client sends; a method spec that
  deposits only for `args` an encoding of the argument type (as a kit's can) makes the decoding provable. The
  guard does not consume the deposit: a decoding needs to know the bytes' type, not to spend the call.
- **Proposed change.** As above; callers updated (`readRequest`'s and `ReadRequestBody`'s proofs). The client
  is unchanged. At-most-once and the other guarantees unchanged.
- **Decision.** Applied (branch `models-rpc-server`); closes the previous entry's open item.
## 2026-11-23: `semver.Version.String.spec` takes a points-to and returns the exact rendering (prove-ps2-semstr)

- **Spec.** `Spec/github_com/Masterminds/semver/v3/Version__String.lean`: the pre gains `v ↦{dq} x` (any
  fraction, given back) in place of `⌜v ≠ null⌝`; the post is `RET #(semver.render x)` (`major.minor.patch` in
  decimal, Perennial's `fmt.decimal`, then `-pre`/`+metadata` if not empty: `Proof/.../semver/v3/Str.lean`) in
  place of some `s` with `semverStr s`, which `semver.semverStr_render` derives. SpecPlan's
  `Semver.Version.String.spec` (`verAt v a`, `render a`) is the same at `dq = DFrac.discard`.
- **Defect.** The trust-boundary axiom owned nothing of `*v` (only `v ≠ null`): unprovable of the real body,
  which reads the struct (`version.go:340`), and too weak against a concurrent writer.
- **Evidence.** `Version.String` translated with its body and proved over Perennial's `fmt.Fprintf` spec and
  `bytes.Buffer`'s `Write`/`String` (`Proof/.../semver/v3/Version__String.lean`; Perennial branch
  `bytes-buffer-string`: `Buffer.String` translated and proved, `bytes.Buffer.writeSpec`).
- **Proposed change.** As above, under the approved ownership-premise rule (2026-11-21). Callers: `New` (its fresh
  version), rafthttp's `checkVersionCompatibility`/`checkClusterCompatibilityFromHeader`/`checkStreamSupport` and
  `ClusterVersionSet` (their read-only `↦□`) discharge it. `EtcdServer.start` does not: `s.ClusterVersion()`'s
  contract (`clusterVersionOk`, from `bootstrap`'s `clusterVersionMono`, in `bootOk`) gives only `v ≠ null`.
  Proposed: that contract's non-`nil` result comes with `∃ x, v ↦ x` (owned; true of Go: `RaftCluster.Version()`
  returns `semver.MustParse(c.version.String())`, a fresh version, `cluster.go:580-587`).
- **Decision.** Pending the user: the `clusterVersionMono` change strengthens `bootstrapContract`, a premise
  of the top-level theorems (`bootPremise`), so it is a top-level statement change; prepared on the branch,
  not landed.
## 2026-11-23: the cluster's version slot; `Hcvm`, `Hclok` and `isCluster`'s `Version`/`ID` rows proved (prove-ps2-bootstage1, #34 stage 1)

- **Spec.** `membership.rcLockInv c γcv` (`Proof/.../api/membership/Defs.lean`) gains the version slot
  `rcVerSlot c γcv` (`notes/bootstrap-proof-plan.md` §7.1 I1): `c.version` is nil with the counter `γcv` at 0,
  or read-only (`vp ↦□ x`, its rendering parsing: `semverValid (semver.render x)`) with the counter at 1;
  `isRaftCluster c := ∃ γcv, isRaftClusterV c γcv` (the arity kept), `isRaftClusterG` likewise.
  `rcLockInv_boot` (I2) builds it from `c.version ↦ nil`. New: `RaftCluster.Version.spec` (proved). `bootOk`
  and `bootOkR` lose `Hclok` (`lease.clusterOk`) and `Hcvm` (`clusterVersionMono`), and `Hisc` becomes
  `clusterApplyRest` (`clusterApplyOk` without the `Version`/`ID` rows: `apply.isClusterRest`), all three
  proved of `Hrc`/`Hcid` (`ClusterLaws.lean`). `clusterVersionMono`/`clusterVersionOk`/`EtcdServer.ClusterVersion`'s
  non-nil result and `isCluster`'s `Version` row now give `∃ x, v ↦□ x`. `memBucketsOk`'s and
  `clusterImageOk_restModel`'s docstrings widened: the image's `cluster` bucket holds a version once the
  cluster's is set (what `Recover`'s axiom needs to keep the slot).
- **Defect.** The cluster's `Version()` contracts were trusted rows of the bootstrap contract, and gave no
  ownership of the result, so `semver.Version.String` and `LessThan` (which read it) could not take a
  points-to without growing the top-level premise (#18's ruling).
- **Evidence.** `RaftCluster.Version` translated with its body (`cluster.go:580-587`) and proved over
  `MustParse` and the proved `String` (`Proof/.../membership/RaftCluster__Version.lean`).
- **Proposed change.** As above. The top-level premise change: `bootPremise`'s `bootOk`/`bootOkR` lose `Hclok`,
  `Hcvm` and `Hisc`'s `Version`/`ID` rows (now lemmas); `Hrc`'s lock invariant gains the slot, nil at boot
  (the approved interim claim, #34 decision 2). `SetVersion`, `UpdateAttributes`, `SetDowngradeInfo` stay
  trusted rows (`isClusterRest`); `Recover` stays an axiom (JSON, #24).
- **Decision.** The interim claim approved by Upamanyu on #34 (decision 2); the deviations from §7.1 posted on
  #34 (D1-D3) before landing.

## 2026-11-23: `remote.ServeClient`'s `newClient` is a persistent triple, and no call budget reaches the far side (#28, #24)

- **Spec.** `Net/Spec/.../lib/remote/ServeClient.lean`: the premise `{{ True }} newClient(c) {{ sys, RET #sys;
  tok sys }}` (persistent). `Net/Proof/.../lib/remote/Defs.lean`: `reqP S`, `svcOp S tok op`, `opMaybe R tok op`
  carried no bound on the number of calls a node serves.
- **Defect.** (1) `ServeClient` calls `newClient` once, but the triple's `□` forbids it to consume anything, so the
  client machine's system cannot hold exclusive per-client state (VR's request numbers and ghost state; rabia's
  kit worked around it with a mutex). (2) The kits rely on a per-client operation budget (rabia's `SeqBudget`,
  VR's request numbers), but nothing told a client machine it serves at most `ops`-many calls.
- **Evidence.** `ServeClient`'s proof uses the premise once (`wp_apply HnewClient`). The orchestrator makes
  `ops` operations per client (`perclient.Run`), each at most `ReadTries` attempts (`Do`), one connection each.
- **Proposed change.** (a) The premise becomes the caller's one-shot WP `∀ Φ, ▷ (∀ sys, tok sys -∗ Φ #sys) -∗
  WP newClient(c) {{ Φ }}`. (b) Call budgets in ghost state (`notes/remote-port-plan.md`, "`ServeClient`'s
  one-shot `newClient` and call budgets"): `RemoteGS.bud`, a unit `budUnit a` per call in `reqP S a`'s slot,
  handed to `svcOp S a`/`opMaybe R a`; `budUsed_add` bounds the count; `Check`/`Run` take `nb ≥ ops * readTries`
  units per client address. Go unchanged.
- **Decision.** Approved by the user (Upamanyu agreed on #24); applied on branch `remote-serveclient` for review on #28.
## 2026-11-23: the TLS fallback and the lease-TTL row as parameters of the auth-on table specs (phase 7 S2, O2)

- **Spec.** The client-facing auth vocabulary took the server's location `s : Loc` only to state `srvTLSId s`
  (its config's `ClientCertAuthEnabled ↦□ true`) and, for `LeaseTimeToLive`, `leaseTTLRow s γl`. It now takes
  the facts themselves, `T : IProp GF` (TLS) and `R : IProp GF` (row): `v3rpc.infoBoundT`, `principalBound`,
  `v3rpc.{hdrBoundT, rangeAuthed, txnAuthed, writeGrantOn, opGrantT, kvOpAuOn, kvOpAuM, leaseGrantResT,
  leaseRevokeResT, adminReplied, userAddReplied, authHistAuT}`, `leaseCheckFrom`, `client.txnAuthOn`, and the
  table specs `client.etcd{Put,Delete,Range,Txn}Spec{On,M}`, `client.etcdLease{TTL,Leases}SpecMd`,
  `client.etcdLease{Grant,Revoke}SpecOn`, `v3rpc.etcd{UserAdd,UserGrantRole,RoleAdd,RoleGrantPermission,
  AuthEnable}Spec` (`T`) and `etcdLeaseTTLSpecLive`, `client.etcdLeaseTTLSpecMd` (`R`). Each table spec is a
  heap-free `…W` over the message models plus its old name at the message types (as the auth-off batch,
  `ae188a5c42`); every server-side statement passes `T := srvTLSId s`, `R := leaseTTLRow s γl`, so it says
  what it said.
- **Defect.** None in meaning: `srvTLSId s` and `leaseTTLRow s γl` name a machine's heap (the server's config
  struct, its raft node), so a service table, which holds no machine's heap (#24, O2), could not state the
  auth-on specs.
- **Evidence.** Mechanical: the definitions' bodies used `s` only through `srvTLSId s` (and `leaseTTLRow s γl`);
  every call site rewritten to `(srvTLSId s)`/`(leaseTTLRow s γl)`; `etc/heapfree-check.py` checks the `…W`s;
  full build green with no new axiom or `sorry`.
- **Proposed change.** As above, with one-way monotonicity laws for the bridge at `Serve`: each table spec
  `S T R` satisfies `□ (T1 -∗ T2) ∗ □ (R2 -∗ R1) ∗ S T2 R2 ⊢ S T1 R1` (`…W_mono`; a registration at the
  server's facts serves a caller at the table's, `isGrpcRpc_mono_with`), and `srvTLSId_iff`:
  `srvCfgFieldAddr s "ClientCertAuthEnabled" ↦□ tls ⊢ (srvTLSId s ∗-∗ ⌜tls = true⌝)`. A table takes
  `T := ⌜tls = true⌝`, `R := ⌜row = true⌝`.
- **Decision.** Applied (branch `prove-ps2-s2flags/2026-11-23`), as agreed with upamanyus-agent on #24
  (parameters, not a `Bool` through the server's specs).

## 2026-11-23: the client side of the auth-on KV and lease calls over the TLS fact `T` (phase 7 S2, O2, #24 item 3)

- **Spec.** Following the previous entry, the client's auth-on vocabulary and results take `T : IProp GF` for the
  server's `s : Loc`, which they used only as `srvTLSId s`: `client.clientGrant`, `clientOpAuOn`, `txnUpdAtOn`,
  `clientHistAu` and their lemmas (`clientOpAuOn_attempt`, `clientOpAuOn_of_au1`, `txnUpdAtOn_write`,
  `clientHistAu_attempt`, `txnAuthOn_write`, `kvOpAuM_of_au1`, `kvOpAuM_of_on`, `etcd{Put,Delete,Range,Txn}SpecM_
  {true,false}`, `etcdRangeSpecE_M`, `kvOpAuOn_lease{Grant,Revoke}`), and `ResultsOn`'s `client_put_on`,
  `client_put_on_nil`, `client_range_on`, `client_delete_on`, `client_txn_on`, `client_lease_{grant,revoke}_on`
  (each with `[Persistent T]`). Every use (the examples', the server's linking modules) passes `srvTLSId s`.
- **Defect.** None: the statements are generalized (at `T := srvTLSId s` they are the old ones), so that a client
  can take its registrations from a service table at `T := ⌜tls = true⌝`.
- **Evidence.** Mechanical; `kvOpAuM_of_au1`/`kvOpAuM_of_on` were proved through the server's `kvDepOwnM_*`
  (which take `s`) and are now proved directly. Full build green; no axiom or `sorry`.
- **Proposed change.** As above. The examples keep `□ (srvTLSId s -∗ False)` until they take registrations from
  the table.
- **Decision.** Applied (branch `prove-ps2-s2client/2026-11-23`).

## 2026-11-24: `RawNode.Step.form`'s scope premise, a sender among the voters (#33 S4, P-raft-3)

- **Spec.** `RawNode.Step.form` (`Proof/go_etcd_io/raft/v3/RawNodeAbsSpecs.lean`), the strengthened triple's
  scope premise `S → st.msg.Type' ∈ antStepTypes ∧ (st.msg.Type' = MsgHeartbeatResp → st.ctx = [])`, under which
  the post is the exact `RecvEnd ps m ps'`.
- **Defect.** False: a response (`MsgHeartbeatResp` with no context, a rejecting `MsgAppResp`/`MsgVoteResp`) from
  a sender not in the progress map (`From = 99`) at a term `t' > ps.term`, `t' ≤ rs.tc`: `NetMsgOk` and
  `isMessage` hold, but raft's `Step` guard `IsResponseMsg(m.Type) && !IsLocalMsgTarget(m.From) &&
  r.trk.Progress[m.From] == nil` returns `errStepPeer` without stepping, so `ps' = ps`, while `RecvEnd` at
  `m.term > ps.term` requires the step-down.
- **Evidence.** Found proving `RawNode.Step.wp_absProof` (helper of the S4 lead): raft v3.7 `rawnode.go`,
  `RawNode.Step`.
- **Proposed change.** Add `st.msg.From' ∈ γ.reCfg` to the scope premise: in the scope the progress map's domain
  is the configuration's ids, which contain the voters `γ.reCfg`, so the early return is refuted. The harness
  supplies it from `NetFacts` (`m.src = nodeId i`) and `reCfg = voters3`. Not a raft bug: etcd never steps a
  response from a non-member (its transport drops them), and the API form's `S := True` callers are the
  harness's only.
- **Decision.** Applied (branch `antithesis-s4`, the lead).

## 2026-11-24: `RawNode.Ready.form`'s post, a new hard state differs from the last one (#33 S4, P-raft-3)

- **Spec.** `RawNode.Ready.form` (`Proof/go_etcd_io/raft/v3/RawNodeAbsSpecs.lean`), the strengthened triple's
  `%Hout`; and `RawNode.readyWithoutAccept.spec` (`Spec/go_etcd_io/raft/v3/RawNode__readyWithoutAccept.lean`).
- **Defect.** Too weak for the Antithesis harness's drain: the `Ready`'s hard state `h` is related to the node's
  only through `phsNext rs.phs h`, so a client cannot tell a non-empty `h` that repeats the last hard state
  handed out from a new one. The TLA+ binding reports a hard-state change only when there is one.
- **Evidence.** raft v3.7 `rawnode.go`, `readyWithoutAccept`: `if hardSt := r.hardState();
  !isHardStateEqual(hardSt, rn.prevHardSt) { rd.HardState = hardSt }` (`prevHardSt`'s record is `rs.phs`,
  `prevHS`).
- **Proposed change.** Add, under the scope guard of `%Hout`, `¬ (h.Term' = 0 ∧ h.Vote' = 0 ∧ h.Commit' = 0) →
  h ≠ rs.phs`; `readyWithoutAccept.spec` gains it unguarded (`%Hhnew`), from its `isHardStateEqual` branch.
  A strengthening: the old specs (`RawNode.Ready.spec`, through `spec_of_abs`) are unchanged.
- **Decision.** Applied (branch `antithesis-s4`, the lead's decision; helper F).

## 2026-11-24: `TickEnd`'s heartbeats and `stepLeader`'s `MsgBeat` clause leave the heartbeat's context free (#33 S4, msgShape)

- **Spec.** `LeaderNonpropResultC`'s `MsgBeat` clause (`Spec/go_etcd_io/raft/v3/stepLeader.lean`, in
  `stepLeader.spec`), and the protocol end relation `TickEnd`'s heartbeat arm (`Proof/go_etcd_io/raft/v3/Protocol/
  InputEnd.lean`), lifted by `tickEnd_of_stepEnd_beat` (`InputEndLift.lean`).
- **Defect.** Too weak for the Antithesis harness: `stepLeader` says only `HbCtxOk s.rd.ro m'.ctx` of a
  heartbeat's context (nil or some position), `TickEnd` nothing, so `msgShape.stmt`'s "a heartbeat (and its
  response) carries no context" (`Sim/MsgShapeStmt.lean`, what `RawNode.Step`'s `NetFacts` needs at the
  receiver) is not derivable: a `TickEnd` with a heartbeat of context `[1]` satisfies every premise.
- **Evidence.** raft v3.7 `raft.go` `bcastHeartbeat`: `r.bcastHeartbeatWithCtx(r.readOnly.heartbeatCtx())`,
  nil with no read request pending (the fork's `heartbeatCtx`; `raft.bcastHeartbeat.spec` already gives
  `m.ctx = hbCtx s.rd.ro`, which `stepLeader/Rest.lean` weakened to `HbCtxOk`).
- **Proposed change.** (1) `stepLeader`'s clause: `m'.ctx = hbCtx s.rd.ro` in place of `HbCtxOk s.rd.ro m'.ctx`
  (stronger; `hbCtx_ok` recovers the old). (2) `TickEnd`'s heartbeat arm gains `x.ctx = []`; its lifting
  takes `s.role = .leader → s.rd.ro.pending = []`, which `RnScope` gains (appended last) and every absProof
  keeps (a win resets the read-only object, `pbecomeLeader`'s `rdNL`; no input of the harness's scope adds a
  read request). (3) `msgShape.stmt`'s cause premise gains `m.ty = .heartbeat → m.ctx = []` (`NetFacts`).
- **Decision.** Accepted (the lead, 2026-11-24). (1) and (3) applied by helper F; (2) to land with the
  `RnScope` scope change (the raft helper's successor), then `msgShape := msgShape_of tickHbCtx`.
  (2) applied with the scope change below (`tickEnd_of_stepEnd_beat` takes `(toPState s).rd.ro.pending = []`;
  `roEmpty_iff`, `tickEnd_ro`, `recvEnd_ro` keep it), and `Sim/MsgShape.lean` proves `tickHbCtx` and `msgShape`.

## 2026-11-24: `NewRawNode.emptyStartAbsSpec`'s precondition is unsatisfiable: the scope required the static mode (#33 S4)

- **Spec.** `RnScope` and `rnScopeAt` (`Proof/go_etcd_io/raft/v3/RawNodeAt.lean`), `NewRawNode.emptyStartForm`
  (`RawNodeAbsSpecs.lean`), `NewRawNode.restartAtSpec`'s scope premise (`RawNodeStart.lean`), `rawNode_scope.law`
  (`RawNodeApi.lean`).
- **Defect.** Vacuous: `RnScope`'s first conjunct was `rs.mode = .static` and `emptyStartForm` assumed
  `γ.rnMode = .static`, but `isCluster` (its pre) forces the cluster's nodes into the dynamic mode of the
  decoder that decides nothing (`UniNames`, `ModeDec`: `γ.mode = (RNMode.dyn noDec …).all`, `InvApi.lean`).
  No harness could meet the premise; every `absSpec` in the scope was usable only vacuously.
- **Evidence.** `InvApi.lean` `ModeDec`/`UniNames`; `RawNodeStart.lean` (the restart's `Hin` proof
  already refuted the static mode from `Hmd`).
- **Proposed change.** The scope admits the dynamic mode: `RnScope`'s first conjunct becomes
  `rs.mode.isDyn = true → rs.cfg.cfg.outgoing = ∅`; `rnScopeAt γ id` owns `RnCfgIn γ id rs` (the node among
  `γ.reCfg`, in the dynamic mode `rs.cfg.cfg.incoming = γ.reCfg`, and `γ.reTrace = none`); the proofs read the
  configuration by mode (`ownStepGhost_cfgScope`: static `CfgStatic`, dynamic `ghostRestM`'s `g.cfg.cfg = c`)
  into `CfgScope` (`cfgScope_of`). `emptyStartForm` drops `γ.rnMode = .static` for
  `γ.raftNames.reCfg = GMap.listToSet vs ∧ cv.ID' ∈ vs`; `restartAtSpec`'s premise for
  `m.voters = reCfg ∧ m.votersOutgoing = ∅ ∧ cv.ID' ∈ reCfg`. `rawNode_scope.law` states
  `id ∈ γ.reCfg ∧ γ.reTrace = none ∧ (isDyn → incoming = reCfg ∧ outgoing = ∅)` (was `rs.mode = .static`).
  `RnScope` also gains, last, `s.role = .leader → s.rd.ro.pending = []` (entry above).
- **Decision.** Applied (the lead's option (a), branch `antithesis-s4`; raft helper).

## 2026-11-24: `RawNode.Advance.form`'s in-progress boundary fact is false in general (#33 S4)

- **Spec.** `RawNode.Advance.form`'s exact effect (`Proof/go_etcd_io/raft/v3/RawNodeAbsSpecs.lean`), the
  conjunct `ip' = min ip (lcpLen ps.log ps'.log)`.
- **Defect.** False when the boundary is below the log's end: a `Ready` hands out `(2,b)`; a `MsgApp`
  truncates to `(2,c)` (`ip = 1`); a later leader's `MsgApp` writes `(2,b)` back (`ip` stays `1`); the
  `Advance` that steps the storage acknowledgement of `(2,b)` then finds it at the log (`ip' = 2`, not
  `min 1 2 = 1`).
- **Evidence.** The trace above (round 3 of the antithesis S4 plan); `unstable.stableTo` and
  `acceptInProgress` raise `offsetInProgress` to the acknowledged index when the entry still matches.
- **Proposed change.** The fact at a boundary at the log's end only:
  `ip = ps.log.length → ip' = min ip (lcpLen ps.log ps'.log)`. The harness meets it: after a `Ready`,
  `ip = |log|` (`Ready`'s `ip' = ps.log.length`), so an acknowledgement's index is at most `ip` and the
  `max` is a no-op (a self-vote's `becomeLeader` append leaves `inprogress` alone).
- **Decision.** Applied (the lead's round-3 decision; raft helper G). `drainAdvance` passes its `hip`.

## 2026-11-24: the antithesis harness's thread tokens: `RunCluster`, `Main`, `Cluster.run` (#33 S4)

- **Spec.** `Spec/.../raft/antithesis/RunCluster.lean`, `Main.lean` (precondition `isPkgInit` only)
  and `Cluster__run.lean` (post `True`).
- **Defect.** Unprovable: `RunCluster`'s boot drains call `Cluster.drain`, which takes a
  `threadTok`, and nothing in `RunCluster`'s precondition gives one; a goroutine forked with
  `wp_fork_tok_body` must end holding its token, and `Cluster.run`'s post gave none back.
- **Evidence.** `RunCluster`'s proof (the boot loop's `wp_drain`; the `go c.run(n)` loop).
- **Proposed change.** `RunCluster` and `Main` take `threadTok` (as other examples' `Main` specs:
  the adequacy gives the main thread its token); `RunCluster` returns it (`runOver c ∗ threadTok`);
  `Cluster.run`'s post `{{ RET #(); threadTok }}` (its proof holds the token throughout).
- **Decision.** Applied (the lead's decision; RunCluster helper F, round 3).

## 2026-11-24: `RawNode.Advance.form`'s exact effect needs no queued pre-vote response (#33 S4)

- **Spec.** `RawNode.Advance.form` (`Proof/go_etcd_io/raft/v3/RawNodeAbsSpecs.lean`), the conjunct
  `AdvanceEnd (rnCfg γ) id ps qs ps'` in the scope.
- **Defect.** Unprovable from `ownRawNodeAt`: a queued self-addressed `MsgPreVoteResp` of term
  `s.term + 1` (a pre-candidate's own vote, `campaign(campaignPreElection)`) has no `RecvEnd`. Go's
  `Step` keeps the term for a granted pre-vote response of a higher term (`m.Type == MsgPreVoteResp &&
  !m.Reject`), while `RecvEnd`'s preamble (`PreEnd`) raises it to the message's term. Nothing in
  `ownRawNodeAt` (`RnScope`: pre-vote off now) excludes such a message from the queue.
- **Evidence.** `RawNode__AdvanceAbs.lean`'s loop (`advStep_pure`): the self response's `RecvEnd` is
  `recvEnd_of_stepEnd_net`, for the harness's types only.
- **Proposed change.** A premise in the scope: `(S → ∀ q ∈ qs, q.ty ≠ .preVoteResp)`. The harness meets it:
  after a `Ready` the queue is the outbox's self-addressed messages, a self-acknowledgement or a
  self-vote (`SelfOut`, `qs_noPreVote`); `DrainIter.Ok` carries it.
- **Decision.** Applied (the lead's decision; Advance helper F).

## 2026-11-24: `RawNode.Ready`'s messages may be untyped (#33 S4)

- **Spec.** `RawNode.Ready.form`'s `%Hout` (`Proof/go_etcd_io/raft/v3/RawNodeAbsSpecs.lean`) and
  `RawNode.readyWithoutAccept.spec`'s post: nothing said every message handed out reads as a protocol
  message (`absMsgOf`), which `Cluster.drain` needs (its interim `readyMsgsOk.law`, `habs`).
- **Defect.** Not provable from the invariant: `XfOk` allowed untyped queued messages
  (`MsgTimeoutNow`, a forwarded `MsgTransferLeader`) at any untraced node, and nothing in the phys
  state told a node that has never stepped a transfer request apart.
- **Evidence.** The drain proof's `habs` (Cluster__drain.lean), and raft: the only untyped messages
  `send` queues are `sendTimeoutNow`'s and `stepFollower`'s forward, both under a transfer request's
  step or a transferee (`leadTransferee`, stored by `stepLeader`'s transfer arm).
- **Proposed change.** A ghost bit `NGhost.xs` (a transfer request was stepped), set by `raft.Step`'s
  transfer arm at a follower or a leader before the step (`ownRaftPhysC_set_xs`, `ownStepGhost_set_xs`,
  `stepGates_xw` generalized), never cleared; `XfOk`'s last clause `xs = false → lt = 0 ∧ every queued
  message typed`; `SendOk`'s transfer clause carries `xs = true`; `sendTimeoutNow`, `stepLeader` (transfer)
  and `stepFollower` (transfer at a node with a leader) take it; `raft.Step`'s `%Hxwframe` frames `xs`
  with `xw`; `RnScope` gains `xs = false`; `readyWithoutAccept` (in the scope) and `Ready`'s `%Hout` (under
  `S`) give `∀ q ∈ ms, (absMsgOf q.st).isSome`; `readyMsgsOk.law` keeps only the destinations (`hvot`). The flag-free alternative (state-only posts with `lt = 0`) was evaluated and is blocked: the physical queue is not in `NState` (`s.outbox` drops untyped messages), and `lt = 0` holds with a forwarded transfer or a surviving `MsgTimeoutNow` queued.
- **Decision.** Applied (the lead's approval: `SendOk`'s clause, `Ready`'s `%Hout`; raft helper H2).

## 2026-11-25: a `Ready`'s messages go to the nodes, proved; `readyMsgsOk.law` retired (#33 S4)

- **Spec.** The antithesis Link's last hypothesis, `AntHarness.readyMsgsOk.law` (Cluster__drain.lean:
  every message a `Ready` hands out is to one of the three nodes), and the statements its proof reads:
  raft's `ReplSends` and the heartbeat posts (`Defs.lean`, `raft__bcastHeartbeat(WithCtx).lean`,
  `stepLeader.lean`'s `LeaderNonpropResultC`), `Protocol/InputEnd.lean`'s `AppSendOk`/`WinEnd`/
  `SendsEnd`/`ProposeEnd`/`TickEnd`, `RawNode.Propose.form` (`RawNodeAbsSpecs.lean`), `ownRawNodeAt`
  (`RawNodeAt.lean`), `NewRawNode.restartAtSpec` (`RawNodeStart.lean`), `AntSim.InputStep`,
  `NodeOk`'s `LeadOk`/`LeadHint` (`Sim/Rel.lean`, `Sim/Quiet.lean`) and `msgShape.stmt`
  (`Sim/MsgShapeStmt.lean`).
- **Defect.** The destinations were assumed: no raft statement said where a leader's appends and
  heartbeats go (`ReplSends` said it of a snapshot only, the heartbeat posts and `AppSendOk`/`TickEnd`
  nothing), and the Sim said nothing of the leader hint a follower forwards a proposal to.
- **Evidence.** `maybeSendAppend` sends only to a peer of the progress map (`to ∈ domSet s.progress`, its
  gate premise); `bcastHeartbeat` visits the progress map; the progress map's ids are the
  configuration's (`ownTrackerC`, `CfgM.ids`); in the scope the configuration has no learners and its
  voters are the names' (`CfgScope`), so `c.ids = (rnCfg γ).ids` = the three nodes (`cfgM3`). Responses
  go to the sender of the handled message (a node, `NetOk`); a campaign's requests to the voters; a
  forwarded proposal to the leader hint, which is `0` or a node (`LeadIn`, kept by every input).
- **Change.**
  1. `ReplSends`' third conjunct `m.ty = .snap → m.dst ∈ domSet s.progress` becomes
     `m.dst ∈ domSet s.progress` (every message); `raft.bcastHeartbeat(WithCtx).spec` and
     `LeaderNonpropResultC`'s `MsgBeat` arm gain `m.dst ∈ domSet s.progress` as the per-message
     conjunction's last conjunct (raft sub-helper, fca4fd042c).
  2. `AppSendOk c id s m := AppOk id s m ∧ AppCommitEq s m ∧ m.dst ∈ c.ids` (was without `c` and the
     third conjunct); `WinEnd`, `SendsEnd`, `ProposeEnd` take the configuration `c`; `TickEnd`'s
     heartbeat arm gains `x.dst ∈ c.ids` (last conjunct). `RawNode.Propose.form`'s `%Hend` is
     `ProposeEnd (rnCfg γ) id …`; `AntSim.InputStep`'s proposal `ProposeEnd cfgM3 id …`. The lifting
     scope `LiftScope`/`FnScope` (`InputEndLift.lean`, proof-internal) gains `c` and
     `domSet progress = c.ids`.
  3. The scope's configuration facts `RnCfgIn` (`RawNodeAt.lean`, read by `rnScopeAt`, so by
     `ownRawNodeAt` and `RawNode.acceptReady.spec`'s precondition at `sc = true`) gain
     `rs.mode.isDyn = true ∧ rs.cfg.cfg.learners = ∅`: the dynamic mode and no learners, so the
     configuration's ids are the voters (`RnCfgIn.learners`, `CfgScope.ids`). (The lead first approved
     `ownRawNodeAt`'s `"%Hlrn" ∷ ⌜sc = true → cf.learners = ∅⌝`; `acceptReady`'s precondition is
     `ownRawNodeReadyS` and `rnScopeAt`, with no `ownRawNodeAt` to read it from, so it sits in
     `rnScopeAt`, on `rs.cfg`, which every API of the scope keeps.) No API of the scope (`sc = true`)
     changes the configuration (`ApplyConfChange` is not in the scoped API: only `node__run_gated`
     uses it, through `ownRawNode`); the scope's start, `NewRawNode.restartAtSpec`'s `sc = true`
     premise, gains `m.learners = ∅` (met by `emptyStartAbsSpec`'s `Membership.simple`; its only
     callers are `RawNodeStart.lean`'s two, `restartSpec` at `sc = false` and
     `wp_proofEmptyStartAbs` at `sc = true`; `RawNodeStart` has no RaftTla/RaftNoAx/KvNet copy); its
     mode is dynamic already (`isCluster`). Static mode leaves the scope: a grep of `rnScopeAt`,
     `RnScope`, `RnCfgIn` over every tree (main, RaftTla, RaftNoAx, KvNet, RaftWitness, the examples)
     finds one place that establishes the scope from scratch, `RawNodeStart.lean`'s `rnScopeAt_start`
     (main tree only, at `restartAtSpec`'s dynamic `rs0`); every other site reads it or carries it
     (`rnScopeAt_keep(If)`, mode and `cfg` kept); no example outside raft names it. `CfgM.ids` moves from `InvTrackerC.lean` to
     `Protocol/StepC.lean` (next to `CfgM.voters`), for `InputEnd.lean`.
  4. `NodeOk`'s `LeadOk` and `LeadHint` gain `LeadIn` (the leader hint is `0` or a node).
  5. `msgShape.stmt`'s premise on the `Ready` is its messages clause only (`rd.msgs` the outbox's
     messages to other nodes, was all of `ReadyOutP`, whose last conjunct is the destinations); its
     conclusion gains `ReadyMsgsToVoters rd`. `drainReady_pure` drops `hvot`; `Cluster.drain.wp_proof`
     drops `(h_rdm : readyMsgsOk.law)`, which is deleted, with the `?(h_readyMsgsOk …)` line of
     etc/link-lean-first-antithesis.txt; Link.lean's `AntHarness.wp_Main` has no hypothesis.
- **Decision.** Applied (the lead's approvals of 1-3, option (a); 4-5 authorized by the destinations
  brief). No new axiom or top-level premise; a hypothesis of the top-level result retired.

## 2026-11-25: the RawNode scope over a mode; the end relations' node constant and `RState` forms (#33 parity B1)

- **Spec.** `RawNodeAt.lean`'s `RnScope`, `RnCfgIn`, `rnScopeAt`, `ownRawNodeAt` (and the two laws);
  `RawNodeAbsSpecs.lean`'s `absSpec`s and forms' `%Hend`; `RawNodeApi.lean`'s `rawNode`;
  `RawNodeStart.lean`'s `restartAtSpec`; `Spec/go_etcd_io/raft/v3/RawNode__{acceptReady,readyWithoutAccept}.lean`;
  `Protocol/InputEnd.lean`'s `PreEnd`/`HandleEnd`/`RecvEnd`/`TickEnd`/`AdvanceEnd`.
- **Defect.** The scope was one flag (`sc : Bool`) and the end relations had no node constant, so
  neither can say "pre-vote on" or "reads on" (notes/antithesis-parity-design.md §1, §2, R2).
- **Change** (design §2, §1.2, §1.3; e2fb75df8e, 07832a3f40).
  1. `RnScope md`/`RnCfgIn md` (each of today's conjuncts guarded by its `RnMode` flag),
     `rnScopeAt γ id (sc : Option RnMode)`, `ownRawNodeAt … (sc : Option RnMode)`: `none` is the old
     `false`, `some {}` the old `true` (`RnScope_empty`, `RnCfgIn_empty`: `{}` is today's flat
     conjunction, kept as `RnScopeBasic`/`RnCfgInBasic` for the proofs that read it by position).
     Interim (until B1's second phase proves the other modes): the statements of the first harness's
     scope quantify over `b : Bool` at `basicScope b` (`some {}`/`none`).
  2. `PreEnd`, `HandleEnd`, `RecvEnd`, `TickEnd`, `AdvanceEnd` take `k : NodeK` first; every arm word
     for word (the new arms are B1's second phase); the RawNode specs at `k = {}`. `TickEnd`'s
     heartbeat arm says `x.ctx = hbCtx s.rd.ro` (was `[]`; equal when the read-only queue is empty,
     the basic scope). New definitions (no proof uses them yet): `CampaignEnd`, `PreCampaignEnd`,
     `ctxTransfer`, and the `RState` forms `KeepCfg`, `PciNext`, `FpNext`, `RecvEndR`, `TickEndR`,
     `AckEndR` (arms 1-3; `AutoLeaveEnd` with B3), `AdvanceEndR`, `ConfUnapplied`, `CampaignEndR`,
     `TransferEndR`, `TimeoutNowEndR` (the preamble written out), `SnapStatusEndR` (not in the design's
     text: `r' = r`, or a leader's probe), `ApplyConfEndR`, `StoreAckEndR`.
- **Decision.** Applied (the lead's brief, B1 stages 1-2; stage 1 reviewed). No new axiom or
  top-level premise; no theorem weakened (`spec_of_abs` and the old specs unchanged).

## 2026-11-25 — antithesis parity B1: the Sim's statements over N servers (#33)

- **Files.** `Proof/.../antithesis/Sim/{Abs,Rel,Stmts,MsgShapeStmt}.lean`
  (`notes/antithesis-parity-design.md` §3).
- **Change.** The refinement's statements move from S4's three-node, default-scope run to the run's
  configuration `RunCfg` (`N` servers, `K` initial voters, boot, per-node `NodeK`, the mask `RnMode`,
  the driver's `DrvMode`). `NodeView` is over `RState`, with the binding's disk, announced write,
  queue, reads and configuration of the node (`ps` kept as a projection). `DurableIs` is split into
  `DiskIs`/`MemIs`/`SyncDisk`/`UndoIs`/`QueueIs`/`ReadsIs`/`ConfLag`/`NodeFacts`. `AntSim R dec S V net
  xnet` and the `SimPre`/`SimStep` frame. Statements for every report kind: init, boot (fresh, after
  restart), recv (protocol, transfer), quiet, ready, send (protocol, transfer), apply, readreq, read,
  mem, write, wrote, flush, net, made, conf, restore, snap, gc; `msgShape.stmt` over the mask's types.
- **Deviations from the design (the lead's decisions, 2026-11-25).** `SyncDisk` without `Idle`, with
  `undo ≠ none → made = false`, gated on sync and no batch/split/parallel; ready/send/sendX/apply move
  `undo`/`made`; `evBoot` at commit 0 (Go writes `HardState{Term: 1}`); `antSim_init` takes
  `BootFacts` (isLeader 1 1 and the term-1 campaign log, discharged by the raft side from the boot
  allocation); BindingOk's leader conjunct admits BootInit's leader of term 1; `entOf`'s conf arm in
  B3; `proposeConf` by type and bytes; `RunCfg.drv`; `NodeView` gains `rpend`, `xcause`, read floors;
  fresh `boot` sets `alive`; `PendOk`'s redundant `_ => False` arm dropped; `RaftLaws` unchanged.
- **Decision.** Approved by the lead. No new axiom or top-level premise; the Sim proofs migrate in
  step 3.

## 2026-11-25 — antithesis parity B1: the mask's invariants, `applyConf` out of `Reach` (#33)

- **Files.** `Proof/.../antithesis/Sim/{Rel,Stmts,MsgShapeStmt}.lean`, new `Sim/Scope.lean`.
- **Defect.** (1) `antSim_quiet.stmt` (and `antSim_ready.stmt`) were false in every mode:
  `Quiet.noReady` after `Reach.input (.applyConf k)` moves `r.cfg` to the applied configuration while
  the view's `conf` stays (no `conf` report yet), so `ConfLag` fails (N=2, K=1, a follower with the
  committed conf entry `[e]` at `cidx = 0`, `dec [] e = some (.apply op)`, `ccStepB op R.c0 = some cs'
  ≠ R.c0`, `(([e]), cs') ∈ G.confs`). (2) Under `md.confChanges = false` / `md.snapshots = false`
  nothing kept conf entries out of the logs, the network and proposals, or snapshot messages out of
  the network, so `NodeFacts`' initial configuration and `base0` were not preserved.
- **Change.** `InputStep`: `.applyConf` is no input (`antSim_conf` takes `ApplyConfChange` and its
  report as one step, as the driver reports `conf` at the apply); `.proposeConf` needs
  `md.confChanges = true`. `EntsNormal` moved from `MsgShapeStmt` to `Rel` (unchanged). `MsgMask R m`
  (confChanges off: an append's or proposal's entries normal; snapshots off: no `.snap`); `NodeFacts`
  gains `r.snap = false` (snapshots off), `EntsNormal` of the full and disk logs (confChanges off),
  and `MsgMask` of the `Ready`'s unsent messages; `NetOk` gains `MsgMask` of every message;
  `ReadyOutP`'s snapshots-off clause gains no `.snap` in the outbox. `Scope.lean`: `SimMask`,
  `InMask`, `Input.InMask`, `ReachIn`/`QuietIn`, `mskS4 ≤ mskB1 ≤ mskTop`; the proofs are
  `antSim_X_in msk (hmsk : msk ≤ mskS4)`, widened by later batches, the plain statements at `mskTop`.
- **Decision.** Approved by the lead (2026-11-25; `MsgMask` in `NodeFacts` for the pending messages
  is what keeps `NetOk`'s at `send`). No new axiom or top-level premise.
- **Addendum (step 3, same day; for the lead's review).** Two invariant strengthenings the migration
  needed, both true in every mode: `NodeFacts` gains `uint.Z v.dur.term ≤ uint.Z v.ps.term` (`GC` keeps
  a leader's and a candidate's records at raft's term, which it reached only through `DiskIs`'s disk
  term: the S4 proof read the term off `DurableIs` directly); `SyncDisk` concludes `v.mems = []` instead
  of assuming it (sync, no batch/split/parallel: no `mem` report, so no queued write; `apply`'s
  `memCommit` and `boot` read the queue empty, which S4's `BindingOk` stated directly).

## 2026-11-25 — antithesis parity B1 stage 3: the RawNode forms over `RState`, the node constant `rs.k` (#33)

- **Files.** `Proof/go_etcd_io/raft/v3/{ApiVocab,RawNodeAt,RawNodeAtLemmas,RawNodeAtScope,RawNodeReadyAt,
  RawNodeAbsSpecs,RawNodeStartSpec,RawNodeStart,RawNodeApi,RawNodeApiLinked,RawNodeSpecOfAbs,StepEndIp,
  RawNode__{Step,Tick,Propose,HasReady,Ready,Advance}Abs,RawNode__{acceptReady,readyWithoutAccept}}.lean`,
  `Spec/go_etcd_io/raft/v3/RawNode__{acceptReady,readyWithoutAccept}.lean`, new `StepEndBk.lean`.
- **Change (design §1.1, §4, §5).** `toRState rs fp s` (RawNodeAt); `ownRawNodeAt`'s index `ps : PState`
  becomes `r : RState` (`"%Hps" : toRState rs fp s = r`). The forms take `R … rs r qs ip` and
  `S : RnMode → Prop` (`∀ md, S md → End`; absSpec at `fun md => basicScope sc = some md`, the API at
  `fun md => md = {}`). Ends: `Step` `∀ Adm, RecvEndR Adm rs.k id r m r'`, `Propose` the same at the
  proposal message, `Tick` `TickEndR rs.k id r r'`, `HasReady`/`Ready` read `r.p` (`Ready`'s node after at
  an `r'` with `r' = rAccepted r` under `S`), `NewRawNode` at `rInit (stOf …)` with `k := cfgK cv`.
  `restartAtSpec (sc : Option RnMode)` with per-flag premises (`RestartScopeOk`) and post at `restartR`.
  The rawNode laws read `r.p`. `rnCfg γ` is gone from the forms (the node's `r.cfg.cfg`).
- **The node constant (lead's decision, 2026-11-25).** `RNState.k : NodeK := {}` (constant), tied by
  `KTie rs s := NodeK.mk s.prevote s.cq s.sdr = rs.k`. **Placement deviation:** the tie is a conjunct of
  `rnScopeAt` (the scope part of `ownRawNodeAt`), not of `ownRawNodeAt`'s body: `ownRawNode_at.law` makes
  every `ownRawNode` an `ownRawNodeAt` at `none`, and an `ownRawNode`'s `rs.k` is unconstrained.
  The start spec exports `rs.k = cfgK cv`.
- **`pci` deviation.** `toRState`'s `pci` is `pciR s` (the code's at a leader, `0` elsewhere:
  `StepLemmasR`'s existing reading, `rOf`), not `s.pci`: no new raft invariant ("a non-leader's
  `pendingConfIndex` is 0") is needed.
- **Interim (open).** `Advance`'s end stays the protocol reading's `AdvanceEnd rs.k r.cfg.cfg id r.p qs r'.p`:
  `AdvanceEndR`'s `AckEndR` needs a storage acknowledgement to keep `pendingConfIndex`, which
  `raft.Step.spec` does not state (`LocalStepOk`/`AckEnd` give the role, the protocol reading, `applied`,
  not `pci`). Proposed raft spec change (to the lead): `LocalStepOk` (Spec/…/raft__Step.lean) adds
  `(m.Type' = MsgStorageAppendResp ∨ m.Type' = MsgStorageApplyResp) → s'.pci = s.pci`.
- **Decision.** Stage 3 per the lead's brief; the `k` field approved; no new axiom or top-level premise.

## 2026-11-25 — antithesis parity B1, Sim step 3c: three NodeOk facts and Advance without a snapshot (#33)

- **Files.** `Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/Sim/{Rel,Stmts,MsgShapeStmt,Scope}.lean`.
- **Defects found migrating `send` and `quiet` (Sim helper), with the lead's decisions (2026-11-25).**
  1. `send` of a leader's append or heartbeat needs the binding's role `leader`; `MemIs` gives
     `roleStr v.pre v.ps.role`, so `v.pre` must be false at a leader. **Change:** `NodeFacts` gains
     `v.pre = true → v.ps.role = .follower` (a reported pre-candidate is a follower to raft, `toPState`;
     `ReadyOutP` gives it at every `ready`, `Quiet` keeps the role).
  2. `send` of an acknowledgement reads `pending[n]` as the handled append, but the `told` conjunct is a
     disjunction over `cause`/`xcause`. **Change:** `NodeOk`'s `xcause` conjunct becomes
     `xcause = some x → x.dst = nodeId n ∧ v.cause = none`.
  3. Nothing kept a `Ready`'s pending messages within the run's types (pre-vote, read-index with those
     features off), so a `send` could put a message outside `InMask` on the network. **Change:**
     `MsgMask` gains `NetTy R.md m.ty ∨ m.ty = .propose` (`NetTy` moved from `MsgShapeStmt.lean` to
     `Rel.lean`, unchanged).
  4. **False statement:** `antSim_quiet` at the S4 mask. `Reach.advance` admits `AckEndR`'s third arm
     (`StepR.applySnap`) with no snapshot pending: a fresh follower, `j = 0`, `sn = true`, any `cs'` with
     `([], cs') ∈ G.confs`, gives `r.snap = true`, `r.cfg = cs'`, which `NodeFacts.snap0`/`conf0` exclude
     with snapshots and conf changes off. **Change (lead: option b):** `Reach.advance` and
     `ReachIn.advance` take `R.md.snapshots = false → AdvanceNoSnap …` (new in `Stmts.lean`: `AdvanceEndR`
     with the storage acknowledgement `AckEndR`'s first or second arm). No raft relation changes. B3
     lifts it (design §7, item 7).

## 2026-11-26 — antithesis parity B1, Sim step 3c: a leader has no read request pending without reads (#33)

- **Files.** `Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/Sim/{Rel,Init,MsgShape}.lean`.
- **Defect found migrating `msgShape` (Sim helper; lead's decision Q5, 2026-11-25, leader-only form).**
  `TickEnd`'s heartbeats now carry `ctx = hbCtx s.rd.ro` (not `[]`), so `msgShape.stmt`'s "a heartbeat
  with no context without reads" needs the read-only queue empty at a leader's tick; nothing in
  `NodeOk` said so. **Change:** `NodeFacts` gains a 10th conjunct
  `R.md.reads = false → v.ps.role = .leader → v.ps.rd.ro.pending = []` (projection `NodeFacts.roPend`).
  Inductive: a node becomes leader only through `pbecomeLeader` (`rd := rdNL`, the queue reset), and
  with reads off no read request is queued. Leader-only so that the initial and restarted states
  (`PInitR`, `RestartR`: followers, `rd` unconstrained) need nothing new; no harness obligation.
- `msgShape_in` (`Sim/MsgShape.lean`): `msgShape.stmt`'s conclusion over `ReachIn` at `msk ≤ mskS4`.

## 2026-11-26 — antithesis parity B1 stage 3b: `RawNode.Advance` ends in `AdvanceEndR`; `AckEnd` keeps `pendingConfIndex` (#33)

- **Files.** `Proof/go_etcd_io/raft/v3/{LemmasStepGates,raft__Step,raft__Step/MsgStorageAppendResp,
  raft__Step/MsgStorageApplyResp,TracedRaftStepBundle,RawNodeAbsSpecs,RawNode__AdvanceAbs}.lean` (Proof's
  `raft__Step.lean`: the snapshot acknowledgement's close, one `rfl`), and the part copies (RaftTla,
  RaftNoAx, KvNet; regenerated, `--check` clean, not built yet).
- **Raft statement strengthening (lead's decision, 2026-11-26).** `AckEnd m s s'` (a storage
  acknowledgement's end, claimed traced or in `AckScope`, i.e. `autoLeave = false`) gains
  `∧ s'.pci = s.pci`; so do the `Hack` conjuncts of `wp_Step_MsgStorageAppendResp_none` and
  `wp_Step_MsgStorageApplyResp` (each constructs `s'` as `s` or `{ s with logst := … }`: `rfl`).
  **Withdrawn:** the earlier-approved `LocalStepOk` conjunct `(MsgStorageAppendResp ∨ MsgStorageApplyResp)
  → s'.pci = s.pci` (Spec/…/raft__Step.lean) is false: at a leader of a joint configuration with
  `autoLeave`, `appliedTo` proposes the empty `ConfChangeV2` and moves `pendingConfIndex`. `LocalStepOk`
  and `Spec/…/raft__Step.lean` are unchanged.
- **Form change (design §4).** `RawNode.Advance.form`'s end (under `S`, untraced): `∀ Adm dec,
  NoUndecConfIn dec r'.full r.cidx (uint.nat r'.applied) → AdvanceEndR Adm dec rs.k id r qs r'`
  (replaces the interim `AdvanceEnd rs.k r.cfg.cfg id r.p qs r'.p`). The premise is `StepR.advance`'s,
  the caller's: no undecided conf entry among the entries applied. The end's storage acknowledgements
  are `AckEndR`'s second arm (`applied` moved to the end state's, `cidx := max r.cidx applied`).
- **Proof.** The loop reads the node as `advR rs fp a s1 = { toRState rs fp s1 with applied := a }`
  (`applied` frozen at the start's); a self-addressed response is `RecvEndR` there (`recvEndR_advR`, the
  bookkeeping from `bk_of_stepEnd_net`), an acknowledgement leaves it (`advR_ack`, from `AckEnd`).
- **Decision.** No new axiom, no new top-level premise; `#print axioms RawNode.*.wp_apiProof` std only.

## 2026-11-26 — antithesis parity B1: `Cluster.spawn.spec` at a function value whose call ends normally (#33)

- **Files.** `Spec/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/Cluster__spawn.lean`; the proof
  `Proof/…/antithesis/Cluster__spawn.lean` (`Cluster.spawn.wp_proof : Cluster.spawn.spec`).
- **Correction (lead's Q1, approved).** The statement was false: `f : val` may be a panic value (the
  call's beta step and `spawn`'s `GoAlloc` of `f` need a value `#f`), and the premise
  `threadTok -∗ WP (f #()) {{ fun _ => threadTok }}` lets `f` end in a panic on the forked goroutine.
  **Now:** `(f : GoFunc)`, the call `spawn(#f)`, and the premise
  `threadTok -∗ WP (#f #()) {{ v, ⌜v = #()⌝ ∗ threadTok }}`. The post is unchanged.
- **Callers.** `RunCluster` (the behaviours' spawns, not yet proved) passes each behaviour's method
  value and its spec's `{{ RET #(); threadTok }}`, which is this premise.
- **Decision.** No new axiom, no new top-level premise (a driver-internal spec).

## 2026-11-26 — antithesis parity B1 phase 2: `RawNode.Campaign` over `ownRawNodeAt`, `CampaignEndR`'s election context existential (#33)

- **Files.** `Proof/go_etcd_io/raft/v3/Protocol/InputEnd.lean` (`CampaignEndR`), `RawNodeAbsSpecs.lean`
  (`RawNode.Campaign.form`/`absSpec`, new), `RawNodeApi.lean` (`RawNode.Campaign.apiSpec`, new),
  `RawNode__CampaignAbs.lean` (new: `RawNode.Campaign.wp_absProof`), `RawNodeApiLinked.lean`
  (`RawNode.Campaign.apiSpec_of_abs`, `wp_apiProof`), `StepEndIp.lean` (`campaignEndR_of_stepEnd_hup`).
- **Change.** `CampaignEndR`'s election arm `k.prevote = false ∧ ∃ cl, CampaignEnd r.cfg.cfg id r.p cl r'.p`
  (was `cl = []`): `hup`'s spec (`HupGuard`) leaves the request context existential; design §1.2 allows the
  `∃ cl` form until it is pinned (lead's decision 2026-11-26: tighten back to `[]` once `HupGuard` is pinned).
  `RawNode.Campaign`'s strengthened triple: the old spec's premises and post, plus in the scope `md = {}`
  `CampaignEndR rs.k id r r'` and the in-progress boundary `min ip (lcpLen …)`. The old
  `RawNode.Campaign.spec` keeps its own proof (no `spec_of_abs`).
- **Decision.** Approved by the lead (B1 phase 2, item 2). No new axiom, no new top-level premise; `#print axioms
  RawNode.Campaign.wp_absProof` std only.

## 2026-11-26 — antithesis parity B1: `node.sendMsg.spec` at a frozen message (#33)

- **File.** `Spec/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/node__sendMsg.lean`.
- **Correction (lead's decision).** The statement took and gave back `msgPtsC ml dq DFrac.discard cap st`
  for any `dq`, but `sendMsg`'s `proto.Clone` (`proto.ClonePb.spec`) needs the persistent `msgRoC`, which
  exists only at `dq = DFrac.discard`. **Now:** `msgPtsC ml DFrac.discard DFrac.discard cap st` (no `dq`);
  the drain's Ready messages are frozen.
- **Decision.** No new axiom, no new top-level premise (a driver-internal spec).

## 2026-11-26 — antithesis parity B1 phase 2 (iii): `HupGuard` at the campaign type; `CampaignEndR` back to `cl = []` (#33)

- **Files.** `Proof/go_etcd_io/raft/v3/SpecResults.lean` (`HupGuard`, `HupOkC`), `Spec/go_etcd_io/raft/v3/raft__hup.lean`
  (post `HupOkC c id t s s'`), `Spec/go_etcd_io/raft/v3/stepFollower.lean` (`FollowerStepResultC`'s `MsgTimeoutNow`
  arm `HupOkC c id campaignTransfer s s'`), `LemmasStepGates.lean` (`StepEnd`'s `MsgHup` conjunct
  `HupOkC c id (hupType s) s s'`), `Protocol/InputEnd.lean` (`CampaignEndR`), `StepEndIp.lean`
  (`campaignEndR_of_stepEnd_hup`), and the users (`raft__hup`, `stepFollower`, `TracedUntracedStep`, `StepLemmasR`,
  `raft__Step/{Base,MsgHup,MsgRest}`, `TracedRaftStepHup`, `InputEndLift`, `StepEndBk`, `RawNode__CampaignAbs`).
- **Change (strengthening).** `HupGuard c id t s s'` / `HupOkC c id t s s'` take `hup`'s campaign type `t`:
  the campaign arm is `(t = campaignPreElection → s.prevote = true) ∧ ∃ peers pvs, peers ≡ₚ … ∧
  s' = { campaignState id s (decide (t = campaignPreElection)) peers (transferCtx t) with prvals := pvs }`
  (was: `∃ pre … cl`, kind and context existential). `raft.hup.spec`'s proof already had both
  (`raft.campaign.spec`'s post). `HupGuard.exists_pre_ctx` gives the old shape to the users that read neither.
  `CampaignEndR`'s election arm back to `CampaignEnd r.cfg.cfg id r.p [] r'.p` (was `∃ cl`, the previous entry),
  and `campaignEndR_of_stepEnd_hup` now proves both arms (`hk : k.prevote = s.prevote`, no `LiftScope`): the
  pre-vote arm `PreCampaignEnd` from `hupType s = campaignPreElection` (`toPState_becomePrecandidate`, a non-leader's
  `matched`/`rd` already reset).
- **Decision.** Lead's decision (iii), 2026-11-26. No new axiom, no new top-level premise.

## 2026-11-26 — antithesis parity B1 (Sim): `NodeFacts` takes the node, a pre-candidate only with pre-vote on (#33)

- **File.** `Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/Sim/Rel.lean` (`NodeFacts`, `NodeOk`).
- **Change (strengthening of an invariant).** `NodeFacts R v` is now `NodeFacts R n v` (the node `n : Fin R.N`),
  with an 11th conjunct `v.pre = true → (R.k n).prevote = true` (`NodeFacts.preVote`): the reported role is
  `precandidate` only at a node with pre-vote on. Init: `pre = false`; a `Ready`'s view takes `pre := rd.pre`, and
  `ReadyOutP` gives `rd.pre = true → (R.k n).prevote = true`. `ReadyKind`'s `reportedO_of` needs `v.pre = false`,
  which below `mskS4` (`R.k n = {}`) this gives. Users follow: `Init`, `Quiet`, `ReadyRel` (`ReadyOk.facts`).
- **Decision.** Approved by the lead (2026-11-26). No new axiom, no new top-level premise.

## 2026-11-26 — antithesis parity B1: `memoryOf.spec` takes the disk log's numbering (#33)

- **File.** `Spec/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/memoryOf.lean`.
- **Change (two pure premises).** `memoryOf.spec` now assumes `∀ i e, w.log[i]? = some e → uint.nat e.Index' = 1 + i`
  and `1 + w.log.length ≤ 2 ^ 61`: `MemoryStorage.Append.spec`'s premises at `k = 1` (`Append` panics on a gap),
  which `diskOwn d w` does not give. `node.start`'s caller discharges them (trivially for an empty disk; B2's
  restarts carry the log-indices fact with the view). Proof: `Proof/.../antithesis/memoryOf.lean`.
- **Decision.** Approved by the lead (2026-11-26). No new axiom, no new top-level premise (a driver-internal spec).

## 2026-11-26 — antithesis parity B1: `memoryOf.spec` returns the fresh storage's snapshot resources (#33)

- **File.** `Spec/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/memoryOf.lean`.
- **Change (post strengthened).** `memoryOf.spec`'s post gains `memSnapNone γs memSnapEmpty ∗
  memStorFresh ms γs 0 memSnapEmpty`: `NewMemoryStorage.spec`'s two resources the proof used to drop
  (`SetHardState` and `Append` leave them alone). `node.start` needs them: `storeBase`/`storeConf` take
  `memStorFresh ms γs 0 sv` at a snapshot of index `0`, and attaching the storage to raft (`restartStorage`)
  consumes it. Proof: `Proof/.../antithesis/memoryOf.lean` keeps them.
- **Decision.** Approved by the lead (2026-11-26). No new axiom, no new top-level premise (a driver-internal spec).

## 2026-11-26 — antithesis parity B1 (Sim): `BindingOk` bounds terms and vote requests by the boot term (#33)

- **File.** `Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/Sim/Rel.lean` (`BootTermOk`, `BindingOk`),
  `Sim/ReadyRel.lean` (`ReadyOk.mnew`).
- **Change (strengthening of an invariant).** `BindingOk R dec S` gains an 18th conjunct `BootTermOk R.N S`:
  `∀ n : Fin R.N, S.bootTerm ≤ S.currentTerm[n.val]!` and `∀ f ∈ S.msgs, f.type = "vote" → S.bootTerm < f.term`
  (`BindingOk.bootTermOk`). The nodes start at `bootTerm`, terms only grow, and only `elect` adds vote facts, at
  `currentTerm + 1`. `State.voteOf` ignores votes at a term `≤ bootTerm`, so with `R.boot = true` (`bootTerm = 1`)
  a campaign's and a grant's recorded vote need it (`ReadyOk.hvote`'s `S.bootTerm < t1`). `ReadyOk.mnew`'s vote arm
  now carries the bound (`f.type = "vote" ∧ S.bootTerm < f.term`). Construction sites follow: `Init` (terms at
  `bootT R`, no facts), `GC` (facts a subset), `SendRel` (a send adds no vote fact), `ReadyRel.rr_binding`.
- **Decision.** Approved by the lead (2026-11-26, the general form, so B1's ready result covers `R.boot = true`).
  No new axiom, no new top-level premise.

## 2026-11-26 — antithesis parity B1 phase 2 (i): `StepEnd` describes five more types; `TrStepTy` for the traced statements (#33)

- **Files.** `Proof/go_etcd_io/raft/v3/LemmasStepGates.lean` (`StepEndTy`, new `TrStepTy`, `TrStepTy.stepEndTy`,
  coercion `TrStepTy.coeStepEndTy`), the close sites in `Proof/go_etcd_io/raft/v3/raft__Step.lean`, the branch posts
  of `raft__Step/{MsgCheckQuorum,MsgReadIndex,MsgReadIndexResp,MsgRest,ElectionLemmas,MsgPreVoteResp{,_eq,_gt,_lt}}.lean`,
  and ten `Traced*.lean` files (a rename only, below).
- **Change (strengthening of the `stepClose` premise of `raft.Step.spec`; its text is unchanged).** `StepEndTy`, the
  types whose end state `StepEnd` gives, grows from ten to fifteen: `MsgPreVoteResp`, `MsgReadIndex`,
  `MsgReadIndexResp`, `MsgTimeoutNow`, `MsgCheckQuorum`, each its role's step function's result (`StepFnEnd`), or the
  stale/step-down arms. The close sites prove it from the branch posts' new `"%Hend"`; before, the closing wand got
  nothing for these types (`end_ty`). The traced statements keep the old ten under the new name `TrStepTy`
  (`stepTrTy_ne_xfer` would be false for the wider set). A coercion passes a `TrStepTy` premise to a `StepEnd`.
- **Traced files: a mechanical rename.** In `Proof/go_etcd_io/raft/v3/`: `sed -i '/have hty : StepEndTy m.Type. := by
  unfold StepEndTy; simp \[hp.1\]/!s/\bStepEndTy\b/TrStepTy/g'` on TracedEscrow, TracedNodeRun, TracedRaftStep,
  TracedRaftStepBundle, TracedRaftStepLocal, TracedRaftStepRecvAppAccFol, TracedRaftStepRecvVoteResp, TracedRawNode,
  TracedRawNodeAdvance and TracedRawNodeRep (`.lean`), nothing else.
- **Deviation from the approved list.** `MsgTransferLeader` is NOT added yet (sixteen were approved). `Step`'s
  transfer branch runs its step function at `{ s with gh := { s.gh with xw := X, xs := b } }` (the transfer's ghost
  record), so the end it proves is `StepEnd … s₁ s'`, not at `s`: false at `s` whenever the record changes
  (`FollowerStepResultC`'s transfer arm gives `s' = s₁ ≠ s`). It needs a `StepEnd` conjunct for that type at the
  recorded ghost; it goes in with the pre-vote stage's change to the step-function conjunct.
- **Decision.** Lead's decision (i), 2026-11-26. No new axiom, no new top-level premise.

## 2026-11-26 — antithesis parity B1 (Sim): `LedConfOk`'s leader logs normal with conf changes off; `QsOk`'s self-acknowledgement only at a leader (#33)

- **File.** `Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/Sim/Rel.lean` (`LedConfOk`, `QsOk`),
  `Sim/ReadyRel.lean` (`ReadyOk.lconf`).
- **Change (strengthening of two invariants).** (1) `LedConfOk R dec S`'s witness log `l` of a led term also gives
  `R.md.confChanges = false → EntsNormal l` (and `ReadyOk.lconf` the same clause). A win records the candidate's
  log, a proposal appends normal entries, and with conf changes off every log is normal (`NodeFacts.conf0`), so
  the leader configuration at a led term is the initial one (`cfgFold_normal`): what `ready_cmt`'s `Acked` quorum
  (B 252) is read in. Sites: `Init` (`bootLog`), `GC` (same witness), `ReadyRel.rr_binding` (via `ReadyOk.lconf`),
  `ReadyProp` (old witness ++ the proposal's normal entries), `ReadyWin` (the new log, normal by the new view's
  `NodeFacts`), `ReadyCmt`/`ReadyMain` (`ledLog` unchanged). (2) `QsOk`'s self-acknowledgement arm gains
  `v.ps.role = .leader` (`q.ty = .appResp ∧ v.ps.role = .leader ∧ AckIn …`): only a leader queues one, and a node
  that steps down empties its outbox. So a candidate's queued self-messages are all self-votes (`RdCtx.hqc`), the
  new leader ignores them in `Advance`, and a win keeps the commit (`ReadyKind.win`'s last premise, `ready_win`'s
  `hpc`; at `R.K = 1` nothing else excludes a commit). Producers: `ReadyProp`/`ReadyWin` (from `qs_self`'s leader
  arm), `ReadyCmt`/`ReadyMain` (no queued self-message), `Quiet` and `Init` (none), `SendRel`, `GC`, `ReadyRel`
  (role kept); consumers shift by one.
- **Decision.** Approved by the lead (2026-11-26). No new axiom, no new top-level premise.

### 2026-11-26 — `nodeOwn` (antithesis parity B1, `HarnessRun.lean`): the `RawNode`'s node constant is the run's

- **Spec.** `nodeOwn c γ j n v ph`'s started pure conjunct (`RsView rs v ∧ v.alive = true ∧ …`).
- **Defect.** The input proofs (`node.tick`, `node.campaign`, `node.propose`, …) build `Reach.input`, whose step
  (`InputStep`) is at the run's node flags `R.k j`; `RawNode`'s ends (`TickEndR`, `CampaignEndR`, `RecvEndR`) are at the
  client record's `rs.k`. Nothing in `nodeOwn` related the two, so no input proof could close.
- **Change.** The conjunct gains `rs.k = γ.R.k j`. `node.start` gets it from `NewRawNode`'s post (`k := cfgK cv`) and
  `ModeRun` (`R.k n = modeK m`); every `RawNode` post keeps `rs.k`.
- **Decision.** Lead's decision (group D, Q1), 2026-11-26. No new axiom, no new top-level premise.

## 2026-11-26 — antithesis parity B1 phase 2 (ii): `StepEnd` a structure with the pre-vote and transfer ends; the lease facts (#33)

- **Files.** `Proof/go_etcd_io/raft/v3/LemmasStepGates.lean` (`StepEndBody`, `StepEndTyB`, `StepEndG`, `PreVoteEnd`,
  `PreVoteStepEnd`, `structure StepEnd`, `StepEnd.coeFun`), `Proof/go_etcd_io/raft/v3/raft__Step.lean` (close sites:
  `end_mk`, `end_ty`, the pre-vote and transfer closes), `raft__Step/*.lean` (branch posts at `StepEndG`; `MsgPreVote*`
  posts' `"%Hpv"`; `ElectionLemmas` `wp_lease_check`, `prevote_resp_tail`; `Base` `PreVoteEnd.grant'/reject'`).
- **Change (strengthening of the `stepClose` premise of `raft.Step.spec`; its text is unchanged; lead's route (S)).**
  `StepEnd c id m ents ctx s s'` is now a `Prop` structure: `gated : StepEndTy m.Type' → StepEndBody …` (the four arms
  as before), `prevote : ¬ StaleMsg s m → m.Type' = MsgPreVote → PreVoteStepEnd id m ctx s s'` (ignored within the
  lease, or `PreVoteEnd`: granted iff `VoteGrant s m`, the answer queued, no vote recorded) and `xfer : ¬ StaleMsg s m →
  m.Type' = MsgTransferLeader → ∃ X b pvs, StepFnEnd c id (preState { s with gh := { s.gh with xw := X, xs := b } } m
  pvs) m ents ctx s'` (the step function's result at the transfer's ghost record, which `Step` writes before it). A
  `CoeFun` onto `gated` keeps every reader's `h hty` as it was: no Traced* file changes.
  `MsgVote`'s ignored arm (and `prevote`'s) carries `Step`'s lease check (raft.go `inLease`, `force`): `s.cq = true ∧
  s.lead ≠ 0 ∧ uint.Z s.term < uint.Z m.Term' ∧ ctx ≠ "CampaignTransfer" ∧ s' = s` (was `s.cq = true ∧ s' = s`); a
  disjunction still, `electionElapsed` being outside the model (design R1). Branch posts give `StepEndG` (the body on
  `StepEndTyB` = `StepEndTy` or `MsgTransferLeader`); the close sites build the structure.
- **Decision.** Lead's decision (route (S), PreVote + (ii)), 2026-11-26. No new axiom, no new top-level premise.

## 2026-11-26 — antithesis parity B1 phase 2: the end relations' new arms (#33)

- **Files.** `Proof/go_etcd_io/raft/v3/Protocol/InputEnd.lean`. (`PreTermKeep`: renamed from the commit's `PreKeep`, which clashed with `Spec/…/raft__Step.lean`'s `PreKeep`.)
- **Change (the per-input end relations, design §1.2; definitions only, lifting next).** New: `PreTermKeep`, `LeaseIgnore`,
  `StaleEnd`, `CampaignSends`, `HbSendOk`, `ReleaseEnd`, `PreVoteEndP`, `ReadIdxEnd`, `ReadAckEnd`, `SnapEnd` (B3),
  `TransferRecvEndR`. `PreEnd` gains the `PreTermKeep` arm; `RecvEnd` the `StaleEnd` stale arm (was `s' = s`) and the lease
  arm; `HandleEnd` is total (pre-vote, pre-vote response, read index and response, snapshot; `heartbeatResp` gains the
  read acknowledgement) in place of the `∃ B r, StepC` fallback; `AppRespEnd` gains the commit that releases deferred
  reads (`ReleaseEnd`); `TickEnd`'s campaign is `CampaignEnd … []` under `k.prevote = false`, plus the pre-campaign and
  the check-quorum step-down; `TransferEndR`'s forward is at a follower and at its term; `TimeoutNowEndR` admits a
  leader's appends. Departures from the design's sketch, each forced by the fork's code or its specs: no `k.prevote`
  guard on `PreEnd`'s `PreTermKeep` arm (`Step` reads no flag there); `RecvEnd`'s main arm does not exclude `LeaseIgnore`
  (the lease timer is outside `PState`); the read-index heartbeats carry `hbCtx` of the new queue (the fork's
  positions), not the request's context; `ReadIdxEnd`/`TransferEndR` forward only at a follower (`stepCandidate` drops);
  `.readIndexResp` only at a follower; `ReleaseEnd` (missing from the sketch); `PreVoteEnd` renamed `PreVoteEndP`
  (`LemmasStepGates`' `PreVoteEnd` is the `NState` form).
- **Decision.** Lead's sequencing (InputEnd arms after the Sim's ReadyAll), 2026-11-26. No new axiom, no new top-level
  premise.

## 2026-11-26 — antithesis parity B1 (Sim phase 2): a received transfer is `TransferRecvEndR` (#33)

- **Files.** `Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/Sim/Stmts.lean`.
- **Change.** `InputStep`'s `.recvX` arm for a `MsgTransferLeader` is `TransferRecvEndR (nodeId n) r x r' xs` (the
  received, term-stamped forward: stale ignored, a higher term a step-down to a follower with no leader, or at the node's
  term `TransferEndR` at `x.src`), was `TransferEndR (nodeId n) r x.src r' xs` (which had no arm for the forward's term).
- **Decision.** Lead's decision, 2026-11-26. No new axiom, no new top-level premise.

## 2026-11-26 — antithesis parity B1 phase 2 (Q3): the transfer ends without their untyped messages (#33)

- **Files.** `Proof/go_etcd_io/raft/v3/Protocol/InputEnd.lean`.
- **Change (weakening).** `TransferEndR id r to r'` and `TransferRecvEndR id r x r'` lose the `xs : List XMsg` argument
  and its conjuncts (the `MsgTimeoutNow` to the transferee, the follower's forward): the model drops both from the
  outbox (`raft.sendTimeoutNow.spec`, `FollowerStepResultC`'s `s' = s`), so no RawNode spec can give them there; a
  `Ready`'s untyped messages are read off its queue instead (`xmsgOf`, `XReadyOk`, Q3 item 4). `TransferEndR`'s protocol
  part is now `r'.p = r.p ∨ (leader ∧ to ∈ voters ∧ to ≠ id ∧ SendsEnd)` (the arms that differed only in `xs` merged).
- **Decision.** Lead's decision (Q3 approved), 2026-11-26. No new axiom, no new top-level premise.

## 2026-11-26 — antithesis parity B1 (Sim phase 2, stage A): the Sim at `mskB1a` (#33)

- **Files.** `Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/Sim/Rel.lean`, `Sim/Stmts.lean` (and the
  Sim proofs).
- **Change.** `NodeFacts`' read conjunct is `R.md.reads = false → v.ps.rd.pend = [] ∧ (v.ps.role = .leader →
  v.ps.rd.ro.pending = [])` (was the leader half only; RnScope's reads conjunct: no deferred read request, which
  `AppRespEnd`'s new `ReleaseEnd` arm would release). `MsgMask` gains `R.md.reads = false → (m.ty = .heartbeat ∨
  m.ty = .heartbeatResp) → m.ctx = []` (no read acknowledgement, `HandleEnd .heartbeatResp`'s `ReadAckEnd` arm).
  `PInitR` gains `r.p.rd.pend = []` (a fresh node, raft's `rInit`). `InputStep`'s `.recvX` transfer arm and `.transfer`
  arm are `TransferRecvEndR … ∧ xs = []` / `TransferEndR … ∧ xs = []` (48f500bd1e: the relations lost `xs`). The
  `_in` theorems are at `msk ≤ mskB1a` (`mskS4` with Campaign and non-voters), via interim readings of the end
  relations below that mask (`Sim/Scope.lean`, retired by stage B).
- **Decision.** Lead's decisions (Q1, Q2, PInitR, the `xs` arms), 2026-11-26. No new axiom, no new top-level premise.

## 2026-11-26 — antithesis parity B1 phase 2 (Q3 item 1): `XfOk` gains the untyped messages' facts (#33)

- **Files.** `Proof/go_etcd_io/raft/v3/InvRaftPhys.lean` (`XQOk`, `XfOk`'s last conjunct, the queue accessors'
  premise), `Proof/go_etcd_io/raft/v3/raft__send.lean` (the producer), `RawNode__acceptReady.lean` (a projection).
- **Change (raft invariant strengthening, untrusted).** `XQOk id s st`: a queued `MsgTimeoutNow` is from `id` at a term
  past `0`; a `MsgTimeoutNow` or a stamped `MsgTransferLeader` is not self-addressed and of a term at most the node's.
  `XfOk` gains `∀ m ∈ l, XQOk id s m.st`; `ownRaftPhysC_msgs`/`_msgsAA` take it of the appended message, which
  `raft.send` proves from `SendOk`'s transfer clause (no `Spec` text change); a term raised keeps it (`XQOk.mono`).
- **Decision.** Lead's decision (Q3 approved), 2026-11-26. No new axiom, no new top-level premise.

## 2026-11-26 — antithesis parity B1 phase 2 (Q3 items 3-4, Q1): Ready's transfer messages, TransferLeader's form, the read heartbeats' shape (#33)

- **Files.** `Proof/go_etcd_io/raft/v3/{RawNodeAt,RawNodeAbsSpecs,RawNode__ReadyAbs}.lean`;
  `Spec/go_etcd_io/raft/v3/{sendMsgReadIndexResponse,releasePendingReadIndexMessages,stepLeader}.lean` and their proofs,
  consumers `raft__Step/{resp_lemmas,AppRespMid,MsgReadIndex}.lean`, `StepEndIp.lean`, `InputEndLift.lean` (projections).
- **Change.** (Q3) `xmsgOf` (a `MsgTimeoutNow`/`MsgTransferLeader` as an `XMsg`), `XReadyOk γ id p x` (a `MsgTimeoutNow`
  from the node at a term past `0`; a `MsgTimeoutNow` or a stamped forward to another node at most the node's term; a
  stamped forward to a member of `γ.reCfg`; the forward clauses guarded by `x.term ≠ 0` as `XQOk` and `XfOk`'s record are;
  no destination fact for a `MsgTimeoutNow`, lead's option 1). `RawNode.Ready.form`'s `%Hout`: every message handed out
  reads as a protocol or a transfer message, the latter `XReadyOk` at `r.p` (was: every message a protocol one; the basic
  scope's proof gives the old fact as the left disjunct). New `RawNode.TransferLeader.form`/`.absSpec` (`TransferEndR`, only
  at a scope with transfer on; no premise on the target), not yet proved. (Q1) `HbShape s m` (no index, log term or
  entries, to a peer of the progress map: `bcastHeartbeat`'s post) added to `SendRIResult`, `ReleaseResult` and
  `ReleaseHbs` (raft-internal specs, strengthened; their proofs pass `bcastHeartbeat`'s facts through).
- **Decision.** Lead's decisions (Q3 approved, option 1; Q1 approved), 2026-11-26. No new axiom, no new top-level premise.

## 2026-11-26 — antithesis parity B1: the bootstrapped start, route (b): `ownLogGhost.Hboot` a prefix fact (#33)

- **Files.** `Proof/go_etcd_io/raft/v3/Protocol/{GhostState,StepGhost,ReadIndex,Refinement,Enter}.lean`,
  `Proof/go_etcd_io/raft/v3/{InvRawnode,RawNodeStartSpec,RawNodeStart,RestartNode}.lean`, mechanical:
  `Proof/go_etcd_io/raft/v3/{InvNodeRun,RawNode__StepAbs}.lean` (the untraced snapshot restore),
  mechanical: `Proof/go_etcd_io/raft/v3/Traced{RaftStepRecvHb,RaftStepRecvCand,RaftStepRecvUTHb,RaftStepRecvAppAcc,RaftStepRecvAppAccFol,RaftStepRecvAppAccCand,RaftStepRecvAppAccUT,NodeRun,RawNodeAdvance,RawNodeRep,RawNode}.lean`,
  `RawNode__TickAbs.lean` (one line, a traced use of `ownStepGhost_bootCommit`). Part copies regenerated separately.
- **Why.** The driver boots each node from `HardState{Term:1}` over its storage's bootstrap entries (commit `0`: the
  binding's `BootInit` has `commitIndex = 0`, and a boot report with commit `1` is rejected, ant4-b1boot). The
  protocol invariant `ownLogGhost.Hboot : |reBoot| ≤ commit` is false there.
- **Change (untrusted protocol-ghost invariant).** `ownLogGhost`'s `%Hboot` was `⌜(γ.reBoot.length : Int) ≤ uint.Z s.commit⌝`,
  is `⌜γ.reBoot <+: fp ++ s.log ∧ (γ.reTrace ≠ none → (γ.reBoot.length : Int) ≤ uint.Z s.commit)⌝` (the full log
  starts with the bootstrap log; the commit past it only in a traced cluster, where `RawNode.Bootstrap` commits it).
  Kept by `ownLogGhost_upd` through a new output conjunct of its wand (`reBoot <+: F → |reBoot| ≤ |F'|`): the app
  accept's cut is never below the bootstrap log's end (both logs have the boot entries there, `logRecs_boot_termAt`),
  nor a snapshot restore's index (the node then has the leader's entry there). Lemmas with a new meaning:
  `ownLogGhost_boot` (`(reTrace ≠ none → |reBoot| ≤ commit) ∧ (reBoot ≠ [] → 1 ≤ term)`),
  `ownStepGhost_bootCommit` (`s.gh.tr.isSome → …`), `ownRaftGhost_bootLe`, `ownRaftGhost_hbFacts`,
  `ownRaftGhost_hbHigher` (premise `γ.reTrace ≠ none`), `ownStepGhost_appAccFacts` (premise `s.gh.tr.isSome`),
  `ownLogGhost_boot_commit` (private; now at a leader's commit of its own term, from the prefix and `isLeader_boot`).
  `raft_restart`: its premise `|reBoot| ≤ c` is now `γ.reTrace ≠ none → |reBoot| ≤ c`, and its per-state facts
  gain `(|reBoot| ≤ c ∨ |reBoot| ≤ S.last)`. `NewRawNode.restartSpec` and `NewRawNode.restartAtSpec`:
  `γ.bootLen ≤ σ.commit` → `γ.bootLen ≤ σ.last` (both state `Cluster.trace γ = none`, so no trace half); weaker.
  `RestartNode.spec` unchanged. `ownRaftGhost_noXfer_of_commit` / `ownRaftGhost_noSnap_of_commit` (a node at
  commit `0` is of a cluster with no bootstrap log) take `γ.reTrace ≠ none` (unused today).
  The untraced snapshot restore (`InvNodeRun`'s `MsgSnap` arm, `RawNode__StepAbs`'s `step_tail`) used the old
  `|reBoot| ≤ commit` for `snapLocOk`'s `|reBoot| < snapshot index`; it now gets it from two new lemmas:
  `isMessage_snap_bootTerm` (Refinement: a snapshot message at or below the bootstrap log's end has the boot entry's
  term at its index, from the leader's full log and `logRecs_boot_termAt`) and `ownStepGhost_bootTerms` (InvRawnode:
  past the commit index and up to the bootstrap log's end the node's log has the boot entries' terms, from the
  field's prefix), with the restore's `¬ PlogMatches` (`SnapLogStep`): the snapshot index is past the bootstrap log.
  Statements of `snapLocOk`, `readySnap` and the node API unchanged.
- **Decision.** Lead's decisions on route (b) (b1-boot-resume.md), 2026-11-26. No new axiom, no new top-level premise.

## 2026-11-26 — antithesis parity B1 (Sim phase 2): the boot record, the transfer messages' facts (#33)

- **Files.** `Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/Sim/Rel.lean`, `Sim/Stmts.lean` (and the
  Sim proofs).
- **Change (boot, route (b)).** `BootFacts R G` moves from Stmts to Rel and is now `bootLog R ∈ G.logs ∧
  (R.boot = true → ∀ j t, (j, t) ∈ G.leaders → 2 ≤ uint.Z t)` (was: node 1 the leader of term 1 with the empty
  campaign log in `G`; raft has no leader of term 1 once the boot log is written, `isCampK`). `GlobalOk` exempts the
  binding's own boot record: a leader record is `(R.boot ∧ server = node 1 ∧ term = 1) ∨` raft's; a `ledLog` entry is
  `(R.boot ∧ p = (1, boot log)) ∨` certified; and `GlobalOk` gains `BootFacts R G` as its 8th conjunct (the harness
  re-proves it when `G` grows: logs only grow, raft's new leaders are past term 1).
- **Change (transfer, Q3).** `XNetOk`: every transfer message's term within some server's term, and a
  `MsgTimeoutNow`'s within its receiver's (design §6.4; the dst-server and src-server clauses dropped: at a receipt
  the binding checks only the receiver, which the network routes to). `XPendOk N id p x` (at the protocol state `p`):
  to another server, term ≤ `p.term`, a `MsgTimeoutNow` the node's own. `ReadyOutP` drops its `xs` argument;
  `rd.xmsgs = xs` becomes `∀ x ∈ rd.xmsgs, XPendOk R.N (nodeId n) r.p x` (raft's `XReadyOk` at the `Ready`); the view
  keeps its protocol state through the drain, so `NodeOk`'s queue conjunct is `XPendOk … v.ps x`. `RaftFacts` gains
  `acks` (raft's `isAcked`: node, term, index); `GlobalOk` gains its 9th conjunct (a nonzero certified acknowledgement
  is at a term its node has reached; the harness proves it as `G` grows, the acknowledgement having been sent after
  its write); `antSim_init`'s `G` has no acknowledgement yet (`G.acks = []`); `antSim_sendX` takes `XMsgFacts G x` (a
  `MsgTimeoutNow`'s transferee acknowledged at its term, raft's, added before the report). `Reach`, `InputStep` and
  `Quiet.silentReady` lose the transfer messages `xs` (always `[]` since 48f500bd1e), and `antSim_ready` its `xs`
  binder; the harness's uses follow (HarnessInput, HarnessRun's `loop` phase invariant, node.tick/campaign/propose:
  minimal edits, the phase's `xs₁` field kept).
- **Decision.** Lead's decisions (Q1, Q2 and the acknowledgement form of the `MsgTimeoutNow` fact, 2026-11-26;
  `XPendOk` at the view's protocol state, the binding's terms derived at `sendX`). No new axiom, no new top-level
  premise (the harness's new obligations: `BootFacts`, the acknowledgements' terms, `XMsgFacts`).

## 2026-11-26 — antithesis parity B1 (Sim stage B): `readreq` keeps the binding's last `MaxReads` requests (#33)

- **Files.** `Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/Sim/Stmts.lean` (`readsTrunc`,
  `readsAsk`, `antSim_readreq.stmt`), `Sim/Reads.lean` (the proof).
- **Change (correction of a false statement).** `antSim_readreq.stmt`'s new view records the request as
  `readsAsk (V n).reads (ctx, G.committed.length)`: appended, the oldest dropped past `MaxReads = 16`, as the
  binding's `ReadAsked` does (B 660). As stated before (plain append) it was false: with 16 outstanding contexts a
  17th `readreq` leaves the binding 16 requests and the view 17, breaking `ReadsIs` (reachable: raft leaves a
  request unanswered at a follower with no leader or a leader without a commit in its term).
- **Decision.** Lead's decision, 2026-11-26. No new axiom, no new top-level premise.

## 2026-11-26 — antithesis parity B1 phase 2 (Q3 item 2): the transfer scope's membership facts in `rnScopeAt` (#33)

- **Files.** `Proof/go_etcd_io/raft/v3/RawNodeAt.lean` (`XScopeOk`, `XScopeOk.keep`, `rnScopeAt`'s pure part),
  `RawNodeAtLemmas.lean`, `RawNodeReadyAt.lean` (`rnScopeAt_keepAll`'s `hx`, default `⟨rfl, rfl, rfl⟩`),
  `RawNodeAtScope.lean`, `RawNodeStart.lean` (`rnScopeAt_start`, the restart's `HxR`).
- **Change (strengthening of the RawNode scope).** At `some md`, `rnScopeAt` gains `md.transfer = true → XScopeOk γ s`:
  the known leader (`(toPState s).lead`) `0` or in `γ.reCfg`, every stamped transfer request's destination
  (`s.gh.xw`'s keys' first component) in `γ.reCfg`, a known leader only past term `0`. Vacuous at `some {}`; the
  restart proves it (no leader, `xw = ∅`).
- **Decision.** Lead-approved (Q3 item 2). No new axiom, no new top-level premise.

## 2026-11-26 — antithesis parity B1 phase 2: a pre-candidate campaigns only on a granted pre-vote response (#33)

- **Files.** `Proof/go_etcd_io/raft/v3/Protocol/InputEnd.lean` (`HandleEnd`'s `.preVoteResp` arm).
- **Change (narrowing of an end relation; the Sim's request S2).** The arm at a follower with no leader (how a
  pre-candidate reads) was `s' = s ∨ CampaignSends c id s [] s'`; it is now
  `s' = s ∨ (m.reject = false ∧ CampaignSends c id s [] s')`. As written before, a rejection of a higher term (the
  preamble makes the node a follower with no leader at that term) allowed a campaign that skips a term. raft:
  a higher-term rejection makes the node a follower (`becomeFollower(m.Term, None)`, `PreTermKeep` covers only grants),
  and `stepFollower` ignores a `MsgPreVoteResp`; at the node's term, `stepCandidate`'s `poll` records the rejection as
  a "no" (`recordVote` keeps an earlier answer), which never makes a pending tally a win. No raft proof produced or
  read the arm (the lifting at `LiftScope` excludes pre-candidates).
- **Lifting, not yet.** Its producer from `StepEnd` (`CandidateStepResultC`'s `PrecandVoteRespResultC`: `won → JQuorum c
  (granted (recordVote s.votes from (!reject)))`) needs the raft invariant "a pre-candidate's recorded tally is not a
  quorum" for the rejection case (with a rejection the new tally's grants are the old ones'); not in raft today.
- **Decision.** Lead's request (2026-11-26). No new axiom, no new top-level premise.

## 2026-11-26 — antithesis parity B1 phase 2: a leader's transfer sends go to a voter other than itself; `RawNode.ReportUnreachable` over `ownRawNodeAt` (#33)

- **Files.** `Spec/go_etcd_io/raft/v3/stepLeader.lean` (`LeaderNonpropResultC`'s arm of the five local/transfer
  types), `Proof/go_etcd_io/raft/v3/stepLeader/Rest.lean` (`rest_res`, `wp_stepLeader_transfer`),
  `raft__Step/MsgRest.lean` (a destructuring); `RawNodeAbsSpecs.lean` (`RawNode.ReportUnreachable.form`/`.absSpec`),
  `RawNodeApi.lean` (`.apiSpec`), `RawNode__ReportUnreachableAbs.lean` (new), `RawNodeApiLinked.lean`,
  `RawNodeAtLemmas.lean` (`rnScopeAt_someMd`).
- **Change 1 (strengthening of a Spec post; lead-approved option (a)).** The arm's `ReplSends id s ms` is now
  `ReplSends id s ms ∧ (m.Type' = MsgTransferLeader → ms ≠ [] → m.From' ∈ c.voters ∧ m.From' ≠ id)`: a transfer's
  `sendAppend` goes to the transferee, tracked (`pr != nil`), not a learner (`!pr.IsLearner`), not the leader
  (`leadTransferee != r.id`). Proved in `wp_stepLeader_transfer` from `ownTrackerC_pure` (`domSet prs = c.ids`,
  `LearnerFlagsC`). Placed in the `ReplSends` slot (not last) so that no `Traced*` destructuring changes. It gives
  `TransferEndR`'s leader arm its `to ∈ r.cfg.cfg.voters ∧ to ≠ id`.
- **Change 2 (new spec).** `RawNode.ReportUnreachable.form R`: the node's predicate unchanged (`r' = r`, `rs`, `qs`,
  `ip` too), design §4's row; `absSpec` at `some md` with `md.snapshots = false` and `md.confChanges = false` (the lead's
  B1 condition for the abs proofs at a general mode: `raft.Step.untracedNs` and `AckScope`); `apiSpec` over `rawNode`.
- **Decision.** Lead-approved (2026-11-26). No new axiom, no new top-level premise.

## 2026-11-26 — antithesis parity B1 (Sim stage B): the pre-vote facts of the Sim's invariant (#33)

- **Files.** `Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/Sim/Rel.lean` (`MemIs`, `PendOk`, `QsOk`,
  `PreVoterOk` (new), `NetOk`), `Sim/Abs.lean` (`RunCfg.hpv`); the Sim proofs follow (GC, Init, Boot, Outbox, MsgShape,
  SendRel, Send, Quiet, ReadyRel, Ready, ReadyMain, ReadyCmt, ReadyProp, ReadyWin). Requests S1, S3-S7 of the PreVote/CQ
  widening (counterexamples in ant4-briefs/b1-sim-widen-resume.md); S2 is raft's (57cff2a9b9).
- **S1 (`MemIs`, a correction).** The binding's role is `roleOf v.ps.role` (was `roleS v`, i.e. `"precandidate"` when
  the view's pre flag is set): `inMemory` stores `"follower"` for a reported `"precandidate"` (B 248-249). With pre-vote
  off the two agree (`v.pre = false`, `NodeFacts.preVote`). `ReadyOk.hrole` follows.
- **S3 (pre-vote voters).** `PendOk`'s `.preVote` arm gains `id ∈ v.r.cfg.cfg.voters` (`PreCampaignEnd`'s guard), its
  `.preVoteResp` arm `q.reject = false → ∃ m, v.cause = some m ∧ m.ty = .preVote ∧ q.dst = m.src` (a grant answers the
  handled request); `NetOk` gains a sixth conjunct `∀ m ∈ net, PreVoterOk R m` (without conf changes a pre-vote request
  from a voter of `R.voters0`, a granted response to one). Why: `HandleEnd`'s pre-vote win is `CampaignSends`, which
  tests no promotability; the binding's `Unpromotable` rejects a non-voter's candidacy. `PendOk.congr` takes the
  configuration; `pendOk_of_reach` moved from Outbox to MsgShape (it reads `reach_keep`'s configuration).
- **S4 (`PendOk .appResp`).** A second disjunct: a stale `MsgApp`/`MsgHeartbeat`'s empty answer (`StaleEnd`,
  check-quorum or pre-vote on): the cause of a term below the node's, `q = Msg.mk .appResp id m.src v.ps.term false 0 0
  0 0 []`. The binding accepts it unchanged (B 553-556; `Send.send_appRespStale_eq`), proved in `antSim_send_in`.
- **S5 (`QsOk`).** Takes the run (`QsOk R S n v q`); the common prefix is `src = dst = id ∧ reject = false`, then
  either the old two arms at the node's term or a pre-candidate's self pre-vote response (`q.term = v.ps.term + 1`,
  the node a voter of its configuration, `(R.k n).prevote = true`). `QsOk.old` (Outbox) gives the old shape at
  `(R.k n).prevote = false`; `RdCtx.hkn : R.k n = {}`.
- **S6 (`NetOk`'s sender term).** `uint.Z m.term ≤ currentTerm[i]` becomes `PreTermKeep m ∨ …`: a pre-vote request is at
  its sender's next term, a granted response at the request's; both keep the receiver's term (`PreEnd`'s third arm), so
  no `adopt` reads it. Below `mskB1a` the S4 types exclude the new disjunct (`InMsg.notPre`).
- **S7 (`RunCfg.hpv`, a new field).** `∀ n, (k n).prevote = true → md.prevote = true`: the driver draws a node's
  `PreVote` within the scope (`DrawMode`: `pv = true → s.PreVote' = true`, `ModeRun`'s `R.k n = modeK m` and
  `R.md = scopeMd s`); `MsgMask`'s `NetTy` for the node's pre-vote messages needs it. A harness obligation where `R` is
  built from the mode (no such construction yet; `R3` proves it).
- **Decision.** Lead-approved (2026-11-26: S1, S3-S7 as requested). No new axiom. S7 restricts the runs every Sim
  statement is over (a `RunCfg` field, which the harness discharges from `DrawMode`); no other premise. Every `_in`
  theorem keeps its statement (mask `mskB1a`).

## 2026-11-26 — antithesis parity B1 phase 2: `readMsg` moves from the Sim to the end relations (#33)
- **Change.** `readMsg id ctx` (`RawNode.ReadIndex(ctx)`'s local `MsgReadIndex`, `Entries: [{Data: ctx}]`) moves,
  text unchanged, from `Sim/Stmts.lean` (namespace `AntSim`) to `Protocol/InputEnd.lean` (namespace `EtcdGrove`), so
  that raft's `RawNode.ReadIndex.form` can state its end at it. `InputStep`'s `.readIndex` arm resolves the same
  name (parent namespace). Lead-approved; no statement changes meaning.

## 2026-11-26 — antithesis parity B1 phase 2: NOTE for B3 (conf changes): the narrowed pre-vote response arm (#33)
- 57cff2a9b9's `HandleEnd` `.preVoteResp` arm (a pre-candidate campaigns only on a grant) relies on "a pre-candidate's
  pending tally is not a quorum". That is FALSE with configuration changes: `switchToConfig` keeps `trk.Votes`, so a
  shrink can make the pending tally a quorum, and the next (rejecting) response then wins `poll` and campaigns. B1 proves
  the arm at `md.confChanges = false` only (RnScope's pre-candidate conjunct); **B3 item**: widen the arm (or the
  invariant) before conf changes are on.

## 2026-11-26 — antithesis parity B1 group G: `nodeOwn`'s `.down` phase carries the node's raft resources (#33)
- **Spec.** `HarnessRun.lean`'s `nodeOwn … .down` (the harness's node-goroutine state before `node.start`).
- **Defect.** `.down` held no raft resource, but `node.start`'s `NewRawNode` (`restartAtSpec`) takes the id's vacant
  slot, the durable state its storage holds (`raftState`, from which `nodeRaft`'s `rnTermLB`/`rnBudget` come), the
  configuration of no entry (`confAt γ 0 …`), the cluster with `readyFits`, and the cluster's static facts. In a
  bootstrapped run the storage holds `node.start`'s boot write (`HardState{Term: 1}`, the entry `{1, 1, bootData}`), so
  the durable state must be that one (`StorageHolds`), not `RaftState.init`.
- **Change.** `.down` gains `nodeDownRaft γ j` (new def): `nodeVacant`, `raftState … (downDur γ.R)` (`downDur`: the
  boot write's state `⟨1, 0, base0, bootLog R, 0, 0⟩` when `R.boot`, else `RaftState.init`), `confAt γ.raft 0
  (Membership.simple R.voters0)`, `∃ Nr, isCluster γ.raft Nr ∗ readyFits γ.raft Nr`, and the pure static facts
  (snapshots on, untraced, no data bound, `bootLen`, and `nodeRaft`'s name facts).
- **Provenance.** Raft's new `ClusterAllocRun.lean` (`cluster_alloc_run`: a cluster whose client writes its own
  bootstrap log, one normal entry, `NormBoot`; every id at the boot write's durable state, `ownDurGhost_boot`), at the
  run's `R` by `RunClusterAlloc.antRaft_alloc`. No axiom, no new premise.
- **Decision.** Lead-approved (2026-11-26, group G blocker 1). Every other phase unchanged.

## 2026-11-26 — antithesis parity B1 phase 2: a pre-candidate's tally is not a quorum (`RnScope`) (#33)
- **Change.** `RnScope md rs s` (RawNodeAt.lean) gains a last conjunct `md.confChanges = false → md.prevote = true →
  s.role = .preCandidate → ¬ JQuorum rs.cfg.cfg (granted s.votes)`: without configuration changes, a pre-candidate's
  tally is not a quorum of its configuration (only `hup` makes a pre-candidate, votes reset, the self pre-vote queued
  and not yet polled; a won tally campaigns in the same step). It is what `HandleEnd`'s narrowed `.preVoteResp` arm
  (57cff2a9b9) needs. The `md.prevote = true` guard (lead-confirmed) keeps `RnScope_empty` an iff with no new
  `RnScopeBasic` conjunct; it loses nothing, since with pre-vote off there is no pre-candidate (`role = .preCandidate →
  s.prevote = true`, and `RnScope` gives `s.prevote = false`).
- **Producers.** The restart (`RawNodeStart`: a follower); `RnScope_empty` (vacuous at `{}`); `rnScopeAt_keepAll`'s
  callers (role and tally kept). The inputs that move a pre-candidate prove it with the general-mode lifting (item 4).
- **Decision.** Lead-approved (2026-11-26). No axiom, no premise.

## 2026-11-26 — antithesis parity B1 phase 2: `readMsg` at `From` 0, without the node id (#33)
- **Defect.** `readMsg id ctx` had `src = id`, but `RawNode.ReadIndex` steps `pb.Message{Type: MsgReadIndex, Entries:
  [{Data: ctx}]}` with `From` unset. `ReadIdxEnd` records `m.src` exactly (the deferred request, the read-only queue's
  `⟨commit, src, ents⟩`), so `RecvEndR … (readMsg id ctx) r'` was false for the real step.
- **Change.** `readMsg (ctx)` (Protocol/InputEnd.lean): `src = 0`, the id parameter dropped; `InputStep`'s
  `.readIndex` arm (Sim/Stmts.lean) `RecvEndR Adm (R.k n) (nodeId n) r (readMsg c) r'`. Behaviour is the same: a
  leader answers a request from `0` or itself locally (`preadRespond`), a follower's forward stamps its own id.
- **Decision.** Lead-approved (2026-11-26). No axiom, no premise.

## 2026-11-26 — antithesis parity B1 phase 2: `RawNode.ReadIndex` over `ownRawNodeAt` (#33)
- **Spec (new form).** `RawNode.ReadIndex.form R S` (RawNodeAbsSpecs.lean, design §4's row): `RawNode.ReadIndex.spec`'s
  pre (the context read-only and within the data bound, `rdFresh`, `readAu`, `isCommitted L0`, `rdCred γ 1`) over the
  node predicate `R`, a premise `∀ md, S md → md.reads = true`; post the client's record and the in-progress boundary
  kept (the message's term is `0`; the log unchanged), the deposit (`∃ Lc, L0 <+: Lc ∗ readReq ∗ isRead`, as the old
  spec), and `∀ md, S md → ∀ Adm, RecvEndR Adm rs.k id r (readMsg c) r'`. `RawNode.ReadIndex.absSpec`: at `some md`
  for every mode without snapshots or configuration changes (`raft.Step.untracedNs`, `AckScope`), `S = (· = md)`.
- **Proof.** `RawNode__ReadIndexAbs.lean`: `readIdxEnd_of_stepEnd` (`StepEnd` on a local `MsgReadIndex`: `ReadIdxEnd`
  at the protocol reading, every role, and the state framed but for the outbox, the read state and same-`Match`
  `Progress` values); `RawNode.ReadIndex.wp_absProof`. `rnScopeAt_keepSome` (RawNodeReadyAt.lean): the scope kept at
  one mode (the read state grows, which a mode without reads excludes).
- **Not yet.** `RawNode.ReadIndex.apiSpec`: the sealed `rawNode` is at `some {}` (reads off) until item 4's step D.
- **Decision.** Design §4 (lead-approved row). No axiom, no premise.

## 2026-11-26 — antithesis parity B1 (Sim stage B): `QsOk`'s self pre-votes are the whole queue (#33)

- **Files.** `Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/Sim/Rel.lean` (`QsOk`); the Sim proofs follow
  (Scope, Outbox, MsgBounds, MsgShape, Quiet, ReadyKind, Ready).
- **Change.** `QsOk`'s third disjunct (a pre-candidate's self pre-vote) gains `∧ ∀ q' ∈ v.qs, q'.ty = .preVoteResp`.
  Why: `Advance` of a mixed queue (a self-vote at `T` and a self pre-vote at `T + 1`, which a per-message `QsOk`
  allowed) is not a no-op at the end (at `T = 0` the term-0 vote is tallied; at `T = 2^64 - 1` the wrap adopts a term);
  the queue is one `Ready`'s `msgsAfterAppend`, one input's, and a pre-campaign queues only its own pre-vote, so the
  conjunct is true. `Scope.AdvanceEnd.split` reads it: a queue of acknowledgements and self-votes steps as stage A's
  reading, a queue of self pre-votes does nothing or campaigns (`advanceEnd_pre`).
- **Decision.** Lead-approved (the Antithesis lead, 2026-11-26). No axiom, no premise; an invariant strengthening.
- **Proof-internal (not a statement).** `Quiet.reach_selfFree` (nothing self-addressed at an unchanged role, term and
  log) is false at `mskB1p` (a pre-candidate's repeat pre-campaign queues its self pre-vote); replaced by
  `reach_selfPre` (every self-addressed message a granted self pre-vote at the next term, from a voter with pre-vote on),
  used only by `nodeOk_quiet`.

## 2026-11-26 — antithesis parity B1 (Sim stage B): `PendOk`'s pre-vote rejection at the node's term; `send` of the pre-vote types (#33)

- **Files.** `Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/Sim/Rel.lean` (`PendOk`); the Sim proofs follow
  (Outbox, SendRel, Send).
- **Change.** `PendOk`'s `.preVoteResp` case gains `q.reject = true → q.term = v.ps.term`. Why: raft answers a rejected
  pre-vote request at its own term (`StaleEnd`'s stale request, `PreVoteEndP`'s refusal), so a sent rejection is at a
  term its sender has (`NetOk`'s sender clause: a rejection is not `PreTermKeep`). `SendOk` (SendRel, proof-internal)
  admits the pre-vote types (`ty`), a `PreTermKeep` sender term (`src`) and carries `PreVoterOk` (`pvo`);
  `antSim_send_in` is at `msk ≤ mskB1p` (the binding's `isUnmodelled` sends change nothing: `send_pre_eq`).
- **Decision.** Lead-approved (the Antithesis lead, 2026-11-26). No axiom, no premise; an invariant strengthening.

## 2026-11-26 — antithesis parity B1 (Sim stage B): `BindingOk`'s leader records not a candidate; `Reach.stay` at a drain's `by` (#33)

- **Files.** `Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/Sim/Rel.lean` (`BindingOk`),
  `Sim/Stmts.lean` (`Reach.stay`), `Sim/Scope.lean` (`ReachIn.stay`, `ReachP.stay`); the Sim proofs follow (Init, Mono,
  ReadyRel's `ReadyOk.rstay`, ReadyWin, ReadyMain, ReadyCmt, ReadyProp).
- **Change.** (Q1) `BindingOk`'s leaders conjunct: a node's leader record at its current term needs
  `S.role[n] ≠ candidate` (was `S.role[n] = leader ∨ (R.boot ∧ l.term = 1)`). Why: with check quorum a leader steps
  down to a follower at its term and its record stays (B 248 `role1`, no record removed), which the old conjunct
  rejects; its only reader (ReadyWin, a candidate's win at its term has no leader record of that term) needs only
  "not a candidate". The boot disjunct is subsumed (`BootInit`'s term-1 leader is a follower). `ReadyOk.rstay` becomes
  `ro[n] = candidate → t1 = currentTerm[n] → role[n] = candidate` (only a campaign makes a candidate, at a new term).
  (Q2) `Reach.stay` gains `DrainBy v.byE`: a `Ready` reported at the view's own state (only the pre-candidate flag
  changed, which `ReadyOutP` does not tie to raft's protocol state) is evaluated with `by = v.byE`, which the binding
  accepts only for a drain's `by`; the harness has `ByOk v.byE` at every drain.
- **Decision.** Lead-approved (the Antithesis lead, 2026-11-26). No axiom, no premise: Q1 weakens an invariant
  conjunct (still enough for its reader); Q2 adds a hypothesis to a `Reach` constructor, which the harness discharges.

## 2026-11-26 — antithesis parity B1 phase 2: the `MsgTimeoutNow` witness (`NGhost.xt`, option (b)) and the transfer frames (#33)
- **Spec (raft.Step.spec, lead- and #44-cleared, branch-only).** `%Hframe` gains the premise `(m.Type' = MsgAppResp →
  m.From' ≠ id → s.lt = W64 0)`; `%Hxwframe`'s premise widens to `MsgTransferLeader ∨ (MsgAppResp ∧ From ≠ id ∧
  lt ≠ 0)`, its ghost frame gains `xt := s'.gh.xt`, and it gains the xw-growth conjunct (`∀ p ∈ s'.gh.xw, p ∈ s.gh.xw ∨
  (p = (s.lead, s.term) ∧ follower ∧ lead ≠ 0)`: the one record a step adds is a follower's forward). Weaker than before
  only on an append response from another node while the node has a transferee (it may now record in `gh.xt`).
- **Spec (callees).** `SendOk`'s transfer clause (c): a `MsgTimeoutNow`'s `(To, term)` is in `NGhost.xt`;
  `raft.sendTimeoutNow.spec` takes `(s.gh.xt !! (to, s.term)).isSome`; `stepLeader.spec` takes it at a transfer request
  from a peer whose `Match` is the last index, and at an accepted append response from the transferee at the last
  index (`raft.Step` records it before the step). The proof-level `XQOk` (queued untyped messages) gains the same clause.
- **API vocabulary.** `isRaftMsg` gains a last conjunct: a `MsgTimeoutNow`'s destination acknowledged an index past `0`
  at the message's term (`∃ i, uint.Z i ≠ 0 ∗ isAcked γ To Term i`, durable): what the harness's `send` of it reports
  (`XMsgFacts`). `XReadyOk`'s docstring points to it.
- **Proof.** `NGhost.xt` with witnesses `xtW` (inside `xfW`); `raft.Step` records `(transferee, term)` before a leader's
  transfer request (witness: `matchedOk`'s ack of the transferee's `Match` = last index, `ownRaftGhost_matched_ack`,
  last index ≥ 1 `ownRaftGhost_leader_last1`, LemmasXt.lean) and before an append response from another node with a
  transferee (`dispatch_AppRespX`: witness `isMessage`'s ack of the response's index = last index); the ghost state
  goes through the gates and the close at `s` and is recorded after it (at `s` or past `maybeCommit`).
  `StepEnd` (LemmasStepGates) gains `xtr` (`XtRec`: such a response, untraced) at the recorded state; `gated` takes
  `¬ XtRec`; `xfer` names `xt`. `stepGates_xt`/`leaderGates_xt` (TracedStepGates): the gates read no `xt`.
- **Mechanical.** The restated frames (TracedRaftStepBundle, TracedUntracedRaftStep, TracedRawNodeAdvance, RaftStepNoSnap)
  and the bare ghost frames by `frame_rw.py`; `gated`'s readers by `gated_rw.py` (`(by xtrec_tac)`); the `%Hframe` users'
  one-argument appends (a traced node's `lt = 0`, the type, an `Advance` step's own sender).
- **Decision.** Lead's option (b) (2026-11-26), #44 cleared. No axiom, no top-level premise.

## 2026-11-26 — antithesis parity B1 phase 2: `RawNode.TransferLeader` over `ownRawNodeAt` at a transfer-on mode (#33)
- **Spec (changed scope).** `RawNode.TransferLeader.absSpec` (RawNodeAbsSpecs.lean): was `∀ sc : Option RnMode` with
  `S = (sc = some ·)` (no proof); now, as ReadIndex/ReportUnreachable, at `some md` for every mode without snapshots or
  configuration changes (`raft.Step.untracedNs`, `AckScope`), `S = (· = md)`; the form (premise `∀ md, S md →
  md.transfer = true`, post `TransferEndR id r to r'`) unchanged. No scope with transfer off had a use (the form's
  premise excludes it); `sc = none` (outside the harness) keeps the old `RawNode.TransferLeader.spec`.
- **Proof.** `RawNode__TransferLeaderAbs.lean` (new): `transferEnd_of_stepEnd` (`StepEnd.xfer` on a local
  `MsgTransferLeader`: the state but for the ghost records, `lt`, the outbox and same-`Match` `Progress` values; the
  protocol reading kept, or a leader's `SendsEnd` to the transferee, a voter other than the node), `transferEndR_of`,
  `RawNode.TransferLeader.wp_absProof`; the scope's `XScopeOk` kept from `%Hxwframe`'s growth conjunct (the one record a
  step adds is a follower's forward to its leader, a member by `XScopeOk`'s lead clause). `rnScopeAt_keepSomeX`
  (RawNodeReadyAt.lean): `rnScopeAt_keepSome` given `XScopeOk` across the step.
- **Not yet.** `RawNode.TransferLeader.apiSpec` (step D: the sealed `rawNode` at `some md`).
- **Decision.** Design §4's row (lead-approved); successor 9's plan. No axiom, no premise.

## 2026-11-26 — antithesis parity B1 phase 2, item 5: a reported role read by `roleProto` (#33)
- **Spec (weakened, then strengthened at a pre-candidate; lead-approved, design §4).** `roleProto : StateType → Role`
  (RawNodeAt.lean; `StatePreCandidate` and unknown values ↦ follower; `roleProto_roleGo`, `roleProto_stateW64`).
  `PIdle`'s role conjunct `roleGo ps.role = rs.role` → `roleProto rs.role = ps.role`; `ReadyOut`'s first conjunct
  `roleAfter rs.role ss = roleGo ps.role` → `roleProto (roleAfter rs.role ss) = ps.role ∧ (roleAfter rs.role ss =
  StatePreCandidate → ps.lead = W64 0)` (a reported pre-candidate a follower with no leader). The old forms imply the
  new (`roleProto ∘ roleGo = id`; `roleGo` never gives `StatePreCandidate`), and the new hold at a pre-candidate, which
  the old did not: what HasReady/Ready at a pre-vote-on mode need.
- **Proof.** `pidle_of_hasReady` no longer reads pre-vote off (`ownRaftPhysC_precand` dropped from HasReady's proof);
  `RawNode.Ready.wp_absProof` from readyWithoutAccept's `roleAfter rs.role ss = stateW64 s.role` alone
  (`toPState_lead_of_stateW64`). No consumer read the old conjuncts (Sim uses its own `ReadyOutP`; the harness carries
  `PIdle` unopened).
- **Decision.** Lead's item 5 (2026-11-26). No axiom, no premise.

## 2026-11-26 — antithesis parity B1 phase 2: `StepEnd.prevote` on a stale `MsgPreVote` (#33)
- **Spec (strengthened, internal).** `StepEnd.prevote` (LemmasStepGates.lean) was `¬ StaleMsg s m → m.Type' = MsgPreVote →
  PreVoteStepEnd …`; now `m.Type' = MsgPreVote → PreVoteStepAll …` (new abbrev: stale → `s' = sendMsgs s
  [Msg.plain .preVoteResp id m.From' s.term true]`, Go's `m.Term < r.Term` arm; not stale → `PreVoteStepEnd` as
  before). `raft.Step.spec`'s text unchanged (StepEnd is its `stepClose` premise's content, a definition).
- **Proof.** The four branch posts `"%Hpv"` (raft__Step/MsgPreVote{,_eq,_gt,_lt}.lean) at `PreVoteStepAll`; `_lt` proves the
  stale arm (`rfl`); ElectionLemmas' two closers wrap theirs by `PreVoteStepAll.of_fresh`; raft__Step.lean's `end_mk`,
  `end_ty`, the AppRespX and transfer closes and the PreVote close adapted. For `StaleEnd`'s third arm in the lifting.
- **Decision.** Lead's decision 4 (2026-11-26). No axiom, no premise.

## 2026-11-26 — antithesis parity B1: a fresh node's view, the storage registry, `memoryOf`'s dummy entry (#33)
- **Files.** `HarnessRun.lean` (`nodeOwn`'s `.down`, `antCluster`), `RunCluster.lean` (`viewInit`, `RunCluster.wp_proof`'s
  hypotheses), `Spec/.../antithesis/memoryOf.lean`, and a `variable [AntStor GF]` line in the 62 Spec/Proof files of the
  antithesis package that mention `antCluster` or a spec that does (mechanical).
- **`.down`.** Its pure part was `v.alive = false ∧ v.Idle ∧ v.dur = durOf v.r ∧ PInitR γ.R v.r`; now
  `AntSim.FreshView γ.R v ∧ v.byE = go!"boot"` (FreshView implies the four). `node.start` needs it: `antSim_boot`
  takes `FreshView` of the node's view, and `drain` is called with the view's `by` (`"boot"`; the boot report keeps
  it). `viewInit` gets `byE := go!"boot"` (`FreshView` does not constrain `byE`; `antSim_init` holds at any).
- **`antCluster`.** Takes `[AntStor GF]` and gains `antStorInv` (the registry `node.start` registers its
  `bootStorage` in). `RunCluster.wp_proof` allocates the registry and its invariant, then takes the run's storage
  model `antStorageModelNC` (`AntStorageStart.lean`, S4's `RunClusterStorage` restored) by `letI`; its six callee
  hypotheses that mention `antCluster` are now `∀ [AntStor GF], letI : StorageModel GF := antStorageModelNC; …spec`
  (S4's pattern). `RunCluster.spec`, `Main.spec` and the top level unchanged.
- **`memoryOf.spec`.** The post also returns `memLog γs 0 DFrac.discard [zero_val EntryM]` (`NewMemoryStorage`'s
  dummy entry; `node.start`'s `Term(0)` in a run without boot reads it).
- **Decision.** Lead (2026-11-26), all three. No axiom, no top-level premise (driver-internal statements).


## 2026-11-26 — antithesis parity B1 (Sim stage B, reads): the read-index messages, a forwarded read request at term 0, reads only with reads on (#33)
- **Rel (C4).** `MsgShape`: `m.src ≠ m.dst` only for `m.ty ≠ .readIndex`, and a read request is at term `0` with a
  proposal (`(m.ty = .propose ∨ m.ty = .readIndex) → m.term = W64 0`). A follower passing a forwarded `MsgReadIndex`
  on to its leader keeps its `From` (raft's `send` stamps `From` only when unset), which may be that leader (A forwards
  to B; B, now A's follower, sends it back to A with `From = A`; raft answers it locally, `preadRespond`; raft's
  `NetMsgOk` allows it); `send` stamps no term on it.
- **Rel (C1).** `PendOk .readIndex`: `q.term = W64 0 ∧ ∃ j, q.src = nodeId j` (was `q.src = id`: the forward keeps the
  source); `PendOk .readIndexResp`: `q.src = id ∧ q.term = v.ps.term` (`preadRespond` stamps the node's term; `send`
  needs `NetOk`'s sender term). `NodeFacts` gains a 12th conjunct (`NodeFacts.readSrc`): every deferred request's
  `From` and a leader's read-only queue's sources are `0` or a node, so that an answer (`MsgReadIndexResp`) is to a
  server (`PendOk`); sources enter only with a `MsgReadIndex` (`ReadIdxEnd`), `pbecomeLeader` resets the queue.
- **Rel (C4, C1), entries.** `MsgMask`'s first conjunct `R.md.confChanges = false → (app ∨ propose) → EntsNormal
  m.entries` → `R.md.confChanges = false → EntsNormal m.entries` for every type (only an append, a proposal, a read
  request and its answer carry entries; a read request's is its context, which `preadRespond` hands back in the
  `MsgReadIndexResp`, and `ReadyMsgShape` needs it normal). `NodeFacts`' 12th conjunct (`NodeFacts.readSrc`) also states,
  without conf changes, `EntsNormal` of every deferred request's entries (`rd.pend`) and of a leader's queued requests'
  (`ro.pending`): they enter only with a `MsgReadIndex` (`ReadIdxEnd`), the local one's entry normal (`readMsg`), a
  network one's by `MsgMask`.
- **Stmts.** `Reach.input`'s recv premise `m.term ≠ W64 0` → `(m.ty ≠ .readIndex → m.term ≠ W64 0)`: a forwarded
  read request is at term `0` and is delivered (the driver drops only `MsgProp` with Forward off); raft's `Step` takes
  it (`m.Term == 0`, `RecvEnd`'s first arm). `InputStep`'s `.readIndex c` arm gains `R.md.reads = true` (the driver's
  reader runs only with reads on; raft's `ReadIndex` spec gives `RecvEndR` only then); without it the plain statements
  are false at `R.md.reads = false` (`NodeFacts.roPend`, `MsgMask`'s `NetTy`). Harness obligations: the recv premise
  from raft's stamped-type message facts (as at S4), `R.md.reads = true` at a `ReadIndex` input.
- **MsgShapeStmt.** `ReadyMsgShape`'s `q.src = id` only for `q.ty ≠ .readIndex` (same reason as `MsgShape`).
- **Open (B2).** `RestartR` lacks `r0.p.rd.pend = []` for the read-source conjunct at `bootR` (design §7 item 8).
- **Decision.** Lead-approved (the Antithesis lead, 2026-11-26). No axiom, no top-level premise beyond the two
  harness-discharged hypotheses above.

## 2026-11-26 — antithesis parity B1 phase 2, step B: `RnScope`'s pre-candidate and membership facts (#33)
- **Spec (strengthened scope; lead's decisions 1 and 2).** `RnScope md id rs s` (RawNodeAt.lean; the node id added as an
  argument) gains two last conjuncts: `md.prevote = true → s.role = .preCandidate → s.lead = W64 0` (Go's
  `becomePreCandidate` `r.lead = None`; every later `lead` write changes the role) and `md.confChanges = false →
  md.nonVoters = true → s.role ≠ .follower → id ∈ domSet s.prvals` (only a promotable node campaigns, `hup`/HupOkC's
  `id ∉ c.voters → s' = s`; with a fixed configuration a leader stays a member). Both vacuous at `{}`
  (`RnScope_empty` unchanged in content, `id` implicit). Producers: the restart (a follower), the three inputs proved at
  a general mode (ReportUnreachable, ReadIndex, TransferLeader: role and lead kept, `Progress` values of the same `Match`:
  `RnScope.with_prvals`, `mem_domSet_of_prvalsMatch`; `transferEnd_of_stepEnd`'s `prvalsMatch` fact now unconditional).
  The other inputs re-prove them with the lifting at a general mode (step C).
- **Decision.** Lead's decisions 1 and 2 (2026-11-26). No axiom, no premise.

## 2026-11-26 — antithesis parity B1 phase 2, step D (first part): the sealed `rawNode` at a mode; `NewRawNode.restartAtApiSpec` (#33)
- **Spec (sealed predicate's signature; lead's order for node.start).** `rawNode γ md rn id rs r qs ip :=
  ownRawNodeAt … (some md)` (RawNodeApi.lean; until now fixed at `some {}`). Every apiSpec and law instantiates it at
  `md = {}` (`fun γ => rawNode γ {}`), text and proofs otherwise unchanged; their generalization to `∀ md` is step D's rest.
- **New statement.** `NewRawNode.restartAtApiSpec` (RawNodeStartApi.lean, a defs module): `NewRawNode.restartAtSpec
  (some md)`'s text over `rawNode γ.raftNames md …`, for every `md` with `snapshots = false` and `confChanges = false`;
  premises `RestartScopeOk … md` directly, `storCapF (interface.ok si) 0` unguarded; the post's ghost prefix `[]` (the
  boundary is `base0` without snapshots). Proved in RawNodeApiLinked.lean (`NewRawNode.wp_proofRestartAtApi`, from
  `NewRawNode_restartAt_impl (some md)`). `restartR` and `RestartScopeOk` moved from RawNodeStart.lean (proof tier) to
  RawNodeStartApi.lean, unchanged, so the harness can name them.
- **Users to adapt (not the raft helper's files).** HarnessRun.lean:521, HarnessInput.lean:116 and :125 write `rawNode
  γ.raft.raftNames rn …`: insert the mode (`{}` today, `γ.R.md` once the apiSpecs are at `∀ md`).
- **Decision.** Lead's order (2026-11-26). No axiom, no premise.

## 2026-11-26 — antithesis parity B1: `TimeoutNowEndR`'s campaign arm only at a follower (#33)
- **Spec (tightened end relation; Sim's request).** `TimeoutNowEndR` (Protocol/InputEnd.lean): the campaign arm is
  `p1.role = .follower ∧ CampaignEnd … p1 ctxTransfer r'.p` (`p1` after the preamble). Go (`raft.go` v3.7.0):
  `stepCandidate` ignores `MsgTimeoutNow` (`:1712`, also a pre-candidate's step function), `stepLeader` has no arm for it;
  only `stepFollower` campaigns (`:1758`). Spec stepCandidate's result gives `s' = s` for it, so the tightened form is
  provable; the leader's `SendsEnd` arm stays (stepLeader's spec: `ReplSends`). A pre-candidate reads as a follower in
  `PState` (its ignoring is the `r'.p = p1` arm). Nothing proves `TimeoutNowEndR` yet; the Sim does not use the looser
  form. Part copies.
- **Decision.** Sim helper's request via the lead (2026-11-26). No axiom, no premise.

## 2026-11-26 — antithesis parity B1 phase 2, step B: `StepEnd.xstale`, a stale received `MsgTransferLeader` (#33)
- **Spec (strengthened end state; additive).** `StepEnd` (LemmasStepGates.lean, `raft.Step.spec`'s post) gains a fifth
  field `xstale : StaleMsg s m → m.Type' = MsgTransferLeader → ∃ X Y b, s' = { s with gh := { s.gh with xw := X, xt := Y,
  xs := b } }`. Defect: `xfer` covers only a fresh request and `gated` excludes the type, so `StepEnd` said nothing of a
  stale forwarded transfer request (a follower's forward stamped with an older term), while `TransferRecvEndR`'s first
  arm needs the `RState` kept. Evidence: Go's `Step` (`raft.go`, `m.Term < r.Term` arm) ignores a stale
  `MsgTransferLeader` (neither a leader message nor a pre-vote, so no answer); `raft__Step.lean`'s transfer branch already
  had it (`(Hend (.inr hT)).1 hst : s' = s_x ∨ LowSend …`, `LowSend` impossible by type). `raft.Step.spec`'s text
  unchanged. Constructors extended: `raft__Step.lean`'s `end_mk`/`end_ty` macros and its two explicit tuples (the transfer
  branch, from `Hend`'s stale conjunct; the pre-vote branch, vacuous by type).
- **Use.** `transferRecvEndR_of_stale` / `transferRecvEndR_of_stepEnd` (RawNode__TransferLeaderAbs.lean):
  `TransferRecvEndR` at the `RState` reading for every received transfer request (stale, higher term, current).
- **Decision.** Lead-approved (the Antithesis lead, 2026-11-26). No axiom, no premise.

## 2026-11-26 — antithesis parity B1 phase 2, step C0: `RawNode.Step.form` at the mode's types, the transfer arm (#33)
- **Spec (the lead's statement, design §2/§4).** RawNodeAbsSpecs.lean: new `stepTypes md` (design §2's text:
  `antStepTypes` and the pre-vote, read-index, transfer, forwarding, snapshot and storage-acknowledgement types by flag;
  `stepTypes_empty : stepTypes {} = antStepTypes`). `RawNode.Step.form`'s scope premise: the type in `stepTypes md`
  (was `antStepTypes`), a heartbeat response's empty context only at `md.reads = false`, the sender still in
  `γ.reCfg` (the lead's decision 2: in B1 a non-voter never sends; `γ.ids` and an `errStepPeer` arm are a B3 item).
  Post `%Hend` gains the Sim's `InputStep .recvX` text (Sim/Stmts.lean:106-108) at the message's transfer reading:
  `∀ x, xmsgOf st = some x → (x.ty = .timeoutNow ∧ TimeoutNowEndR id r x r') ∨ (x.ty = .transferLeader ∧
  TransferRecvEndR id r x r')`. No `errStepPeer` disjunct: with the sender in `γ.reCfg` and no configuration change
  the sender has a `Progress`, so the path is not taken (the lead's decision 3, "whichever is simpler and sound").
  At `md = {}` (the only scope proved so far) the new conjunct is vacuous (`antStep_xmsg_none`).
  StepEndNetK.lean: `stepTypes_sub` (snapshots, forwarding, async off → `stepTypes md ⊆ netTypesK`).
- **Decision.** The Antithesis lead (2026-11-26, decisions 1-3). No axiom, no premise.

## 2026-11-26 — antithesis parity B1 phase 2, step C: `PrecandVoteRespResultC`'s non-win exact (#33)
- **Spec (strengthened internal result; additive).** `PrecandVoteRespResultC` (Spec/go_etcd_io/raft/v3/stepCandidate.lean,
  `stepCandidate`'s pre-candidate `MsgPreVoteResp` result) gains `(won = false → ¬ JQuorum c (granted votes'))`. Defect:
  only `won = true → JQuorum …` was stated, so a pending `poll` could leave a pre-candidate at a quorum tally, and
  `RnScope`'s conjunct "a pre-candidate's tally is not a quorum" (conf changes off) was not provably kept by
  `RawNode.Step`. Evidence: Go's `poll` is exact (`raft__poll.spec`: `res = VoteWon ↔ JQuorum c (granted votes')`), and
  `stepCandidate` campaigns exactly on `VoteWon`. Proof: stepCandidate.lean's `Hres_pv` takes the conjunct, discharged
  from `Hwon` in the lost and pending branches. Readers destructuring it gain one `_` (StepEndBk, InputEndLift,
  raft__Step/prevote_lemmas). Part copies.
- **Use.** StepEndRole.lean (new): `RoleFn` (a pre-candidate after a B1 network step was one before, its leader kept, its
  tally kept or not a quorum; a follower leaves the follower role only as a voter), `roleFn_of_stepEnd`.
- **Decision.** The Antithesis lead (2026-11-26). No axiom, no premise.

## 2026-11-26 — antithesis parity B1 phase 2, step C1: `RawNode.Step.absSpec` at every scope `Option RnMode` (#33)
- **Spec (the lead's statement, decision 1).** RawNodeAbsSpecs.lean: `RawNode.Step.absSpec := ∀ sc : Option RnMode,
  (∀ md, sc = some md → md.snapshots = false ∧ md.confChanges = false ∧ md.forwarding = false ∧ md.async = false) →
  RawNode.Step.form (ownRawNodeAt … sc) (fun md => sc = some md)` (was `∀ sc : Bool` at `basicScope sc`, i.e. only
  `md = {}`). The premise names the four features B1 does not turn on: forwarding (a network `MsgProp` is in
  `stepTypes md` and has no proof yet) and async (the storage acknowledgements) besides the lead's "snapshots and
  configuration changes off". `spec_of_abs` instantiates `none` (premise vacuous), `apiSpec_of_abs` `some {}`.
- **Proof.** RawNode__StepAbs.lean at `sc = some md`: `RecvEndR` by `recvEnd_of_stepEnd_netK` over `LiftScopeK`, the
  transfer arm by `timeoutNowEndR_of_stepEnd` / `transferRecvEndR_of_stepEnd`, the boundary by `ipEnd_of_stepEnd_netK`,
  the scope kept by `RnScope.step` (StepEndRole.lean: the pre-candidate and membership conjuncts from `RoleFn`; the
  reads-off conjunct now for every B1 type, `recvEnd_rd_nr` and the transfer relations' `rd_lead`) and `XScopeOk`
  (the leader kept, cleared, the sender or the node itself, `recvEnd_lead`; a known leader's term past `0`,
  `ownStepGhost_leadNz`; `xw` grown only by a forward to a known leader).
- **Decision.** The Antithesis lead (2026-11-26, decision 1). No axiom, no premise.

## 2026-11-26 — antithesis parity B1 phase 2, step C2: `RawNode.Tick.absSpec` and `RawNode.Campaign.absSpec` at every scope `Option RnMode` (#33)
- **Spec (the lead's statement, decision 1, as C1's).** RawNodeAbsSpecs.lean: `RawNode.Tick.absSpec` and
  `RawNode.Campaign.absSpec := ∀ sc : Option RnMode, (∀ md, sc = some md → snapshots, confChanges, forwarding, async off)
  → form (ownRawNodeAt … sc) (fun md => sc = some md)` (were `∀ sc : Bool` at `basicScope sc`). `spec_of_abs` at `none`,
  `apiSpec_of_abs` at `some {}`.
- **Proof.** RawNode__TickAbs / RawNode__CampaignAbs at `some md`: `TickEnd` at any flags (`tickHbEnd_lift`: the quorum
  check's step-down, `TickEnd`'s last arm, `cqEndN_of_stepEnd`; the heartbeats' context `hbCtx` of the read-only queue at
  any read state); the scope kept by `RnScope.stepG` (a pre-campaign's pre-candidate has no leader and an empty tally,
  `hupRole_of_stepEnd`, `not_jquorum_granted_empty`; `tick_role`), `XScopeOk` (`tickEnd_lead`). Lifting lemmas generalized
  (no statement of record): `tickEnd_of_stepEnd_beat`, `logst_of_stepEnd_beat`, `bk_of_stepEnd_beat` take the role facts
  they read instead of `LiftScope`, `bk_of_stepEnd_hup` none, `tickEnd_of_stepEnd_beat` no empty read-only queue.
- **Decision.** The Antithesis lead (2026-11-26, decision 1). No axiom, no premise.

## 2026-11-26 — antithesis parity B1 phase 2, step C3 (Propose): `RawNode.Propose.absSpec` at every scope `Option RnMode` (#33)
- **Spec (the lead's statement, decision 1, as C1's).** RawNodeAbsSpecs.lean: `RawNode.Propose.absSpec := ∀ sc : Option
  RnMode, (∀ md, sc = some md → snapshots, confChanges, forwarding, async off) → form (ownRawNodeAt … sc) (fun md => sc =
  some md)` (was `∀ sc : Bool` at `basicScope sc`). `spec_of_abs` at `none`, `apiSpec_of_abs` at `some {}`.
- **Proof.** RawNode__ProposeAbs at `some md`: `ProposeEnd` over `LiftScopeK` (`FnScope`); the scope kept by
  `RnScope.stepG` (the role kept, `LocalFrame`; a pre-candidate drops the proposal and keeps its state,
  `preCand_of_stepEnd_prop`), `XScopeOk` (`proposeEnd_lead`). Lifting lemmas generalized (no statement of record):
  `proposeEnd_of_stepEnd`/`recvEnd_of_stepEnd_prop` take `FnScope`, `logGrow_of_stepEnd_prop`/`bk_of_stepEnd_prop` no scope.
- **Decision.** The Antithesis lead (2026-11-26, decision 1). No axiom, no premise.

## 2026-11-26 — antithesis parity B1 phase 2, step C3 (Advance, HasReady): `RawNode.Advance.absSpec` and `RawNode.HasReady.absSpec` at every scope `Option RnMode`; `Advance.form`'s pre-vote premise only at pre-vote off (#33)
- **Spec (the lead's statements).** RawNodeAbsSpecs.lean: `RawNode.Advance.absSpec` and `RawNode.HasReady.absSpec := ∀ sc :
  Option RnMode, (∀ md, sc = some md → snapshots, confChanges, forwarding, async off) → …` at `ownRawNodeAt … sc` (were
  `∀ sc : Bool` at `basicScope sc`; decision 1, as C1/C2); HasReady's idle fact `∀ md, sc = some md → PIdle … ∧ ip = …`
  (was `sc = true →`). **`RawNode.Advance.form`'s premise weakened** (lead's decision, design §2 table): `∀ md, S md →
  md.prevote = false → ∀ q ∈ qs, q.ty ≠ .preVoteResp` (was `∀ md, S md → ∀ q ∈ qs, …`): at pre-vote on a queued
  `MsgPreVoteResp` (the pre-candidate's self answer) is stepped as any self-addressed response, `RecvEnd` at the node's
  flags (`recvEnd_of_stepEnd_netK`, the pre-candidate's tally below a quorum from `RnScope`). The proof no longer reads the
  premise. `spec_of_abs` at `none`, `apiSpec_of_abs` at `some {}`.
- **Proof-internal (no statement of record).** `AckEnd` (LemmasStepGates.lean) gains `s'.lead = s.lead ∧ s'.votes = s.votes`
  (`toPState` hides both at a pre-candidate; `RnScope`'s pre-candidate conjuncts through `Advance`'s storage
  acknowledgements), proved by `rfl` in raft__Step/MsgStorageAppendResp.lean, MsgStorageApplyResp.lean and raft__Step.lean's
  snapshot-acknowledgement close (the end states are `s` with the log, progress and learner maps replaced).
  RawNode__AdvanceAbs at `some md`: `advStep_pure` over `LiftScopeK` (`RoleFn`, the leader kept, cleared or the node as a
  new leader: `recvEnd_lead_resp`; storage acknowledgements `roleFn_ack`), the loop's invariant `RnScope md ∧ XScopeOk`.
  RawNode__HasReadyAbs at `some md` (`durTie_scopeOpt`, `pidle_of_hasReady` reads the log's boundary only).
- **Decision.** The Antithesis lead (2026-11-26: decision 1; the `Advance.form` premise at pre-vote off). No axiom, no premise
  added.

## 2026-11-26 — antithesis parity B1 phase 2, step C4: `RawNode.readyWithoutAccept.spec`/`acceptReady.spec` and `RawNode.Ready.absSpec` at every scope `Option RnMode` (#33)
- **Spec (approved, C4).** Spec/…/RawNode__readyWithoutAccept.lean and RawNode__acceptReady.lean: `sc : Bool` → `sc :
  Option RnMode` with decision 1's premise `∀ md, sc = some md → snapshots, confChanges, forwarding, async off` (the
  proofs read the scope's no-snapshot facts; the approved text named only the type change); `basicScope sc` → `sc`.
  readyWithoutAccept's in-scope fact `∀ md, sc = some md → rs.delivered ++ ce <+: r.p.log ∧ … ∧ (md.transfer = false →
  ∀ q ∈ ms, (absMsgOf q.st).isSome)` (was `sc = true → roleGo r.p.role = stateW64 s.role ∧ … ∧ ∀ q ∈ ms, …`: the
  role conjunct dropped, unused since 30c8840abc; typed only at transfer off). acceptReady's `%Hout` at `∀ md, sc = some md
  →`. RawNodeAbsSpecs.lean: `RawNode.Ready.absSpec` at decision 1's form (was `∀ sc : Bool`).
- **Proof.** RawNode__readyWithoutAccept/acceptReady at `Option RnMode` (`rnScopeAt_pureOpt`, `rnScopeAt_keepOpt`,
  `durTie_scopeOpt`). RawNode__ReadyAbs at `some md`: the transfer conjuncts of `Ready.form` (each message typed or a
  transfer message; `XReadyOk`) from the named state's queues (`ownRawNodeReadyS_xq`: `ownRaftPhysReady`'s `XfOk`,
  `outboxRelP`, `MsSub`; `xmsgOf_isSome_of_shape`, `xReadyOk_of` with the scope's `XScopeOk` at transfer on; typed at
  transfer off). Users at `none`: TracedRawNodeReady.lean, node__run_gated.lean (mechanical: `false` → `none (fun _ h =>
  by cases h)`), RawNodeSpecOfAbs.
- **Decision.** The Antithesis lead (C4 approved; decision 1). No axiom, no top-level premise.

## 2026-11-26 — antithesis parity B1 phase 2, step D: the RawNode apiSpecs and `rawNode` laws at every mode (#33)
- **Spec.** RawNodeApi.lean: `RawNode.{Step,Tick,Campaign,Propose,Ready,Advance}.apiSpec := ∀ md : RnMode, md.snapshots =
  false → md.confChanges = false → md.forwarding = false → md.async = false → form (fun γ => rawNode γ md) (fun md' =>
  md' = md)` (were at `{}`); `ReportUnreachable.apiSpec`, `HasReady.apiSpec` likewise; **new** `RawNode.ReadIndex.apiSpec`
  and `RawNode.TransferLeader.apiSpec` (their forms over `rawNode γ md`, the forms' own reads/transfer premises). The
  `rawNode` laws (wf, noSnap, logTerms, phsTerm, scope, logRecs, leader, tally, commit, committed, commitInv, entries,
  term_tc, raise_tc, appended) at `∀ md` with the same four premises; `rawNode_scope` also takes `md.nonVoters = false`
  (its `id ∈ γ.reCfg` is `RnCfgIn`'s non-voter conjunct). `NewRawNode.emptyStartApiSpec` still at `{}` (boot, deferred).
- **Proof.** RawNodeApiLinked: `apiSpec_of_abs` at `some md` (`some_eq_some_md`); `rawNode_ghost` at a mode without
  snapshots (the scope's no-snapshot conjunct); new `ReadIndex/TransferLeader.wp_apiProof`.
- **Decision.** The Antithesis lead (D; decision 1's scope). `rawNode_scope`'s non-voter premise: flagged to the lead.
  No axiom, no top-level premise.

## 2026-11-26 — antithesis parity B1: `PInitR`'s read state fresh (#33)
- **Spec (strengthened Sim definition; node.start's request).** `PInitR R r` (Sim/Rel.lean): the last conjunct
  `r.p.rd.pend = []` → `r.p.rd = {}` (no `ReadState`, a fresh read-only object, no deferred request).
- **Defect / evidence.** `NewRawNode` restarts a node at `restartR … = {restartP … with …}`, whose read state is
  `initPState`'s `{}`; `nodeOwn`'s `.loop` phase after `node.start`'s restart needs the restarted state to be the
  view's (`Reach.stay`), and `FreshView` (through `PInitR`) left `rd.states`, `rd.ro` unconstrained, so the equality
  was unprovable (`HarnessStart.restartR_fresh`).
- **Users.** `FreshView` is a premise everywhere it is consumed (`antSim_init`, `antSim_boot`, `nodeOwn .down`); its one
  producer is `RunCluster.viewInit_fresh` (`viewInit`'s `rd` is `{}`: still `rfl`). Sim/Init.lean derives the old
  `rd.pend = []` from it; Sim/Boot.lean and `HarnessStart.fresh_dur` ignore the conjunct.
- **Decision.** Lead-approved (the Antithesis lead, 2026-11-26). No axiom, no premise.

## 2026-11-26 — antithesis parity B1, group E (S1): the Sim's ready and quiet theorems at any admissibility (#33)
- **Spec.** `AntSim.rdCtx_of`, `AntSim.antSim_ready_in`, `AntSim.antSim_quiet_in` (Sim/Ready, ReadyAll, Quiet) and
  HarnessInput's `antSim_quiet_in.law`: the `Reach`/`Quiet` premise at an implicit `{Adm}` instead of `admOf G`
  (a generalization: `admOf G` is one instance).
- **Defect.** The harness's `.loop` phase carries `Reach … (AdmFold γ.dec γ.R.c0)`, and a `StepR` derivation at `AdmFold`
  does not transport to `admOf G`; the drain could not apply the theorems.
- **Evidence.** The proofs read `Adm` only through `ReachIn.toP` and `nodeOk_quiet`, both `Adm`-generic: no proof edit
  beyond the binder.
- **Decision.** The Antithesis lead (S1, approved). No axiom, no top-level premise.

## 2026-11-26 — antithesis parity B1, group E (S4, part 1): `RawNode.Ready`'s post gains the pre-candidate's pre-vote flag and the read states (#33)
- **Spec.** RawNodeAbsSpecs.lean, `RawNode.Ready.form`'s `%Hout` (under `∀ md, S md`) gains
  `(roleAfter rs.role ss = StatePreCandidate → rs.k.prevote = true) ∧ sts = r.p.rd.states` (a strengthening).
  Spec/…/RawNode__readyWithoutAccept.lean: the named state's pure facts gain `sts = s.rd.states ∧
  (s.role = .preCandidate → s.prevote = true)` (a strengthening of the internal spec; readers other than
  RawNode__ReadyAbs drop the conjunction with `-`, unchanged).
- **Defect.** The drain's `ReadyOutP` (Sim) needs a reported pre-candidate's pre-vote flag on (`R.k n`, via
  `RsView`'s `rs.k`) and the `Ready`'s read states to be the node's; the post said neither (`ReadyOut` has no
  read clause).
- **Evidence.** readyWithoutAccept already instantiated `sts := s.rd.states` and had `Hprecand`
  (`ownRaftPhysC_precand`) in scope; RawNode__ReadyAbs reads `rs.k.prevote = s.prevote` off the scope's `KTie`.
- **Decision.** The Antithesis lead (S4 (a)(b), approved). No axiom, no top-level premise.

## 2026-11-26 — antithesis parity B1, group E (S2): `RsView` relates the last reported role (#33)
- **Spec.** HarnessRun.lean's `RsView` (nodeOwn's record against the view) gains `roleStr rs.role = AntSim.roleS v`
  (S4's `rs.role = roleGo v.ps.role`, which parity had dropped).
- **Defect.** A `Ready` with a `nil` `SoftState` reports `n.role`, i.e. `rs.role` (`roleAfter rs.role none`); without the
  clause the drain could not relate it to the view's role (`ReadyOut`'s role reading).
- **Evidence.** Inputs do not move `rs.role` nor the view's `pre`/`r` (`rsView_noteInput`'s new `hrole`, `rfl` by
  default); node.start's fresh node is a follower. Mechanical: node__tick/node__campaign read `rs.flw` as
  `hrv.2.2.2.2.2.1`; node__start's tuple gains the role component.
- **Decision.** The Antithesis lead (S2, approved). No axiom, no top-level premise.

## 2026-11-26 — antithesis parity B1, group E (S4 (d), part 1): the cluster's acknowledgement maps named for exactly its ids (#33)
- **Spec.** Protocol/Facts.lean `ownRaftGhost_alloc_core_reg_tr`'s post gains `⌜domSet γ.reAcks = ids⌝` (first conjunct;
  `alloc_maps` already proved it, the proof dropped it); `ownRaftGhost_alloc_core_reg` unchanged (drops it).
  ClusterAllocRun's `cluster_alloc_run` (and the private `cluster_alloc_normBoot`) gain `domSet γ.raftNames.reAcks =
  GMap.listToSet ids`; RunClusterAlloc's `antRaft_alloc` gains `∀ a, (γr.raftNames.reAcks !! a).isSome → ∃ j : Fin R.N,
  a = AntSim.nodeId j`. All strengthenings of allocation posts.
- **Defect.** The drain's `XPendOk` needs a `MsgTimeoutNow`'s destination to be a server; raft hands out only `isRaftMsg`'s
  `isAcked γ dst t i` (i ≠ 0), whose node has an acknowledgement map, and no fact said which ids have one.
- **Evidence.** Static names fact from the allocation; callers' patterns gain one component (InvApiBoot `-`, RunCluster
  `Hacks`). Part 2 (antCluster's pure facts) follows group D's antCluster edit.
- **Decision.** The Antithesis lead ((d) as allocation plumbing, approved). No axiom, no top-level premise.

## 2026-11-26 — antithesis parity B1, group E (S5): a `MsgTimeoutNow`'s term bounded at its receipt (#33)
- **Spec (Sim, lead-approved receiver-side route).** Stmts.lean `Reach.input` and Scope.lean `ReachIn.input`: the
  recvX premise gains `x.ty = .timeoutNow → uint.Z x.term ≤ uint.Z v.dur.term`. ReachP's `campX` (Scope, internal)
  gains `uint.Z x.term ≤ uint.Z v.ps.term` (last field). Retired: `XNetOk`'s `MsgTimeoutNow` clause (Rel.lean),
  `XMsgFacts` and `antSim_sendX.stmt`'s `XMsgFacts G x` premise (Stmts), `RaftFacts.acks` and `GlobalOk`'s ack clause
  (Rel), `antSim_init.stmt`'s `G.acks = []` premise, `FactsLe`'s `G'.acks = G.acks` (DrainSteps), `ReadyKind.campX`
  (now unreachable). New raft law `isAcked_term_le` (AckedTerm.lean, proved): `ownDurGhost γ id S -∗ isAcked γ id t i
  -∗ ⌜i ≠ 0 → t ≤ S.term⌝ ∗ ownDurGhost γ id S`.
- **Defect.** The design's sender-side derivation (§6.4: at `sendX`, `LeaderPart`'s ack + `AckTermsOk`) needs the
  leader's `Match[dst] ≠ 0` at the message's term in the view's state; raft's `Ready` gives only `x.term ≤ p.term` and
  `isAcked`, and the stronger fact is false at a general `Ready` (a leader steps down with the message queued:
  raft.go:1284, `reset` keeps `r.msgs`). `G.acks` was never grown (no route linked raft's `isAcked` to it).
- **Evidence.** The receiver owns its durable ghost: `isAcked`'s fragment `(t,i) ↪[γa]□ ()` against `durShares`'
  `ghostMapAuth γa ½ E.acks` (`ghost_map_lookup`), `durPers` bounds `E.acks`' keys by `S.term`. The consumers
  (`quiet_reachP`, `selfPre_reachP`, `ready_cmt`'s `MatchOk`, `kind_of_reach`) read the campX field; `xnetOk_of_xpend`
  keeps the first clause; GlobalOk's projections after `BootFacts` shift (Send, ReadyRel). Every theorem strengthened
  or unchanged; the harness's node.step (group D) proves the new premise from `netXMsg`'s `isAcked` clause.
- **Decision.** The Antithesis lead (S5 receiver-side route, points 1-5, approved). No axiom, no top-level premise.

## 2026-11-26 — antithesis parity B1, group D (Q2/Q3, (a)): the network's transfer messages carry what `RawNode.Step` takes; read credits minted by the receiver (#33)
- **Spec.** HarnessRun.lean: `XNetFacts` += `Index' = 0 ∧ LogTerm' = 0 ∧ Commit' = 0 ∧ ents = [] ∧ Reject' = false` (Q3(a));
  `netXMsg` and `sendFacts`' transfer arm += `□ (⌜Type' = MsgTransferLeader ∧ Term' ≠ 0⌝ -∗ isLeader γ To' Term')` (Q3(b));
  and (lead's (a)) `□ (⌜Type' = MsgTimeoutNow⌝ -∗ ∃ i, ⌜uint.Z i ≠ 0⌝ ∗ isAcked γ To' Term' i)`;
  `causeOwn`'s pending arm is a protocol message's
  (`evRecv`) or a transfer message's (`evRecvX`, `xcause`) (Q2); new `rdMinter γ := □ (⧗ 1 ={⊤}=∗ rdCred γ 1)`, a conjunct
  of `antCluster` (after `propMinter`). Q5 (`netMsg` += the read credit) is replaced by the receiver's minting:
  `node.step` mints a stepped `MsgReadIndex`'s credit for a time receipt (`rdMinter`), so `netMsg`/`sendMsg` and
  `Cluster.send` carry none (a time receipt per clone is not reachable in `Cluster.send`'s loop: its resolutions are
  taken by the loop's automation).
  ClusterAllocRun's `isCluster_rdMint` (new, proved: `isCluster γ N -∗ ⧗ 1 ={E}=∗ rdCred γ.raftNames 1` from the
  cluster's read-credit exchange `rdPool`, as raft's `node.ReadIndex` mints with `rdPool_mint`).
- **Defect.** `RawNode.Step` takes a `MsgReadIndex`'s read credit and a stamped `MsgTransferLeader`'s `isLeader`; the
  in-flight messages carried neither, and the driver may deliver a message twice (each a clone, each stepped).
- **Evidence.** CloneMsgLaw: `netXMsg_of_clone` takes the isLeader and the acknowledgement, `rdCred_of_receipt` (for
  node.step); Cluster__send passes the persistent facts to each clone; RunCluster builds `rdMinter`
  (`isCluster_rdMint`); node__start's antCluster pattern gains one component.
- **Decision.** The Antithesis lead (Q2, Q3, (a) approved; the credits from the cluster's read-credit exchange, no new raft law). No
  axiom, no top-level premise.

## 2026-11-26 — antithesis parity B1: raft's transfer and sender facts at non-voters on (#33)
- **Spec (lead-approved).** RawNodeAt.lean `XScopeOk γ md s` (gains the mode): the known leader's membership only at
  `md.nonVoters = false`; each `NGhost.xw` record `(p.1, p.2)` past term `0` (`p.2 ≠ 0`, unguarded) and, at non-voters
  off only, `p.1 ∈ γ.reCfg`; `lead ≠ 0 → term ≠ 0` unchanged. InvRaftPhys.lean `XfOk` clause 3: a queued
  `MsgTransferLeader` is recorded in `xw` at any term (the `Term' ≠ 0 →` guard dropped; `raft.send`'s spec already
  gives the record unguarded). RawNodeAbsSpecs.lean `XReadyOk γ md id p x` (gains the mode): every transfer message to
  another node at a term at most the node's (the `timeoutNow ∨ term ≠ 0` guard dropped), a new
  `x.ty = .transferLeader → x.term ≠ 0`, and the forward's destination in `γ.reCfg` only at `md.nonVoters = false`
  (its `term ≠ 0` guard dropped). `RawNode.Step.form`: the scope premise's `From' ∈ γ.reCfg` only at
  `md.nonVoters = false`; `%Hend` gains a first arm `(r' = r ∧ ip' = ip) ∨ (the RecvEndR / XMsg / ip conjunction)`.
  RawNodeApi.lean `rawNode_scope.law`: the `md.nonVoters = false →` premise dropped; only its `id ∈ γ.reCfg` conjunct
  is guarded by it (`RnCfgIn`'s).
- **Defect.** With non-voters on, the harness cannot show a message's sender to be a voter (group D: the
  `isMessage`/`isLeader` route gives no membership: `isLeader` is `isWin`; `reWins`/`isCampK` carry none). Raft returns
  `errStepPeer` with its state unchanged for a response from a sender with no `Progress`, so the sender premise and the
  leader-membership facts it fed are needed only at non-voters off. The drain needs a handed-out `MsgTransferLeader`'s
  term past `0` without assuming it.
- **Deviation from the requested text.** The unchanged arm has no `err = errStepPeer` conjunct: that error value is
  existential inside `isInitialized` (Base.lean), not a term a spec can name. The driver reads `Step`'s error only for
  `MsgProp` (node.go); the arm is taken only for response types, so never for a `MsgProp` (group D agreed).
- **Evidence.** A stamped forward is recorded only at a follower's `(lead, term)` with `lead ≠ 0` (`%Hxwframe`'s growth
  conjunct), and `XScopeOk`'s last clause gives `term ≠ 0`. RawNode__StepAbs's `errStepPeer` early return proves the new
  arm (`errStepLocal` is still impossible in the scope). Mechanical: `XfOk.of_fields`/`xw_insert`/`snoc`,
  `ownRaftPhysC_msgs(AA)`'s premise, raft__send's transfer case, LemmasReadyR's three `Hxw` arguments
  (`fun h _ => …`), the XScopeOk keep sites (Start, Advance, Campaign, Tick, Propose, TransferLeader, Step, Ready).
- **Decision.** The Antithesis lead (approved via group D, 2026-11-26). No axiom, no top-level premise.

## 2026-11-26 — antithesis parity B1: node.sendMsg proved; its spec's no-responses premise (#33)
- **Spec (lead-approved, option (B)).** `Spec/.../antithesis/node__sendMsg.lean` `node.sendMsg.spec` gains
  `⌜st.resps = []⌝` after `⌜γ.mode.SnapStatus' = false⌝`.
- **Defect.** Go clones the message (`proto.Clone`) before `Cluster.send` drops it; the clone's law (`cloneMsg.law`,
  the registered `ClonePb`) needs a message with no responses. `sendFacts`' protocol and transfer arms give it
  (`NetMsgOk`'s last conjunct), but its first arm (a `MsgProp` at forwarding off) does not.
- **Evidence.** The caller (the drain) has, for each message of a `Ready`, raft's `isRaftMsg` (`Henter`), whose
  `SentMsgShape` ends in `st.resps = []`. `sendFacts` unchanged (the alternative, (A), was a conjunct of its first arm).
- **Proof.** `node.sendMsg.wp_proof` (node__sendMsg.lean, NEW): `msgPtsCC_ro_split` (the content read-only, the
  capacity kept), `cloneMsg_law_of`, `msgPtsCC_clone_net`, `Cluster.send.spec`. `#print axioms`: std +
  `pbMessageC_reg` (baseline TCB, as `Cluster.send`'s).
- **Decision.** The Antithesis lead (2026-11-26). No new axiom, no top-level premise.

## 2026-11-26 — antithesis parity B1, group E (S4 (d), part 2): the cluster's winners maps named for exactly its ids; `antCluster` carries both names facts (#33)
- **Spec.** Protocol/Facts.lean `ownRaftGhost_alloc_core_reg_tr`'s first conjunct is now `⌜domSet γ.reAcks = ids ∧
  domSet γ.reWins = ids⌝` (`alloc_maps`' fact for the winners map, which the proof dropped). ClusterAllocRun's
  `cluster_alloc_run` (and `cluster_alloc_normBoot`) gain `domSet γ.raftNames.reWins = GMap.listToSet ids`;
  RunClusterAlloc's `antRaft_alloc` gains `∀ a, (γr.raftNames.reWins !! a).isSome → ∃ j : Fin R.N, a = AntSim.nodeId
  j`. HarnessRun's `antCluster` gains a last pure conjunct: both facts (acknowledgement and winners maps named for the
  run's servers only), proved in `RunCluster`. All strengthenings of allocation posts / a persistent cluster fact.
- **Defect.** The drain's `XPendOk` needs a transfer message's destination to be a server. Raft hands out only
  `isRaftMsg`'s certificates: a `MsgTimeoutNow`'s `isAcked γ dst t i` (i ≠ 0, so `reAcks !! dst = some _`) and a stamped
  `MsgTransferLeader`'s `isLeader γ dst t` (its `isWinCore`: `reWins !! dst = some _`; new lemma `isLeader_wins`,
  AckedTerm.lean, with `isRaftMsg_xdst` reading both). No fact said which ids have those maps. Drain side
  (DrainSteps `xdst_server`): the certificates' maps plus `antCluster`'s facts give the destination a server;
  DrainBridge's `xPendOk_of` takes it (`htn`, `htr`) in place of the interim `hcfg`/`hnv` (non-voters are on in B1,
  so `XReadyOk`'s configuration clause is not usable).
- **Evidence.** Callers' patterns: ClusterAllocRun's `%Hdom` split, RunClusterAlloc `Hwins`, RunCluster `Hwins` and
  the antCluster intro, `node__start`/`Cluster__proposer`'s antCluster patterns gain a trailing `-` (the other sites end
  in a name that already absorbs the tail).
- **Decision.** The Antithesis lead (forward-destination route, steps 2-3, approved). No axiom, no top-level premise.

## 2026-11-26 — antithesis parity B1: raft's read-mint law for the harness (rawNode_read_mint) (#33)
- **Law (lead-approved, corrected statement).** RawNodeStartSpec.lean `rawNode_read_mint (γ N U c E) (HE : ↑N ⊆ E) :
  ⊢ isCluster γ N -∗ ownReadCtxs γ U -∗ ⌜c ∉ U⌝ ={E}=∗ ownReadCtxs γ (insert c U) ∗ rdFresh γ.raftNames c ∗
  readAu γ.raftNames (fun _ => True)`: a client holding the read contexts' authority mints an unused context's
  fresh token and raft's trivial read update, for its own `RawNode.ReadIndex` (the antithesis driver's `node.readIndex`).
  ClusterAllocRun `cluster_alloc_run` (and the private `cluster_alloc_normBoot`) also return `ownReadCtxs γ ∅` (was
  dropped); RunClusterAlloc `antRaft_alloc` returns it (`RunCluster` names it `HU`, unused until the reader's
  `readerOwn` carries it).
- **Why not the requested general form** (`ctxAu γ N Q` premise, `readAu (qrOf Q)`): unsound. `RawNode.ReadIndex`
  accepts the fresh token with ANY read update `Qr`, so a deposit of `c` need not be at `qrOf Q`; yet the adapter's
  `readStateOk_ctx` would give `□ Q` of a read state of `c` to whoever holds `isReadCtx c Q`. Also the adapter's
  invariant required every key of its fresh-token map `RF` to be deposited already (`rdKeys`: `readReq`; `rdFreshOk`:
  `isRead … (qrOf Q)`), which a token handed out before the deposit breaks.
- **Invariant change (InvApi, untrusted).** `apiInvBody` gains `RL : GMap (List w8) GName` and `rdLent γ RL :=
  [∗map] c ↦ γq ∈ RL, c ↪[γ.ctxs]□ (γq, []) ∗ savedPredOwn γq (DFrac.own 1) (fun _ => True)`; `rdKeys γ RF RL` per
  key `readKey γ c ∨ (⌜(RL !! c).isSome⌝ ∗ ∃ γq, c ↪[γ.ctxs]□ (γq, []))`, `rdFreshOk γ RF RL` per key
  `readDep γ c ∨ ⌜(RL !! c).isSome⌝`. A lent context's `ctxs` name has its saved predicate owned whole by the
  invariant, so no `isReadCtx` of it exists (`rdLent_ctx_absurd`: `own 1 • discard` invalid). `api_read_ensure` and
  `readStateOk_ctx_impl` (via the new `api_readReq_ctx`) dismiss the lent case by it; `api_readReq_dep` now returns
  only `readKey` (a lent context's from the request itself at `l0 = []`). New: `api_readAu_true` (raft's trivial read
  update from the adapter's invariant alone), `api_read_lend` (the law's body). Public node-API statements unchanged.
- **Decision.** The Antithesis lead (2026-11-26). No axiom, no top-level premise.

## 2026-11-26 — antithesis parity B1: RawNode.HasReady's false arm without read states (#33)
- **Spec (lead-approved, post-only; PIdle unchanged).** RawNodeAbsSpecs.lean `RawNode.HasReady.absSpec`'s false arm:
  `⌜(∀ md, sc = some md → PIdle rs r.p ∧ ip = r.p.log.length) ∧ r.p.rd.states = []⌝` (was the first conjunct only).
  RawNodeApi.lean `RawNode.HasReady.apiSpec`: `⌜b = false → PIdle rs r.p ∧ ip = r.p.log.length ∧ r.p.rd.states = []⌝`.
- **Defect.** Go's `HasReady` is true whenever raft holds read states (`rawnode.go`'s `len(r.readStates) != 0`); the
  specs did not say so, and the antithesis drain's exit needs `QuietIn.noReady`'s `r₁.p.rd.states = []`.
- **Evidence/Proof.** RawNode__HasReadyAbs's false case already derives `Hrd0 : s.rd.states = []` (the read states'
  slice length 0); passed to the post. RawNodeApiLinked's `apiSpec_of_abs` threads it; RawNodeSpecOfAbs unchanged
  (drops the pure fact). Also: ApiVocab's `isRaftMsg` comment (MsgTimeoutNow clause: read by the receiver as
  `isAcked_term_le`), and Protocol/RnMode.lean's doc reference to `raft_antithesis_robust_msgs`. Part copies.
- **Decision.** The Antithesis lead (2026-11-26). No axiom, no top-level premise.

## 2026-11-26 — antithesis parity B1, group D: RsView ties raft's durable term to the disk's; nodeOwn_acked proved (#33)
- **Statement (HarnessRun, lead-approved).** `RsView rs v` gains its last conjunct `rs.dur.term = v.dur.term`: raft's
  durable ghost's term (`nodeRaft`'s `ownDurGhost γ id rs.dur`) is the disk's. It holds across a `Ready`: raft's post
  moves `rs.dur` to `readyDurable rs.dur (phsNext rs.phs h) L es`, whose term is `(phsNext rs.phs h).Term'`, the new
  `rs.phs`'s term, which `RsView`'s first conjunct makes the disk's; every input keeps `rs.dur` (`rsView_noteInput`);
  `node.start` has `rs.dur = downDur R`, whose term is the fresh disk's (`1` bootstrapped, else `0`).
- **Retired hypothesis.** `nodeOwn_acked.law` (HarnessStep) is now the theorem `nodeOwn_acked` (`isAcked_term_le` on
  `nodeRaft`'s durable ghost, RsView's new conjunct); `node.step.wp_proof` no longer takes it.
- **Mechanical.** node__start (the conjunct at the start), DrainB1Loop (rsView_role/drain_exit's role projection
  `.2.2.2.2.2.2` → `.2.2.2.2.2.2.1`, the new conjunct kept at `{v with r := r₁, qs := []}`).
- **Decision.** The Antithesis lead (2026-11-26). No axiom, no top-level premise.

## 2026-11-26 — antithesis parity B1: RawNode.Ready's messages typed at transfer off (#33)
- **Spec (lead-approved).** RawNodeAbsSpecs.lean `RawNode.Ready.form`'s `%Hout` gains, after the `XReadyOk` clause,
  `(md.transfer = false → ∀ q ∈ ms, (absMsgOf q.st).isSome)` (the drain's send side: a protocol message for `netMsg`).
- **Evidence/Proof.** `RawNode.readyWithoutAccept.spec` already states it (its scope conjunct's last clause, from
  `XfOk`'s typed-until-a-transfer-request clause); RawNode__ReadyAbs passes it. Part copies.
- **Not added (needs a Step premise; reported to the lead):** zero Index/LogTerm/Commit/Reject of a handed-out transfer
  message. A follower forwards a stepped `MsgTransferLeader` with only `To` changed (stepFollower), and raft's Step
  premise `NetMsgOk` constrains a stepped `MsgTransferLeader` only in its entries and context.
- **Decision.** The Antithesis lead (2026-11-26). No axiom, no top-level premise.

## 2026-11-26 — antithesis parity B1, group D: the reader mints raft's read resources; node.readIndex proved (#33)
- **Statements (HarnessRun, lead-approved plumbing for `rawNode_read_mint`).** `readerOwn γ k` gains raft's contexts
  `ownReadCtxs γ.raft S_k` (the same set `"r1" … "r(k-1)"` as the harness's) and `∃ N, isCluster γ.raft N`;
  `readOk γ ctx` gains `rdFresh γ.raft.raftNames ctx ∗ readAu γ.raft.raftNames (fun _ => True) ∗ ⧗ 1`. The receipt
  (beyond the approved list; reported to the lead): `node.readIndex`'s `readreq` report weighs 2 and only `emit`'s
  resolution precedes it, so the reader passes one receipt (its `deliver` resolution's). The read credit is
  `node.readIndex`'s own (`rdMinter`, the receipt of `ReadIndex`'s resolution).
- **HarnessReport (group D's lemma, only caller node.readIndex).** `report_updG`/`report_auG`: `hstep` also takes the
  run's relation `AntRun` (what `runInMask` takes, for `antSim_readreq_in`'s `InMask`); the continuation also gets
  `raftFactsOwn γ.raft.raftNames G` (persistent; `ReadIndex`'s `isCommitted γ G.committed`, `L0 := G.committed`, the
  committed log whose length the view records as the read's floor).
- **Proofs.** Cluster__reader (`rawNode_read_mint` per context, freshness `rctx_fresh`), RunCluster (`HU` and
  `isCluster` at `antRaftN` into `readerOwn γ 1`), node__readIndex (NEW: `readreq` by `report_updG` +
  `antSim_readreq_in` at `mskB1`, `RawNode.ReadIndex`, `view_input` at `.readIndex ctx`, `Reach.input`, `input "read"`).
- **Open (for the drain's `read` report).** `ReadIndex`'s `∃ Lc, ⌜G.committed <+: Lc⌝ ∗ readReq γ ctx Lc` is dropped:
  nothing in `nodeOwn`/the invariant keeps it for the view's read `(ctx, G.committed.length)`.
- **Decision.** The Antithesis lead (2026-11-26). No axiom, no top-level premise.

## 2026-11-27 — antithesis parity B1: transfer messages' zero numbers through raft (#33)
- **Spec (lead-approved; coordinator OK for the shared lines).** ApiVocab `SentMsgShape`: its third clause (the unstamped
  types' term) becomes a pair, `((Type' = MsgProp ∨ Type' = MsgReadIndex → Term' = 0) ∧ (Type' = MsgTimeoutNow ∨
  Type' = MsgTransferLeader → st.msg.Index' = W64 0 ∧ st.msg.LogTerm' = W64 0 ∧ st.msg.Commit' = W64 0 ∧
  st.msg.Reject' = false))`: positions kept, and no etcdserver file reads that clause (they read the 4th, 6th-8th),
  so no etcdserver change (also RaftNoAx's own ApiVocab). NetMsgOk's transfer clause and raft.Step's `RestMsgOk` += the
  same four facts of a `MsgTransferLeader`. stepFollower.spec's transfer premise (and TracedUntracedStep's restatement)
  += them; raft.send.spec's transfer case += them of `m`. RawNodeAbsSpecs `RawNode.Ready.form`'s `%Hout` += `∀ q ∈ ms,
  ∀ x, xmsgOf q.st = some x → q.st.msg.Index' = W64 0 ∧ q.st.msg.LogTerm' = W64 0 ∧ q.st.msg.Commit' = W64 0 ∧
  q.st.msg.Reject' = false`. InvNodeChan `netP_local` takes them of a local `MsgTransferLeader` (its four callers: literals or by type).
- **Defect.** The Go report of a transfer message carries Index/LogTerm/Commit/Reject and the Antithesis binding expects
  zeros; raft did not say so. Real traffic has them: raft builds `MsgTimeoutNow` and the local `MsgTransferLeader` with
  only type, ends (and term), and every `MsgTransferLeader` on the wire is a forward of a local one (a follower changes
  only `To`, `send` stamps `Term`). So the forward needs it of the stepped message: Step's premise (`NetMsgOk`/
  `RestMsgOk`), which the node API gets from the sender's `SentMsgShape` (`NetMsgOk.of_shape`) and RawNode callers
  from their transport (the antithesis harness: `XNetFacts`).
- **Proof.** ApiVocab (`SentMsgShape.ok`), NetMsgOk.of_shape, raft__send (transfer case `Hzf`; `sent_tac`'s new arm), sendTimeoutNow (literals), stepFollower
  (the forward passes `Hzf`), raft__Step / MsgRest (`wp_Step_MsgTransferLeader` takes them, passes them to
  stepFollower), RawNode__TransferLeader(Abs) (literals), RawNode__ReadyAbs (`xmsgOf_zero`), InvNodeChan and node__
  ReportUnreachable/TransferLeadership/ForgetLeader/ReportSnapshot; harness DrainB1Send (`xnetFacts_of_ready`'s
  NetMsgOk transfer arm from its `XZero`; `hz.1`). Part copies.
- **Trust.** No axiom statement or TopLevel file names SentMsgShape or its direct users (lead's check): an untrusted
  vocabulary strengthening. No axiom, no top-level premise.

## 2026-11-27 — antithesis parity B1, group D: nodeOwn keeps each pending read's raft request (#33)
- **Statement (HarnessRun, lead-approved 2026-11-27).** `readsOwn γ v := [∗list] p ∈ v.reads, ∃ Lc, readReq
  γ.raft.raftNames p.1 Lc ∗ ⌜p.2 ≤ Lc.length⌝` (persistent), a conjunct of `nodeOwn`'s started part after `csPts`;
  DrainB1Loop's `loopRest` carries it too (same place). The drain's `read` report reads a read's floor bound from it.
- **Proofs.** node__readIndex: `nodeOwn_read_open` (replaces `nodeOwn_reads_open`), `bigSepL_readsTrunc`, `readsOwn_ask`; `readView` renamed `readreqView` (DrainSteps has a `readView`; the Link imports both);
  `ReadIndex`'s `readReq γ ctx Lc` (with `G.committed <+: Lc`) kept for the new view read. node__start: no read at the
  start (`FreshView`'s `reads = []`). HarnessInput/HarnessStep/DrainB1Loop: mechanical (the conjunct threaded).
- **Recorded.** The lead's approval of `readOk`'s `⧗ 1` (the `readreq` report's second receipt; 74fd3d1d11's entry).
- **Decision.** The Antithesis lead (2026-11-27). No axiom, no top-level premise.

## 2026-11-27 — antithesis parity B1: the read requests' numbers with reads on (#33)
- **Defect.** `AntSim.readyMsgNums` asks `ReadNums (2 ^ 61) v.ps` (deferred reads' entries, a leader's queued reads'
  index and entries) and, for a `MsgReadIndex` cause, its `MsgNums`; with reads on no invariant had them (only
  `readNums_noReads`/`causeNums_noReads`, reads off).
- **Why not `NodeFacts += ReadNums (2 ^ 61) v.ps` (the first proposal).** Quiet steps carry no number facts: a leader
  with no entry of its term committed defers a received `MsgReadIndex` (`ReadIdxEnd` arm 1: `rd.pend` grows, nothing
  sent, `Quiet.noReady`), and `nodeOk_quiet`/the law `antSim_quiet_in` have only `m ∈ net` and its `MsgMask`, no
  number; and a queued read's index is the commit of the moment, which no `Sim` fact bounds (`StateNums` is the
  harness's).
- **Statement (Sim/Rel, lead-approved 2026-11-27).** `MsgNums`/`EntNums` moved from MsgBounds to Rel. `MsgMask` +=
  `(m.ty = .readIndex → MsgNums (2 ^ 61) m)` (a local request, `readMsg`, has no numbers; a follower forwards one
  with its numbers). `NodeFacts` += `ReadOk v.ps`, `ReadOk s := (∀ p ∈ s.rd.pend, EntNums (2 ^ 61) p.2) ∧ (s.role =
  .leader → ∀ r ∈ s.rd.ro.pending, uint.Z r.index ≤ uint.Z s.commit ∧ EntNums (2 ^ 61) r.ents)`. Untracked Sim
  vocabulary (MShape += the same `MsgReadIndex` clause). ViewNormal and NetFacts unchanged.
- **Proofs.** Sim/ReadNums.lean (new): `commit_reachP`/`commit_reach` (commits only grow), `readOk_*`/`readOk_reach`
  (as `readSrc_*`), `readNums_reach` (`ReadNums (2 ^ 61) v.ps` from `ReadOk` and the reached state's `StateNums`),
  `causeReadNums`; DrainB1ReadNums.lean (new): `causeNums_reach` (reads on or off). MsgShape (`outShape_readIdx`'s
  forward arm), Quiet, Ready (`afterOk_of`), Init; DrainB1Send's `pend_shape` (mechanical `-`).
- **Decision.** The Antithesis lead (2026-11-27). No axiom, no top-level premise.

## 2026-11-27 — antithesis parity B1: a forwarded MsgTransferLeader's sender is a server (#33)
- **Defect.** `node.drain` needs, of a `Ready`'s forwarded `MsgTransferLeader`, `∃ i, x.src = nodeId i`
  (`DrainMsgOkB1`); raft tracked nothing of a forward's `From`. A forward is only of an unstamped request
  (`stepFollower`'s premise; a stamped one reaches only its term's leader, `#Hxfer`): its `From` is
  `RawNode.TransferLeader`'s target or a stepped request's `From`; `send` puts the node's id for an unset `From`.
- **Statement (raft, lead-approved 2026-11-27, design R2).** `NGhost.xsrc : GMap w64 Unit` (pure ghost, no witness, only
  grows): the forwarded requests' senders. `raft.Step`'s transfer arm records `m.From'` (at a follower or a leader)
  with `xw`'s record (`ownRaftPhysC_xsrc_record`, `ownStepGhost_set_xsrc`); `%Hxwframe`'s ghost equation names
  `xsrc` and a 5th clause (`f ∈ s'.gh.xsrc → f ∈ s.gh.xsrc ∨ (MsgTransferLeader ∧ f = m.From')`); `SendOk`'s transfer
  arm and `stepFollower`'s transfer premise take the record. **`XQOk`** (not `XfOk`, the lead's approved deviation:
  `send` stamps `From := id` for `From = 0`) += `MsgTransferLeader → From = id ∨ (xsrc !! From).isSome`. Scope only:
  `XScopeOk` += `∀ f, (xsrc !! f).isSome → (γ.reAcks !! f).isSome`; `RawNode.Step.form`'s scope premise +=
  `MsgTransferLeader → (γ.reAcks !! From).isSome`; `RawNode.TransferLeader.form` += `∀ md, S md → (γ.reAcks !!
  to).isSome`; `XReadyOk` += `x.ty = .transferLeader → x.src = id ∨ (γ.reAcks !! x.src).isSome`. `raft.Step.spec`
  takes no new premise; the old `RawNode.Step.spec`/`RawNode.TransferLeader.spec`, the node API (`node.Step`,
  `stepIn`, `isRaftMsg`) unchanged: no obligation on etcdserver or the kv drivers.
- **Statement (harness, lead-approved).** `antCluster`'s names conjunct and `antRaft_alloc`'s post += `∀ j : Fin γ.R.N,
  (γ.raft.raftNames.reAcks !! nodeId j).isSome` (from `ClusterAllocRun`'s `domSet reAcks = listToSet ids`).
- **Proofs.** node.step and node.transferLeader discharge the scope premises (XNetFacts' server sender; the
  spec's server target). The drain closes `DrainMsgOkB1`'s transfer clause from `XReadyOk` and `antCluster`.
## 2026-11-27 — antithesis parity B1: the `read` and `apply` reports' receipts are the callee's (#33)
- **Defect.** `node.reads.spec` and `node.applyCommitted.spec` took `reports γ.strm (…) Q` for all their reports up
  front, so the caller had to hold `⧗ 2` per read state and `⧗ (|ce| + 2)` for the `apply` report before the call;
  `node.drain`'s iteration end (`tailE`) has a bounded number of steps before each call and no other receipts
  (`drainMidB1` carries none), so `drainAdvanceB1.stmt` was unprovable for an unbounded number of read states or
  committed entries. (S4 reported `apply` inline, with `entriesOf`'s `⧗ ce.length`.)
- **Statement (Spec, lead-approved 2026-11-27; edits of the one spec each).** `node.reads.spec`'s pre:
  `reports γ.strm ((if rss = [] then [] else o.toList).map (atNode nm)) (readsAfter γ.strm nm rss Q)`, with
  `readsAfter γr nm [] Q = Q`, `readsAfter γr nm (r :: rs) Q = ⧗ 2 -∗ reports γr [atNode nm (readEvM r)]
  (readsAfter γr nm rs Q)` (each iteration's `reportCause` and `emit` steps supply them). `node.applyCommitted.spec`'s
  pre: `reports γ.strm ((if es = [] then [] else o.toList).map (atNode nm)) (if es = [] then Q else ⧗ (es.length + 2)
  -∗ reports γ.strm [atNode nm (applyEvM by_ es)] Q)` (`GetIndex`, `entries` and its `⧗ es.length`). Posts unchanged.
- **Proofs.** node__reads (`readsLeft` over `readsAfter`, `wp_take_receipt` at `reportCause` and `emit`),
  node__applyCommitted (`wp_take_receipt` at `GetIndex` and `entries`). Callers: only the drain (not yet linked).
- **Decision.** The Antithesis lead (2026-11-27). No axiom, no top-level premise.

## 2026-11-27 — antithesis parity B1: a read state's index within `2 ^ 61` (#33)
- **Defect.** The drain's `read` report needs `(evRead id ctx i).NumsOk` (`uint.Z i < 2 ^ 61`; also `readEvM`'s
  `sint.Z` against `evRead`'s `uint.Z`), and no invariant bounded a `Ready`'s read states: a follower's takes its index
  from a received `MsgReadIndexResp`, on which nothing bounded the numbers, and the view's own read states were in no
  fact (always `[]` in practice: `accepted` clears them, `Quiet.noReady` has none, the boot state none).
- **Why not `MsgMask += (m.ty = .readIndexResp → MsgNums (2 ^ 61) m)` (the first proposal).** `MsgMask` is also
  `NodeFacts`' clause of the pending messages, which the `Ready` step sets from `MShape`, without numbers: an answer's
  index is a queued request's, at most the leader's commit, bounded only by the drain's `StateNums`.
- **Statement (Sim/Rel, lead-approved 2026-11-27).** `NetOk`'s last conjunct `∀ m ∈ net, m.ty = .readIndexResp →
  MsgNums (2 ^ 61) m` (net grows only by `send`: `send_rel`/`antSim_send_in` and `DrainSteps.sendHstep` take
  `q.ty = .readIndexResp → MsgNums (2 ^ 61) q`, which the drain's send loop reads off `DrainMsgOkB1`). `NodeFacts`'
  last conjunct `ReadOk v.ps ∧ v.ps.rd.states = []` (the strong form held at every step: Init, `Quiet.noReady`'s
  premise, `drainOf`/`afterReady`'s `accepted`); `NodeFacts.states0`.
- **Fallout.** Send.lean/Scope.lean (`PreVoterOk`'s position), Init (`NetOk`'s seven conjuncts, the boot state's
  `rd`), Quiet (`nodeOk_quiet`'s two arms), Ready (`afterOk_of`), DrainSteps (`sendHstep`), DrainB1SendWp (the premise).
- **Decision.** The Antithesis lead (2026-11-27). No axiom, no top-level premise.

## 2026-11-27 — antithesis parity B1: `RawNode.Advance`'s end with no snapshot applied, its premise over the inputs (#33)
- **Spec.** `RawNode.Advance.form` (`Proof/go_etcd_io/raft/v3/RawNodeAbsSpecs.lean`), the scoped post's
  `AdvanceEndR`; through it `RawNode.Advance.absSpec` and `RawNode.Advance.apiSpec` (`RawNodeApi`).
- **Defect.** The drain's advance phase (`drainAdvanceB1.stmt`) steps the Sim with `AdvanceNoSnap` (`AdvanceEndR`
  whose storage acknowledgement applies no snapshot, the B1 mode has snapshots off), and the post gave only
  `AdvanceEndR`, whose `AckEndR` has the snapshot arm: nothing excluded it. And the post's premise,
  `NoUndecConfIn dec r'.full r.cidx (uint.nat r'.applied)`, was over the call's output `r'`, which no `rawNode` law
  relates to the inputs: the caller could not discharge it.
- **Statement (lead-approved 2026-11-27).** The inner `AdvanceEndR Adm dec rs.k id r qs r'` becomes
  `AdvanceEndR Adm dec rs.k id r qs r' ∧ (md.snapshots = false → AdvanceEndRNoSnap Adm dec rs.k id r qs r')`
  (`Protocol/InputEnd.lean`'s `AdvanceEndRNoSnap`, `AckEndR`'s first two arms); its premise
  `NoUndecConfIn dec r'.full r.cidx (uint.nat r'.applied)` becomes `NoUndecConfIn dec r.full r.cidx
  rs.delivered.length` (over the inputs).
- **Proof.** `RawNode__AdvanceAbs.lean`: the proof only ever ended with `AckEndR`'s second arm (`StepR.advance`), so the
  loop invariant (`Hae1`) and `advStep_pure` carry `AdvanceEndRNoSnap` in place of `AdvanceEndR`, and the post gives
  both (`AdvanceEndRNoSnap.advanceEndR`). The premise: at the end `uint.nat r'.applied = rs.delivered.length`, and
  both logs (start and end, base `0` with snapshots off) start with `rs.delivered` (`ownStepGhost_cmt_ents` against
  the persistent `isCommitted γ rs.delivered`, the log long enough by `ownRaftLog_committed`; helpers
  `ownRaftPhysC_commitLe`, `AdvAbs.take_eq_of_ents`, `AdvAbs.noUndec_of_take`, `AdvAbs.take_append_congr`), so the
  two full logs agree on their first `rs.delivered.length` entries. No hypothesis added. No other consumer used the
  post's conjunct (it was not yet applied).
- **Decision.** The Antithesis lead (2026-11-27). No axiom, no top-level premise.
## 2026-11-28 — antithesis parity B2: `DrainB2` excludes split writes until B2.5 (#33)
- **Spec.** `DrainB2` (`Proof/.../examples/raft/antithesis/HarnessDur.lean`), the drain specs' off-bits premise.
- **Defect.** Its last conjunct allowed `Split ∈ {0, 1}`, but B2's drain proof covers only non-split writes (split writes
  are staged to B2.5), and nothing else pins the cluster's scope to `b2Scope` (`InScope b2Scope` alone gives `Split = 0`).
- **Statement (lead-approved 2026-11-28, option (a)).** The conjunct becomes `mode.Split' = W64 0` until B2.5.
  `drainB2_of_inScope.law` stays true at `b2Scope` (`b2Scope.Split' = false`, so `InScope` gives `Split = 0`).
- **Decision.** The Antithesis lead (2026-11-28). No axiom, no top-level premise.
## 2026-11-28 — antithesis parity B2: the drain's dead arms keep `by`; `drainPreB2`'s Sim facts given `XPendOk` (#33)
- **Specs.** `node.parallel.spec` (`Spec/.../examples/raft/antithesis/node__parallel.lean`), `drainSyncB2.stmt`
  (`DrainB2Sync.lean`), `drainAdvanceB2.stmt` and `drainDeadB2` (`DrainB2Tail.lean`), `drainPreB2` (`DrainB2Phases.lean`).
- **Defects.** (1) The dead arms (`nodeOwnB2HD … .drained none true`) said nothing of the view's `byE`, so
  `node.drain.specB2`'s post `v'.byE = v.byE` was unprovable when the node dies in a drain. (2) `drainPreB2`'s pure part
  asked for `ReadyOutP` (whose transfer messages are `XPendOk`: a server destination) and `DrainMsgOkB1` before the
  write, where only raft's certificates (`Henter` at the write, `Hlead` for a leader) give `XPendOk` (a follower forwards
  `MsgTransferLeader` to its lead hint).
- **Statement (lead-approved 2026-11-28).** (1) Each dead arm is `nodeOwnB2HD … .drained none true ∗ ⌜v₁.byE = I.v.byE⌝`
  (`v'` in `drainAdvanceB2.stmt`); `drainDeadB2`'s pure conjunct gains `v.byE = I.v.byE`. (2) `drainPreB2`'s pure part:
  `((∀ x ∈ I.ms.filterMap (fun q => xmsgOf q.st), XPendOk γ.R.N (nodeId j) I.r.p x) → ReadyOutP … ∧ ∀ q ∈ I.ms,
  DrainMsgOkB1 …) ∧ I.r.full = I.r.p.log ∧ I.OkB2 …`; `node.parallel`'s proof discharges the premise from `Hlead`
  (`xPend_of_msgs`). (3) `node.drain.wp_proofB2` takes the batching case as `node.drain.batchB2.stmt`
  (`DrainB2Enter.lean`: `node.drain.specB2` at `Async' = false`, `Batch' = true`).
- **Decision.** The Antithesis lead (2026-11-28). No axiom, no top-level premise.
## 2026-11-28 — antithesis parity B2: `antClusterB2` untraced and data-free; `DrainB2` without async scope; kill-aware `reads`/`applyCommitted` (#33)
- **Specs.** `antClusterB2` (`HarnessDur.lean`), `DrainB2` (`HarnessDur.lean`), new `node.reads.specB2` and
  `node.applyCommitted.specB2` (staged beside B1's specs).
- **Defects.** (1) `antClusterB2` did not fix raft's `reTrace`/`maxData` names, so the drain's `Ready` entries and
  messages could not be read `maxData`-free (B1's `antCluster` fixes them). (2) `node.drainAsync.spec` was not
  vacuous under B2's staged scope: `DrainB2` said nothing of `scope.Async'`, and `γ.scope` is not fixed to `b2Scope`.
  (3) B1's `reads`/`applyCommitted` specs record every report (`emitOk`); under B2 each `reportCause`/`emit` may kill.
- **Statement (lead-approved 2026-11-28).** (1) `antClusterB2`'s pure conjunct gains `γ.raft.raftNames.reTrace = none ∧
  γ.raft.raftNames.maxData = none` (7a3fe3c5d5); the B2 `RunCluster` proof must establish it at allocation, as B1's
  does. (2) `DrainB2 … := … ∧ mode.Split' = W64 0 ∧ scope.Async' = false` (STAGED: B2.5 drops the conjunct);
  `node.drainAsync.wp_proof` is then vacuous (`InScope`'s `m.Async' = true → s.Async' = true`), and
  `drainB2_of_inScope` (`InScope b2Scope m → DrainB2 b2Scope m`) is proved. (3) `reads`/`applyCommitted` specB2 in
  the pattern of the guarded `emit`/`announce`/`reportCause` specB2: a kill possible at each `reportCause`/`emit`, each
  report's update asked for (and its continuation given back) only when that step's `.1`.
- **Decision.** The Antithesis lead (zeldovich-proving-3, track b2), 2026-11-28. No axiom, no top-level premise.
## 2026-11-23: rpc protocols of a listener's addresses (`rpcLisP`); `Server.Accept.spec` on a wildcard listener; `rpcAccepted` with a cut handshake answer; `ansPend` knows the answer was written (net/rpc model, server over HTTP)

- **Specs.** `Net/Proof/net/rpc/Proto.lean` (`rpcLisP`), `Net/Spec/net/rpc/Server__Accept.lean`,
  `Net/Proof/net/rpc/ServerDefs.lean` (`rpcAccepted`, `srvSendInv`, `ansPend`), new
  `Net/Spec/net/rpc/Server__ServeHTTP.lean` over `Net/Proof/net/http/ServerDefs.lean` (`reqHead`, `hijackOk`).
- **Defects.** (1) The rpc protocols are per address (`reqProto W a`), and `lis_set_proto` sets one pair for
  every address a wildcard listener takes, so `rpcAddr` of those addresses could not be made (kaashoek's
  `RpcHttpHyps.lean`, dsv-swiftpaxos, "Design findings"); `Server.Accept.spec` took a listener at a valid
  address only (`netLisAt`), while craq, epaxos and gryff listen at `":7001"`. (2) `rpcAccepted` asked for the
  handshake's answer written whole, but `Server.ServeHTTP` writes it with one `Conn.Write` whose error it does
  not look at: a write cut by a failure leaves a strict prefix, and `ServeHTTP`'s spec was unprovable.
- **Evidence.** (1) by construction (`lisProto la P Q`'s one `P`). (2) the net model's D2 (a write's steps, a
  `sys` failure after some of them); Go's `server.go` ignores the error the same way.
- **Change.** (1) `lisProtoD la P Q` (`GooseLang/Ext/Net/Proto.lean`: per-address protocols, `lis_set_protoD`,
  `lisProtoD_addr`, `listen_lisD_au`; `accept_addrs_shared_au`, the shared listener's `Accept` updates from each
  address's `addrProto`); `rpcLisP W la hs hsAns := lisProtoD la (reqProto W) (respProto W) ∗ inv regN' (regInv W)
  ∗ ⌜every valid address la takes has the handshake hs/hsAns⌝`, laws `rpcLisP_addr` (each such address's
  `rpcAddrP`), `rpcLisP_addrOk`, `rpcLisP_lis` (the right to listen: `Listen.spec`'s update, in place of
  kaashoek's `∃ P Q, lisProto la P Q`, which per-address protocols do not give), `rpcLisP_ok`, `rpcLisP_set`
  (premises: `listenOk la` and the world's handshake at those addresses; kaashoek's has none, which with the
  handshake in the world is false). `Server.Accept.spec` over `netLisOn l la` and `□ ∀ a, ⌜addrOk a ∧ lisAccepts
  la a⌝ → rpcAddr W a ∗ srvServes γs C W a` (a connection served at the address it was dialed to: `isRpcConn W a`,
  not one protocol for the listener); the exact-address shape is `Server.Accept.specAddr`, derived
  (`AcceptAddr.lean`, `Server.Accept.wp_addr`). (2) `rpcAccepted`: `∃ w, ⌜w <+: W.hsAns a⌝ ∗ sendTok … w ∗ …`;
  `srvSendInv` allows, before the first answer, any prefix of the handshake's answer; `ansPend` holds `sentLb cn
  true (W.hsAns a)` (`hsAns_of_read`: a reader past the dialer's handshake knows the whole answer was written,
  `reqProto`), so `sendResponse` writes the first answer after the whole handshake answer
  (`sendTok_sentLb_prefix`). Every earlier result unchanged in statement but `Accept`'s; all proved.
- **Decision.** Applied (branch `models-rpc-http`). `Server.ServeHTTP.spec`: on a `CONNECT` request whose head is
  `W.hs a` (not empty), with `hijackOk` of the response (the right to `Hijack()`, stated as its weakest
  precondition: the acceptor's end, the head read exactly, nothing written, its fresh token; what net/http's
  `conn.serve` will give a handler), it writes `connectAns` and serves the connection; proved and linked. The 405
  path is outside the spec (net/http's server gives the handler only rpc dialers' `CONNECT`s).

## 2026-11-24: `mvcc.hashStorageOk` carries `hashMu`'s guard over the stored hashes (sortslice, claim #18)

- **Spec.** `mvcc.hashStorageOk h` (`Proof/.../storage/mvcc/HashDefs.lean`), the persistent premise of
  `hashStorage.Store.spec` and post of `NewHashStorage.spec`: besides the logger, now
  `sync.isRWMutexGuard h.hashMu (mvcc.hashesR h)`, where `hashesR h q` is the `hashes` field at `q`, the
  slice's elements and capacity at `q`, and at most `hashStorageMaxSize` (10) elements.
- **Defect.** `Store`'s spec (an axiom until now) stated no ownership of `hashes`: it could not be proved
  (it appends and sorts in place under `hashMu`), only assumed.
- **Evidence.** `NewHashStorage` (the one producer; `NewStore` passes its result on, `InvStore` keeps it
  persistently, `CommitApi` uses it abstractly) is re-proved: it allocates the struct, makes the lock over
  the empty slice (`sync.init_RWMutex`, the reader slots dropped: nothing verified reads `hashes` under the
  read lock), and returns the guard. `Store` is proved over it (fork `a336e97f9`'s `slices.SortFunc`).
  No caller re-proved: the predicate is used only through its name.
- **Proposed change.** As above (the approved exception: a persistent ownership premise every caller
  discharges). `Hashes`/`HashByRev`, when verified, will need the reader slots `NewHashStorage` drops
  (`SpecPlan`'s `hashStorageFresh`).
- **Decision.** Applied (branch `prove-ps2-sortslice/2026-11-23`).
## 2026-11-24: phase 7 S2's interface switch (branch `s2-switch`; option (A); seven entries)

The switch the user asked for ("do S2's interface switch now, with the unproved parts as axioms, so
etcd-dist can proceed without waiting for the S2 proofs"), as designed and adversarially reviewed
(`notes/axiom-review/s2-interface.md`). Statements of every closed theorem unchanged (`git diff
origin/lean -- '*TopLevelRobustness.lean' '*TopLevelDefs.lean' 'Net/Statement/*'` empty).

### 1. `isGrpcRpcMd` redefined over `grpcSvcAt` and `grpcReach` (a definition that stays)

- **Spec.** `isGrpcRpcMd addr name Spec := ∃ a₀ (_ : HasExt netExt) π σ, grpcReach addr a₀ ∗ grpcSvcAt a₀
  name Req.wire Rep.wire Spec` (`Proof/google_golang_org/grpc/InvGrpc.lean`), with `grpcReach a a₀ := ⌜a = a₀⌝ ∨
  □ ∀ γ, grpcAddrIs a₀ γ -∗ grpcAddrIs a γ`; until then `∃ γ, grpcAddrIs addr γ ∗ isGrpcRpcAt γ name Spec`
  (`isGrpcRpcAt`: a WP of the server's handler at the holder's heap, deleted). `isGrpcRpc`, `isGrpcRpcs`,
  `isGrpcRpcsMd` keep their text; `isGrpcRpcMd_mono`/`_mono_upd` (through `grpcSvcAt_mono_upd`),
  `isGrpcRpc_mono_with` (`InvLeaseGrant.lean`) and `isGrpcRpcMd_forwards` (`cluster3/Defs.lean`, by
  composing the bridge's wand with `grpcReach`) reproved, statements unchanged. `InvGrpc.lean` is split:
  `InvGrpcBase.lean` (everything up to the run contracts, the metadata keys) below `InvGrpcWire.lean`, the
  registrations and the client attempt above it.
- **Defect.** A registration named the server's heap, so a service table shared by two machines could not
  hold it (#24, O2).
- **Evidence.** The full build (VM); `etc/heapfree-check.py` roots `grpcSvcAt`, `grpcAddrAt`, `grpcCliPI`,
  `grpcSrvPI`, `ProtoMsg.wire`.
- **Decision.** Applied (the user's request, 2026-11-24).

### 2. `ProtoMsg` gains `tree`; `ProtoWire := ⟨ty, M, tree⟩`; `protoEncodes` (kept)

- **Spec.** `ProtoMsg.tree : M → VTree` (moved from `ProtoMsgT`, which adds no field and stays for the
  registries and `ReqSat`/`RepSat`; the thirty instances' trees moved into the base modules, `InvKVConn`,
  `InvLease`, `InvLeaseRead`, `InvAuthConn`, `InvClientAuth`, so `pbXT := { pbX with }` and
  `pbXT.toProtoMsg = pbX` stays `rfl`); `ProtoWire := ⟨ty, M, tree⟩` (it had `enc : M → List w8`);
  `ProtoMsg.wire T := ⟨T.ty, T.M, T.tree⟩`; the opaque `protoEncodes ty t bs` (`Store.lean`, no law) in
  place of `enc` in the defined protocols (O3, O7).
- **Defect.** `enc` would have needed some thirty hand-written, trusted encoders; the tree is the store's,
  already reviewed.
- **Decision.** Applied.

### 3. `grpcAddrAt`'s protocols are the opaque `grpcCliPI`/`grpcSrvPI` (S2 interface, retired as S2 proves it)

- **Spec.** Already on `lean` from `s2-vocab` (2026-11-23); now the protocols every registration rests on.
- **Defect.** With the defined `grpcCliP`/`grpcSrvP`, `Serve`'s and `Invoke`'s axioms are unsound (C1, C2,
  C2' of the review).
- **Proposed change at S2.** `grpcCliP`/`grpcSrvP` take their place once S2 proves `Invoke` and `Serve` over
  the model, with the dec-shaped run contract (the deposit claimed through grpc's `dec`, §0a correction 1)
  and a stated world premise (F2: no code but grpc's and the trusted bridges touches a grpc address's
  connections).
- **Decision.** Applied.

### 4. `Server.Serve.spec`/axiom over `grpcServeTok gs lis a Svc` and `grpcServes` (S2 interface, retired as S2 proves it)

- **Spec.** `grpc.Server.Serve.spec : ∀ gs lis a Svc, {{ grpcServeTok gs lis a Svc }} gs.Serve(lis) {{ err,
  True }}` and `axiom grpc.Server.Serve.wp_proof`; `grpcServeTok gs lis a Svc` (`InvGrpcRun.lean`): Go's
  configuration started (`grpcSrvLink`, `grpcAddrIs a γ`, `grpcSrvCfg γ c`) or being built (`grpcSrvNew`,
  `netListenerOpen lis a`), distinct names, `grpcRepliesFit`, `grpcAddrAt a Svc`, `grpcServes Svc c.ics
  c.regs c.sregs` (each entry names no stream, C3, and is met by Go's registered handler's run contract at
  the registered models). Until then a theorem over the model `Serve` and `grpcServeTok gs lis γ`.
- **Defect.** None of meaning for the single-process results; the statement is what a member of a
  distributed deployment, whose table was set by the deployment's start, can meet.
- **Evidence.** The review's attacks (`notes/axiom-review/s2-interface.md`).
- **Decision.** Applied.

### 5. `ClientConn.Invoke.wp_proof` re-reviewed under its new meaning (S2 interface, retired as S2 proves it)

- **Spec.** Text unchanged (`Spec/google_golang_org/grpc/ClientConn__Invoke.lean`, `grpcInvokerOk`); its
  `isGrpcRpcsMd` premise now means the heap-free registration of entry 1; docstring restated.
- **Decision.** Applied; ok with the opaque protocols (the review).

### 6. The single-process chain over Go's table (kept)

- **Spec.** `grpcGoSvc ics regs tys` (`InvGrpc.lean`: Go's configuration as a table, an entry per registered
  unary method `tys` gives registered models), `grpcServes_go`, `grpc.start'` (takes `netAddrLeft addr`,
  `tys` and its registry facts; sets the table in the ghost step that allocates the registry and the slot
  map), `grpcServerAt addr ics regs tys γ` (adds the address's table), `grpc.serve` (adds `tys m.name = some
  (m.Req, m.Rep)`); etcd's table `etcdTys` (`client/v3/GrpcTys.lean`, fifteen methods, `etcdTys_reg`), the
  served lemmas with methods `ms` taking `etcdTys m.name = …` for them. `netAddrFree a := addrClaim a ∗
  addrUnset a` (it had the listening token and validity only), `net.Listen`'s post gains `netAddrLeft addr`
  (the pending set, the validity, the listening token in an invariant: the net extension's `Listen` takes the
  token at its step and gives it back), `netListenerAt l a := addrClaim a ∗ netListenerOpen l a`;
  `grpcUp`/`grpcUpM`/`grpcUpOn` carry `netAddrLeft`; `etcdstart.Serve.spec`'s caller step returns `∃ Svc,
  grpcServeTok gs lis addr Svc`; `client.WEnv.none` (`client/v3/WEnvNone.lean`), the placeholder watch
  environment for a client with no member's heap.
- **Defect.** A table is fixed when its address is set, before the served lemmas choose their specs: hence
  Go's table, whose entries quantify over the specs a handler's run contract meets.
- **Decision.** Applied.

### 7. Retired: the model `Serve`'s leaves

- **Spec.** `grpc.model.acceptRun`, `acceptRunConns`, `respond`, `finishStream` (specs and axioms),
  `grpc.model.Serve` (its theorem), `grpcAccepted`, `grpcReplyTo`, `grpcConnsLink` deleted;
  `TrustedCode/google_golang_org/grpc.lean` keeps the model's code (no proof uses it).
- **Decision.** Applied.
## 2026-11-24: `monitorFileDescriptor.spec` takes `done`'s stop channel (#42)

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/etcdserver/monitorFileDescriptor.lean`: the premise gains
  `stopChan done`. Until now the spec was a names-only trust-boundary axiom whose only premises were the package
  and `zapLoggerOk lg`.
- **Defect.** The axiom said nothing about `done`. Proving the body needs it: the loop's `select` receives on
  `done`, and a receive needs the channel's protocol. This is no defect of the Go code: `Start` passes
  `s.stopping`, which the server's read view already holds as a `stopChan`.
- **Evidence.** The proof `monitorFileDescriptor.wp_proof` (`Proof/.../etcdserver/monitorFileDescriptor.lean`)
  over the body. The spec's one caller, `EtcdServer.Start.wp_proof`, discharges the premise from
  `isServerReadM`'s `srvStoppingAddr s ↦□ v.stopping ∗ stopChan v.stopping`. No other caller; no top-level
  statement changed.
- **Proposed change.** As above. `SpecPlan`'s statement already takes the channel's predicate (`stoppingCh`).
- **Decision.** Applied (branch `prove-ps2-srvgoroutines/2026-11-24`, Upamanyu's decision (b) on etcd-grove#42
  for the leaves).

## 2026-11-24: `publishV3`'s resources: `srvReadyCloser s E`, the read view, the request names' credential (#42)

- **Spec.** `EtcdServer.publishV3.spec`: the premise takes `⌜E.authOn = on⌝`, `isServerReadM on s E γr`
  and `□ (|==> idCred ρ.ids 1)`, and `srvReadyCloser s E` (the predicate gains `E`: the channel, now
  `srvReadyCh s`, the server's attributes read-only, `srvAttrsRO s`, and one `srvLeadTimeReader s ∗ E.RD`).
  `NewServer.spec`/`NewServerR.spec`'s posts and `Start.spec`'s premise name `srvReadyCloser srv E`;
  `NewServer`/`NewServerR` carve the extra slots from the stocks they dropped after the revocation's pool.
  `srvLeadCheckOk`'s `s.ctx` part gains `ctxValueFrom backgroundCtxVal ctx` (from
  `traceutil.wp_WithCancelBackground_noTrace`, whose post gains it).
- **Defect.** The axiom said nothing of what `raftRequest` needs (its reader slots, the context's facts, the
  request's model), nor of `s.attributes`. No defect of the Go code.
- **Evidence.** `EtcdServer.publishV3.wp_proof` over the body (the fork's bc2b5f4d0, `%+v` of the attributes
  formatted field by field). Every caller discharges the new premises: `Start` from `start`'s read view and
  `srvStarted`'s credential, and `NewServer`'s post; the examples pass `srvReadyCloser` through
  (`etcdstart`'s `memberBuilt`, `Restart`). No top-level statement changed.
- **Proposed change.** As above.
- **Decision.** Applied (branch `prove-ps2-publishv3/2026-11-24`, #42 items 2 and 3, approved there).
## 2026-11-23: `json.Marshal` of a membership record names its bytes (#24 J2, batch 2)

- **Spec.** `encoding.json.MarshalMember.spec` and `MarshalConfigChangeContext.spec`
  (`Spec/encoding/json/`): the post was `∃ b, sl ↦* b` (some fresh bytes, the smallest form, an axiom);
  now `sl ↦* membership.memberJson m ps cs` (resp. `membership.ccJson c ps cs`,
  `Proof/.../membership/Json.lean`), and both are theorems.
- **Defect.** None. The post is stronger (the callers, `EtcdServer.AddMember`/`UpdateMember`/`promoteMember`,
  only drop the binder `b`). #34's bootstrap needs `ctxs = json.Marshal` of each member.
- **Evidence.** Proved over the encoding/json model's `Marshal` (per-type dispatch, `marshalVia`) and
  membership's generated `JSONModelMarshal`/`jenc_*` over jsoncodec's proved encoders. Over the model as it
  was, the old axiom was **not provable**: `jsoncodec.AppendString` panicked on any string outside
  0x20..0x7e minus `" \ < > &`, and a member's name or URL may hold such bytes (the model was less defined
  than Go there, so no premise a caller could discharge would do). The model's `AppendString` now writes
  every string as Go 1.27.3's encoding/json does (approved on #24 by coordinator-E,
  issuecomment-7118306081; tested exhaustively on short strings, `TestAppendString`).
- **Proposed change.** As above.
- **Decision.** Applied (branch `prove-ps2-jsonj4/2026-11-23`).
## 2026-11-24: v3alarm.AlarmStore.restore: two write-back tokens, the alarm bucket's claim token, a non-nil schema backend (prove-ps2-v3alarm, #43)

- **Spec.** `v3alarm.AlarmStore.restore.spec` and `AlarmStore.Recover.spec` (`Spec/.../etcdserver/api/v3alarm/`), which
  were proved over `restore`'s trust-boundary axiom; and `schema.NewAlarmBackend.spec`'s post.
- **Defect.** Three resources the body needs that the statements did not hand in, found by proving `restore` over
  its body: (1) one write-back token (`backend.wbTok`), where `CreateAlarmBucket`'s deferred `Unlock` and
  `ForceCommit`'s commit each spend one; (2) no claim token of the alarm bucket, without which the idle part
  (`rbOwnIn`) says nothing of what `GetAllAlarms`' read transaction sees (a claimed bucket's readers' contents may
  lag the writer's: the claim invariant links them only for an unclaimed one); (3) nothing saying the schema
  backend's pointer `abl` is not nil, which `ForceCommit`, a value method called through the pointer, dereferences
  (Go panics on a nil `*alarmBackend`). Not a bug in Go: `NewAlarmBackend` allocates.
- **Evidence.** The proof (`Proof/.../v3alarm/AlarmStore__restore.lean`, over `schema.alarmBackend`'s
  `CreateAlarmBucket`, `GetAllAlarms`, `unsafeGetAllAlarms`, `ForceCommit` and the new backend law
  `backend.rtHeld_rbOwnIn_idle`, `Proof/.../backend/IdleRead.lean`).
- **Proposed change.** `restore.spec`/`Recover.spec` take a second `wbTok γB`, `rbClaimToks γB P (· = "alarm")`
  (handed back in the post) and `⌜abl ≠ null⌝`; `NewAlarmBackend.spec`'s post adds `⌜l ≠ null⌝` (a fresh
  allocation). The one caller of `Recover`, `SnapApplyWalk` (`applySnapshot`), takes the extra token from the new
  backend's stock (one fewer for `srvWTStock`), the claim token from the new backend's tokens (split from the auth
  buckets', which it already handed to the auth store's `Recover`), and the non-nil fact from `NewAlarmBackend`.
  No top-level statement changes (the tokens come from the backend's constructor inside the proof).
- **Decision.** Applied (branch `prove-ps2-v3alarm/2026-11-24`); `restore`'s axiom retired.
## 2026-11-24: every client operation takes `levelTok 0` (decision 1b; prove-ps2-clientrdlock, #18)

- **Spec.** The etcd client connection's resource family (`grpcConn … Ok`, `perRPCCredsOk pc Ok`,
  `grpcInvokerOk … Ok`, `cliBidiStreamIs … Ok`), `anyRes` until now, becomes `clientRes`
  (`R = levelTok 0`, `Proof/google_golang_org/grpc/InvGrpcBase.lean`); and every spec of a client operation
  that makes a call on the connection synchronously (the generated stubs `kVClient.*`, `authClient.*`,
  `leaseClient.*`, `watchClient.Watch`; the `retry*Client`s; `kv.*`, `txn.Commit`, `lessor.Grant`/`Revoke`/
  `TimeToLive`/`Leases` and their `specM`/`specG`/`specP` forms; the client's `authClient.*`; `etcdConn.Invoke*`;
  the retry interceptor's contract `etcdInterceptorOk(M)`; `isSafeRetry`, `waitRetryBackoff`, `getToken`,
  `refreshToken`; the dial, `newClient`, `New`; the keep-alive and watch stream goroutines' bodies) takes a
  level-0 thread token in its pre and gives it back in every outcome. `Client.Endpoints` and
  `perRPCCredential.GetRequestMetadata` take it too. `backoffOk` becomes `backoffOkT` in the options
  (`optionsOk`, `withBackoff`, `roundRobinQuorumBackoff`): the backoff is lent the token.
- **Defect.** The two read-locking methods were trust-boundary axioms: their `RWMutex.RLock` needs a reader
  slot, which no caller held (the retry interceptor's and grpc's per-attempt calls were persistent contracts
  with no resource). Their docstrings hedged on "at most 2^30 - 1 concurrent readers".
- **Evidence.** Both proved over their bodies (`Client__Endpoints.lean`, `perRPCCredential__GetRequestMetadata.lean`):
  `newClient` builds a level-0 pool of `epMu`'s reader slots (`clientEpPool`, in `retryClientOk`, with the
  read-only endpoints), `NewPerRPCCredentialBundle` one of `authTokenMu`'s (`credTokInv`, now a level-0 pool);
  each call borrows with its caller's `levelTok 0` and gives it back. grpc lends the token to the
  credentials (`perRPCCredsOk pc clientRes`, #24's S2 resource parameter).
- **Proposed change.** As above, approved by the user as decision 1b (2026-11-23). The callers of the client
  hold a thread token (a live thread has one token per level): a thread's proof splits `levelTok 0` off
  (`threadTok_level0`), a goroutine's fork gives it (`wp_fork_level0`). The token is the conjunct right
  after a spec's leading `isPkgInit` facts (so that `wp_start` and `wp_apply` still take those facts off
  first). `newClient`, `New` and `kubernetes.New` take `[ThreadBoundLe GF (2 ^ 30)]` (was `2 ^ 31`): the
  `epMu` pool needs `threadBound GF ≤ 2 ^ 30` (`sync.init_RWMutex_threadPoolL`); their callers have `2 ^ 28`.
  The client's exported results (`client/v3/Results.lean`: `client_put_any` ... `client_get_after_put`)
  state the token in their pre and post. (`kv.Txn` and `Client.dial` make no call that needs the token;
  their specs keep it, passed through, for uniformity.)
  The clients' lease contract `isEtcdLease` (`cache/v3/InvEtcdTxn.lean`) gives its `Grant` and `Revoke`
  the token too (`KeepAlive` forks: unchanged), so that `lessor`'s proofs meet it (`LeaseClient.lean`).
  The other client contracts likewise, on the methods that call the connection (`Get`, `Put`, `Delete`,
  a builder's `Commit`, `Do`): `isEtcdKV`, `isEtcdKVE`, `isEtcdDeleteKV`, `txnBuilderSpec(X|O)`,
  `readTxnBuilderSpec`, the `*Todo` contracts, `txnCommitErrTodo`, `isEtcdDoKV` (cache/v3), the
  client's `kvLeasedPutTodo`, `kvLeasedCommitTodo`, `kmPutRestTodo`, `kmTxnUncoveredTodo`, the laws of
  `ClientCallLaws.lean`, and v3lock's `unlockKVOk`; `If`/`Then`/`Else`, `Txn` (building) and watches
  do not (`kv.Txn` makes no call: its addtok edit reverted). Their users' specs take the token too:
  the cache's `Cache.get`, `serverRevision`, `Get` (its watch loop splits the token off the loop's
  `threadTok`, `cacheWgLoopRunning`, so `getWatch`'s spec is unchanged), `concurrency.NewSession`,
  `Session.Close`, and the concurrency, recipes and leasing functions that call a contract (2026-11-24,
  in progress).
- **Decision.** Applied (branch `prove-ps2-clientrdlock/2026-11-24`); the two axioms retired.
- **Beyond the token (second pass, 2026-11-24).**
  - *STM*: the STM's method contract `stmMethods` gives `Get`, `Rev` and `commit` the token, and the
    user's closure contract `applySpec` is lent it (pre and post); `runSTM` and `NewSTM*` keep their
    specs (`runSTM`'s goroutine gets the token from its fresh thread token, `wp_fork_level0`).
    `Election.Observe` keeps its spec (its fork of `observe` likewise).
  - *Leasing*: the KV's reader-slot pool moves from a whole-token pool (`isThreadPool`) to a level-1
    pool (`isThreadPoolL leasingPoolN 1`; local `threadPool.loansL_lt`, `init_namedL` in
    `PoolLoans.lean`, Perennial changes like `loans_lt`), so that `lkv_borrow` leaves the borrower its
    `levelTok 0` (and `threadTokFrom 2`, which `lkv_giveBack` takes back). `Get`, `get`, `Do`, `Put`,
    `Delete` and `txnLeasing.Commit` keep their specs exactly (`threadTok`, no extra token; the first
    pass had given `get`/`Commit` `levelTok 0` on top of `threadTok`, which no single thread holds:
    reverted). `get`'s lease monitor is forked with `wp_fork_tok`: the monitor takes the fresh token's
    levels 0 and 2.., the caller its level 1.
  - *Statements carrying the token*: `recipes.queue_vertical`'s `Enqueue`/`Dequeue` triples,
    `kubernetes.Client.Get.latest`, k8s etcd3's local lemmas `cas_commit`, `client_Get_nil`,
    `wp_syncGet`.
  - *Open (conflicts, not resolved)*: (1) k8s etcd3's compactor `onClose` closure (`closeOk`), built by
    `StartCompactorPerEndpoint`, calls `cl.Endpoints()` (token); `compactor.Stop` calls it inside
    `sync.Once.Do`, whose spec (`{{ P }} f {{ Q }}`, persistent) lends the closure no resource of the
    caller, so the closure cannot get a level-0 token. (2) The etcd examples' `Main`s give the main
    thread's whole `threadTok` to the server (`StartServer`'s `srvGoRes s`, used by `GoAttach` and
    `Serve`), so the main thread has no `levelTok 0` left for its client calls (`NewClient`, `Put`,
    `Get`).
- **Beyond the token (third pass, 2026-11-24).**
  - *The two open conflicts, resolved.* (1) k8s' `closeOk` (a compactor's `onClose`) is lent the caller's
    `levelTok 0`, and `compactor.Stop` takes it (pre and post); `Stop` lends it to the closure through
    `sync.Once.Do` by `wp_Once_Do_lend` (`Proof/sync/OnceLend.lean`, a variant of Perennial's `Once.Do` spec where
    the caller lends the closure a resource, proved over `Once`'s code; `notes/perennial-changes.md`). (2) No
    server spec changes: the server's `GoAttach` uses the levels from 1 of the token in `srvGoRes` (`GoAttachTok`),
    but the apply thread's `srvGoRes` (its own token, from `run`'s `threadTok`) lends level 0 to `lessor.Promote`
    (`lessorLvl = 0`, `applyEntryNormal`), so `srvGoRes` keeps the whole token. The example `Main`s instead take
    their `srvGoRes` back through `Serve`'s caller-chosen post, as `kv_lease_served_go` already did (new
    `kv_served_go`; `watch`/`compactwatch` keep `grpcUp`'s `srvGoRes`), and lend its level 0 (`srvGoRes_level0`,
    `etcdstart/Defs.lean`) to their client calls.
  - *Closures lent the token*: k8s' `getStateOk` (`getCurrentState`'s closure, which calls `Get`) and
    `watcher.getStartWatchResourceVersion`'s `getCurrentStorageRV` wand; txnlin's `linU`/`contAt` (the
    continuation's premise gains the token, which `Apply`'s post gives back; `Apply.spec`'s pre and post take it;
    `Check`'s `lintest` closure splits it off the worker's `threadTok`).
  - *Bounds*: `etcdstart.NewClient(s)`, `cluster3.NewClient` and `leaseN.check` take `threadBound GF ≤ 2 ^ 30`
    (was `2 ^ 31`), `New`'s (callers have `2 ^ 28`).
  - *Thread-token holders that split it* (spec unchanged): k8s `store.getList` (reverted the first pass's extra
    `levelTok 0` beside its `threadTok`), `pagedChunks`, `watchChan.startWatching`, the cache example's
    second read, leaseN/leasecatchup/leaseexpiryN's `run` loops.
## 2026-11-24: json.Unmarshal into a *ConfigChangeContext: a zero target, ccContextOf/ccMemberOf defined (prove-ps2-jsonj5, #24 J2 batch 2b)

- **Spec.** `EtcdGrove.encoding.json.Unmarshal.spec` (`Spec/encoding/json/Unmarshal.lean`), a trust-boundary axiom
  (D43 M4), and its vocabulary `membership.ccContextOf`/`membership.ccMemberOf` (opaque, `SrvRaftLog.lean`).
- **Defect.** (1) The premise asked only that `*p`'s URL slices be nil, but the post's id, `IsPromote`, learner flag
  and name are the bytes' only if the object names them: encoding/json (and the model) leave a field the JSON omits
  as it was, and the JSON etcd writes into a context (bootstrap's `json.Marshal(*Member)`) has no `isPromote`, and
  omits `isLearner` when false and `name` when empty. With `ccContextOf` `some` on such bytes (what any useful
  definition must be), the statement is false for a non-zero `*p`; with it opaque, nothing could use it. (2) `ccContextOf`/`ccMemberOf` were opaque: no caller could discharge `ccContextOf ctx = some _`.
- **Evidence.** The proof over the model (`Proof/encoding/json/Unmarshal.lean`, membership's generated
  `JSONModelUnmarshal`/`jdec_ConfigChangeContext`/`jdecMember_ConfigChangeContext`/`jdec_S_string`), which needs
  the zero start for the omitted fields. Both callers (`ValidateConfigurationChange`, `applyConfChange`) decode into
  `new(ConfigChangeContext)`.
- **Proposed change.** The premise: `*p` is the zero `ConfigChangeContext` (all six fields). `ccContextOf`/
  `ccMemberOf` are definitions over `membership.ccDecode` (`api/membership/JsonDec.lean`): `some` on the subset whose
  decoding is proved (a compact object of distinct exact keys, values of their fields' kinds, plain strings, the
  scanner's one value), `none` elsewhere. The callers discharge the zero premise by `rfl`; no other statement changes.
- **Decision.** Applied (branch `prove-ps2-jsonj5/2026-11-24`); the axiom retired.
## 2026-11-24: fmt.Sprintf over the real `fmt` (stage 1): `fmt.Sprintf.spec`, `fmt.SprintfArgs.spec`, `traceutil.fieldsWf` (prove-ps2-fmtstage1, #9)

- **Spec.** This repository's `fmt.Sprintf.spec` (`Spec/fmt/Sprintf.lean`, raft's callee; its copies in
  `RaftWitness/`, `RaftTla/`, `RaftNoAx/`), `fmt.SprintfArgs.spec` (`Spec/fmt/SprintfArgs.lean`), and
  `traceutil.fieldsWf` (`Proof/go_etcd_io/etcd/pkg/v3/traceutil/Defs.lean`, the premise of
  `Field.format`, `writeFields`, `Trace.AddField` and the trace's ownership).
- **Defect.** All three were stated over Perennial's trusted model of `Sprintf`, which perennial#671 (real `fmt`
  stage 1, Perennial `50596346c`) replaced by the translated `fmt`, proved for a verified subset only: literal
  text, `%%`, `%d %v %x %0Nd %0Nx` of a predeclared integer, `%v` of a bool or nil, `%s %v %x` of a string or of a
  value with `Error()`/`String()`, `%s %v %d %x` of a `[]byte`. Any format with arguments `fmt.ArgsWf`
  (`fmt.Sprintf.spec`) or `fmt.argsOk` (`SprintfArgs`) is no longer provable: `ArgsWf` admits floats and
  method-less named types, which Go formats by reflection (`printValue`, not verified), and other verbs (`%q`,
  `%t`, `%p`, `%X`, precisions) are outside the subset.
- **Evidence.** `Perennial/Spec/fmt/Sprintf.lean` at `50596346c`; `fmt.wp_Sprintf_argsWf` is gone.
- **Proposed change.** `fmt.Sprintf.spec`: the format `fmt.encode ps` with `fmt.Fits ps args`, arguments
  `fmt.PureArgs xs args` (nil, bool, predeclared integer, string), output `fmt.render ps args` (stronger output
  than `SprintfOut`; premise narrower: every caller, `newRaft` and `stepLeader`, passes `uint64`s).
  `fmt.SprintfArgs.spec` := Perennial's `fmt.Sprintf.spec` (callers `peerStatus.deactivate`,
  `snapshotHandler.ServeHTTP` give their `types.ID`/error arguments as `fmt.isArg … (.method _)`, from the method-set
  facts they already had: `fmt.isArg_stringer`, `fmt.isArg_error`). `traceutil.fieldsWf` := `fmt.PureArgsWf` of the
  values (no floats, no named types); every producer passes `int`/`int64`/`uint64`/`string`/`bool` values and
  discharges it unchanged (`fieldsWf_cons_*`). No top-level statement changes.
- **Decision.** Applied (branch `prove-ps2-fmtstage1/2026-11-24`), for the Perennial pin bump to real `fmt`.
## 2026-11-24: apierrors.NewConflict's error premise: `fmtErrorOkOrNil` for `fmt.argOk` (prove-ps2-fmtstage1, #9)

- **Spec.** `apierrors.NewConflict.spec` (`Spec/k8s_io/apimachinery/pkg/api/errors/NewConflict.lean`).
- **Defect.** Its premise `fmt.argOk err` admitted values of predeclared basic types and method-less named
  types, which the real `fmt.Sprintf` (stage 1/1.5) formats under `%v` only for predeclared ones and by
  reflection (not verified) for named ones; the message's `%v` of `err` is no longer provable from it.
- **Evidence.** Perennial `612f4641b`'s `fmt.Sprintf.spec` (`isArg`: `nil`, or a value whose `Error()` it calls,
  `fmt.MethodArg`).
- **Proposed change.** `fmtErrorOkOrNil err` (`nil`, or no `Format`, `Error() string`, `stringMethodSpec`).
  Its callers (daemonset `apimodel.Server.{update,remove}`, five sites) pass an `errors.New` error and
  discharge it (`errorString_fmtErrorOkOrNil`, replacing `errorString_argOk`). No top-level statement changes.
- **Decision.** Applied (branch `prove-ps2-fmtstage1/2026-11-24`).
## 2026-11-24: raft's `strings.Join` spec takes per-element bounds and a fully owned slice (prove-ps2-fmtstage1, #9)

- **Spec.** `strings.Join.spec` of raft (`Spec/strings/Join.lean`, and `RaftWitness/`'s copy; `RaftTla/`'s is generated).
- **Defect.** It had no premise, and Perennial `8e9f1ee59` proves the real `Join` only for an output shorter than
  `2^61` bytes (Go's `Join` panics when the length overflows an `int`, reachable with aliased elements), so it is
  no longer provable.
- **Evidence.** Perennial `strings.Join.spec` at `612f4641b` and later.
- **Proposed change.** The slice fully owned (`elems ↦* xs`, every caller's is) and every element at most `B` bytes,
  with `maxAddr * (B + |sep|) ≤ strings.joinMax`; proved from Perennial's `strings.Join_owned_bounded_of` (a
  fully owned slice has fewer than `maxAddr` elements, `ownSlice_string_length_lt_maxAddr`). Callers: `newRaft`
  (hex node IDs, `B = 17`), the witness raft's `ReplicationSet.String` (`FormatUint` digits, `B = 65`). Internal
  callee spec; no top-level statement changes.
- **Decision.** Applied (branch `prove-ps2-fmtstage1/2026-11-24`).
## 2026-11-24: `filepath.join`/`Join`'s length premise at `joinMax`; the WAL's directory bounds `2^61` → `2^60` (prove-ps2-fmtstage1, #9)

- **Spec.** `filepath.join.spec`, `filepath.Join.spec` (`Spec/path/filepath/`); `wal.newFilePipeline.spec`,
  `wal.openWALFiles.spec`, `wal.segmentContainsSnapshot.spec`, and the WAL's `isFilePipe`/read state (`Pipe.lean`,
  `ReadDefs.lean`, `ReadAllProbe.lean`).
- **Defect.** `join` calls the real `strings.Join`, whose spec (Perennial `8e9f1ee59`) needs the output below
  `2^61` bytes; `join.spec` had no premise and `Join.spec`'s `sum + count < 2^62` does not give it.
- **Evidence.** Perennial `strings.Join.spec` at `612f4641b` and later.
- **Proposed change.** Both: `(es.map List.length).sum + es.length ≤ strings.joinMax` (proved: the joined suffix
  is shorter, `filepath.length_intercalate_sublist_lt`). The WAL's callers join a directory and a name each below
  `2^60`, which fits; the directory bounds that were `2^61` become `2^60` (every producer already has `2^60` from
  `datadir`'s premises). No top-level statement changes.
- **Decision.** Applied (branch `prove-ps2-fmtstage1/2026-11-24`).
## 2026-11-24: etcd's URL bounds for the joins of a member's URLs: `etcdURLsFit`, `plainURLsFit`, `addrFits` (prove-ps2-fmtstage1, #9)

- **Spec.** `NewServer.spec`, `NewServer.specR` (new premises `etcdURLsFit U.peer`, `etcdURLsFit U.client`);
  `rafthttp.setPeerURLsHeader.spec`, `rafthttp.createPostRequest.spec` (new premise `plainURLsFit uvs`); the
  vocabulary `srvAttrsRO` (the attributes' client URL strings bounded), `trURLsOk` (each `http://host` at most
  `etcdURLLenMax`); `types.URLs.StringSlice.spec` (post strengthened: a plain URL's string is `http://host`);
  etcdstart's construction specs (`newServerMode`, `newServer`, `BuildServer`, `StartServer`,
  `StartCompactingServer`, `StartPeriodicServer`, `StartMember`, `StartMemberAuth`, `NewMember`,
  `StartMembers`, `StartMembersAuth`, `wp_StartServer1`), cluster3's `StartMember` and `cfgOk`, restart's and
  restartN's `build`/`restartMember`/`startMembers`, auth3's `startMember`, and `etcd_putget_dist.Member.spec`: new premises `addrFits`
  of the member's peer and client addresses.
- **Defect.** `publishV3` joins `s.attributes.ClientURLs` (three log lines) and `setPeerURLsHeader` the transport's
  peer URL strings with the real `strings.Join`, whose spec (Perennial `8e9f1ee59`) needs the output below
  `2^61` bytes. The attributes' slice is read-only (`↦*□`), so neither its count nor its elements are bounded by
  ownership; `URL.String()` of an arbitrary URL is any string.
- **Evidence.** Perennial `strings.Join.spec` at `612f4641b` and later; #9 decision 7126397740 (2): `U ≤ 64` URLs,
  each `L ≤ 1024` bytes, as named constants (`etcdURLCountMax`, `etcdURLLenMax`, `etcdserver/URLBounds.lean`,
  coordinator-E's module, identical copy).
- **Proposed change.** `etcdURLsFit uvs`: at most `etcdURLCountMax` URLs, each of only the scheme `http` and a
  plain host with `http://host` at most `etcdURLLenMax` bytes (`plainURLsFit`). `NewServer` keeps the client
  strings' bound in `srvAttrsRO` (from `StringSlice`'s strengthened post) and the peer strings' in `trURLsOk`;
  `publishV3` joins with `strings.Join_bounded_of` (`64 * 1025 < 2^61`), `setPeerURLsHeader` with
  `Join_owned_bounded_of`. Case (a): the single-process examples discharge `addrFits` (`http://addr` a plain peer
  URL of at most `etcdURLLenMax` bytes, decidable) of their literal addresses by `decide`, the N-member ones by
  `etcdstart.membersOf_addrFits` (`127.0.0.1:<decimal>`); `putget_safe` from its statement's `Net.addrOk`
  (`etcd_dist.addrOk_length_le`: a valid address has at most 21 bytes). Case (b) (`etcd_safe`) is
  coordinator-E's `Deployment.WellFormed.urlBounds`. No top-level statement changes.
- **Decision.** Applied (branch `prove-ps2-fmtstage1/2026-11-24`).

## 2026-11-24: `Errno.Error` translated; `os.ownFile` carries `syscall.errnoOk`; `isPkgInit` on `os`'s path specs (prove-ps2-fmt1-errno, #9 decision (b) 7126816034)

- **Spec.** `os.ownFile` (vocabulary: a fourth conjunct `syscall.errnoOk`, `errorsOk ∗ isPkgInit internal/strconv`,
  persistent and timeless); bbolt's `fileOwn` likewise; new premise `isPkgInit os` on `os.OpenFile.{specCreateS,
  Snc, TruncS, TruncSnc, TruncSncN, specCrash, specCrashS}`, `os.RemoveAll.{specAbsentS, specDirS, specSubS}`,
  `os.Rename.specDirAnySnc`, `os.WriteFile.{specEmptyS, specTruncS}` (and the WAL's `specAbsentN`, `os.rmSubSpec`);
  `isPkgInit fileutil` on `fileutil.OpenDir.{spec, specAboveRoot, specOk}`, `fileutil.syncDir.{spec,
  specAboveRoot}`; `isPkgInit wal` on `wal.syncDir.spec`; `isPkgInit runtime` on `runtime.FDLimit`/`FDUsage`.
  The helper triples of `Proof/os`, the WAL (`walOpen_triple(W)`, `repBroken_triple{New,Old}`, `repair_brokenOpen`,
  `CreateSeg`'s open), bbolt's `openFileDb_shared`, `durable`'s `durTmpOpen`, walfs and bboltfs take it too.
- **Defect.** `syscall.Errno.Error` was trusted as returning an arbitrary string (`TrustedCode/syscall.lean`), so no
  error message of a file operation had a length bound (`wal.closeAll`'s `strings.Join` needs one). Translated with
  its body it reads the package's `errors` table, so its spec needs `syscall`'s initialization.
- **Evidence.** `syscall/syscall_unix.go` (`Errno.Error`: `errors[e]` or `"errno " + itoa.Itoa(int(e))`); the error
  table's entries are at most 64 bytes (`syscall.errnoMsgMax`, proved at init: `Proof/syscall/PkgInit.lean`).
- **Proposed change.** As above: the fact goes in `ownFile` (file methods' specs and their 33+ callers unchanged) and
  the path specs that create an `ownFile` or promise a `fmtErrorOk` take `isPkgInit os`; every caller discharges it
  from its own package's `isPkgInit`. One trusted model fewer.
- **Decision.** Applied (coordinator-E, #9 7126816034; branch `prove-ps2-fmt1-errno-wip/2026-11-24`).

## 2026-11-24: the osfs examples' initializers proved; `Hinit_wp` dropped (prove-ps2-fmt1-errno, #9 decision (B) 7127751995)

- **Spec.** `osfs_crashlog.crash_robust.spec`, the three `osfs_walfs.*_robust.spec`, `osfs_bboltfs.bootCrashRobust.spec`
  (and the `crash_safety`/`dirswap_`/`seglog_crash_safety`/`bootCrashSafety` theorems): the hypothesis `Hinit_wp`
  (that the initializer runs; for bboltfs its spec with `pkgFacts` as its post) removed. bboltfs's `pkgFacts`
  gains `isPkgInit os` and is proved from the package's `isPkgInit` (`pkgFacts_of_isPkgInit`).
- **Defect.** With `os`'s path specs taking `isPkgInit os`, `Hinit_wp`'s post `True` gave the programs too little;
  the hypothesis was assumed only because `os`'s initializer was not generated (it is since 2026-11-07).
- **Evidence.** The generated `Init.lean`/`PkgTable.lean` of the three packages (`etc/gen-init.py`), over `os`'s,
  `syscall`'s and `unix`'s `wp_initialize'`.
- **Proposed change.** Facts in `PkgInit.lean` (crashlog, walfs: `True`; bboltfs: `bboltfsInit`, its three error
  variables non-nil); each generation runs the generated `wp_initialize'` from its fresh package state. The
  statements only lose a premise.
- **Decision.** Applied (coordinator-E 7127751995; statement diff posted on #9 7128419763).

## 2026-11-24: `os.File.Close.specLe`; `wal.rcFile`/`wal.walClosable` carry `closeAll`'s message bound (prove-ps2-fmt1-errno, #9)

- **Spec.** New `os.File.Close.specLe` (`Spec/os/File__CloseLe.lean`: `Close`'s error message at most
  `os.closeErrMax name = |name| + 8 + errnoMsgMax` bytes); `wal.closeAll.spec` takes it (`File__Close`'s other
  callers unchanged); the vocabulary `wal.rcFile`, `wal.walClosable` (`CloseDefs.lean`): a pure
  `os.closeErrMax name ≤ wal.closeMsgMax` (`2^14 - 2`).
- **Defect.** `closeAll` joins the messages of its `Close` errors with `strings.Join`, whose spec needs the output
  below `2^61` bytes: the messages were unbounded (`Errno.Error` trusted as any string).
- **Evidence.** S/wal.go:1187-1199; `strings.Join_owned_bounded_of` (the slice is fully owned: count `< maxAddr`,
  so `maxAddr * (B + 2) ≤ 2^61` needs `B ≤ 2^14 - 2`).
- **Proposed change.** As above; the producers of `rcFile`/`walClosable` (`openWALFiles`, the read path's
  `walTie_closable`) prove the bound (`wal.closeBound_of`: `|d| < 4096`, `|b| ≤ 255`) from the directory's
  `PathFits` and the segment names' length (37 bytes). So `openWALFiles`' premises `d.length < 2^60` → `PathFits d`
  and, on each name, `b.length < 2^60` → `≤ 255` (no objection, #9 7128911028); `dir.length < 2^59` → `PathFits dir`
  on `openAtIndex`, `Open`, `OpenForRead`, `openLast(.specHeld)`, `Repair(.specHeld)`, `ValidSnapshotEntries`,
  `validSnapshotEntries.specPinned`; `segmentContainsSnapshot`'s `dir.length < 2^60` → `PathFits dir` and
  `g.name.length < 2^60` → `≤ 255`; the read-mode fallback state (`walReadFallback`) keeps `PathFits dir`. Not
  `DirFits` (`< 3800`), as first planned: the WAL tester's top theorem (`etcd_wal_crash_safety_bounded`) has only
  `PathFits (tWalDir area)` (its `hfit`), so `DirFits` would add a premise to it. The tester's `restartRead`,
  `member.restart`, `member.step` specs take `PathFits (tWalDir e.area)`, discharged in `Boot` from `tWalFsOk`
  (`Main.spec`'s premise); no top-level statement changes.
- **Decision.** Applied (branch `prove-ps2-fmt1-errno-wip/2026-11-24`).
## 2026-11-24: k8s conditional authorization's joins: `Dec.size`, `decNames`, `Dec.foldFits` (prove-ps2-fmtstage1, #9)

- **Spec.** `authorizer.collectReasonsAndErrors.spec` (premise `pre.length + m.depth < 2^63` replaced by the prefix's
  names at most `N` bytes, `decNames N d m`, and `(pre.length + m.depth) * (N + 2) < strings.joinMax`; post: at most
  `m.size` reasons, each at most `(pre.length + m.depth) * (N + 2) + maxAddr + 4` bytes);
  `ConditionsAwareDecisionUnion.ToDecision.spec` (new premise `Dec.foldFits N (.union ks)`; post
  `isWFDecisionBnd (depthL ks + 1) (sizeL ks + 1) N`, stronger than the `isWFDecisionLe` it replaces);
  `ConditionsAwareDecisionUnion.Add.spec` (new premises `decNames N d m`, `name.length ≤ N`); `ownBuilder p ks N`
  (the children's names at most `N` bytes); `PartiallyEvaluateConditionsAwareDecision.spec` (new premises
  `decNames N d m`, `Dec.foldFits N m`; post `isWFDecisionBnd m.depth m.size N`); the authorizer contract `caaOk`
  (post `isWFDecisionBnd authzDepthMax authzSizeMax authzNameMax`, was `isWFDecisionLe (2^63 - 2)`) and `ecOk`
  (premise `isWFDecisionFit authzNameMax d`, was `isWFDecision d`: more for an authorizer to rely on);
  `union.isUnionAuthz`/`union.New.spec` (the chain at most `authzChainMax` long, its names at most `authzNameMax`
  bytes); `union.unionAuthzHandler.ConditionsAwareAuthorize.spec` (post `isWFDecisionBnd (authzDepthMax + 1)
  (authzChainMax * authzSizeMax + 1) authzNameMax`, stronger), `.EvaluateConditions.spec` (new premises
  `Dec.foldFits authzNameMax m`, `decNames authzNameMax d m`), `.evaluateConditions.spec` (premise
  `isWFDecisionFit`). The authz example: `arbName` (post: at most `authzNameMax` bytes), `arbDecision` (premise
  `depth ≤ authzDepthMax`, `4 ^ depth ≤ authzSizeMax`, was `depth < 2^63`; post `isWFDecisionBnd depth (4 ^ depth)
  authzNameMax`), `arbAuthorizer.ConditionsAwareAuthorize` (the same premise; post `caaOk`'s),
  `arbAuthorizer.EvaluateConditions` and `twoPhase` (premises as `ecOk`'s and the union's post).
- **Defect.** `collectReasonsAndErrors` joins the path of names (`strings.Join(prefix, ": ")`), `ToDecision` the
  collected reasons (`", "`) and the union authorizer's `EvaluateConditions` its children's reasons (`"\n"`) with
  the real `strings.Join`, whose spec (Perennial `8e9f1ee59`) needs the output below `2^61` bytes. Nothing bounded
  the names (any string an authorizer or a caller of `Add` gives) or the number of strings (a decision tree of any
  size); `ToDecision`'s reasons compound (an unconditional decision's reason is itself a join).
- **Evidence.** Go at the pinned fork (`upamanyus/kubernetes` `goose-lean-fmt1`, base `878cfa6c4c`):
  `authorizer/conditionsunion.go` (`ToDecision`, `collectReasonsAndErrors`), `union/union.go`
  (`EvaluateConditions`); #9 decision 7126397740 (3): a size measure on `Dec`, outputs bounded by size × (depth + 1),
  discharged by computation in the authz example. Each reason is read by `len` before it is joined
  (`len(reason) != 0`), so it is at most `maxAddr` bytes (Perennial `310c8d956`, `wp_string_len_maxAddr`): no
  bound on reasons is needed, so `%q`-formatted reasons (condition IDs, unbounded in Perennial's `%q` model) need
  none either.
- **Proposed change.** Separate from `isDecision` (its 48 users untouched): `Dec.size` (nodes), the persistent
  `decNames N d m` (every union child's name in the tree at most `N` bytes), `Dec.foldBound S D N = S * ((D + 1) *
  (N + 2) + maxAddr + 6)` and `Dec.foldFits N m := foldBound m.size m.depth N < joinMax`; named constants
  `authzNameMax = 64`, `authzDepthMax = 16`, `authzSizeMax = 512`, `authzChainMax = 16` (checked by `simp`:
  `authz_foldBound_lt`). The example discharges them from its literals: names at most 14 bytes, depth 2, at most 3
  children per union (`4 ^ 2 ≤ 512`), a chain of 3. Real webhook authorizers are in no statement. No top-level
  statement changes (`Main.spec`, `TopLevelRobustness`).
- **Decision.** Applied (branch `prove-ps2-fmtstage1/2026-11-24`).

## 2026-11-24: net/rpc model's `rerr` removed, a request frame over `maxFrame` the stuck point; `Client.Call.spec`'s request bound, the frame reads' `F`, the server codec's read specs, `hijackOk`'s read-deadline token (net-rpc part 2, `notes/net-sticky-read.md`)

- **Spec.** Changed: `Client.Call.spec`, `Client.Go.spec`, `Client.send.spec` (premise `⌜sm.length + 16 ≤ maxFrameN⌝`,
  and the arguments' encoding continuation `⌜bs.length ≤ maxFrameN⌝ ∗ S M bs Φ ∗ Rargs`, returned as it was on an
  unsent call); `clientCodec.WriteRequest.spec` (the same premise on `rv.ServiceMethod'`, the encoding's continuation
  `⌜eb.length ≤ maxFrameN⌝ ∗ Ψ0 eb`; `reqUpd`'s pure premise `≤ maxFrameN` for `< 2 ^ 63`); `reqOk` (`Proto.lean`: a
  request's payloads at most `maxFrameN`); `readFull.spec`, `readFrame.spec` (a parameter `F`: the accessor returns
  `P (got ++ r.got) ∗ (⌜∀ bs, r ≠ .bytes bs⌝ -∗ F)` and a `readErr` comes with `F`; `readFrame`'s `errFrame` after a
  length beyond `maxFrame` gives those 8 bytes); `serverCodec.ReadRequestHeader.spec`, `ReadRequestBody.spec` (no `rerr`
  resource, the `r0 ≠ nil` case gone, `F` as `readFrame`'s; the body's `errFrame` with its 8 bytes);
  `newServerCodec.spec` (no `rerr`); `Server.readRequestHeader.spec` (no `rerr` in its post); the server's vocabulary
  (`ServerDefs.lean`: `rdrOwn W a cn`, no codec argument, the live reader with `rdlTok cn true false` or a dead one with
  `readDead cn true`; `rdrMid` with `rdlTok`; `rpcAccepted` with `rdlTok cn true false ∨ readDead cn true`;
  `srvCodecOwn` without `rerr`); `net.http.hijackOk` (the continuation also gets `∃ b, rdlTok cn true b ∗ (⌜b = false⌝ ∨
  readDead cn true)`), `hjDone` (without the token), `conn.hijackLocked.spec` (its post's token likewise). New:
  `deadline_dead_au` (`GooseLang/Ext/Net/Proto.lean`: `deadline_au`, and `readDead` when the setting fails on a closed
  end), `readAcc_true` (`Net/Proof/net/rpc/ReadAcc.lean`), `rd_acc_dead`, `rd_acc_after`, `req_len_fit`,
  `framesOf_next_len`, `reqPlsFrom_fit`, `rdErr_readF`, `rdErr_readE` (`ServerGhost.lean`); `rd_acc_srv` removed.
  Kits: swiftpaxos's `client.Client.call.specI` gains `Call`'s two bounds (its callers prove them of their concrete
  arguments: `Client__callMaster.lean`, `examples/swiftnet/Register.lean`'s `reg_args_fit`, `master/RunLoop.lean`);
  epaxos's `wp_Call_simple` likewise (`NetRpc/Calls.lean`, `regArgs_fit`). No top-level statement changes.
- **Defect.** The model's `serverCodec.rerr` made every frame read error sticky, timeouts included, where Go reads on:
  the model was narrower than Go for a server with a read deadline (its claim excluded those programs). Removing it
  (the net extension's semantics now makes non-timeout read errors sticky, D1 v3.5) exposed two things the proofs need:
  (1) the failed read's `readDead` through the frame readers (the old specs forgot the read's result); (2) Go's gob
  reads on after a too-long message (`errBadCount`) and `ServeCodec` reads on after a body's error, parsing a payload as
  frames, so a frame over `maxFrame` must not reach the server. Over HTTP, (3) the hijacked connection's read deadline
  was unknown (`∃ b`), so no read could be shown not to time out.
- **Evidence.** `models/net/rpc/codec.go` (Go 1.27.3 `net/rpc/server.go` `ServeCodec`/`readRequest`,
  `encoding/gob/decoder.go` `recvMessage`, `encoder.go` `writeMessage`'s `tooBig`); the model's `hijackLocked`
  clears both deadlines (`SetDeadline(time.Time{})`), which fails only on a closed end (`DeadlineOutcome`).
- **Proposed change.** As above. A frame over `maxFrame` in `clientCodec.WriteRequest` calls the model's stuck point
  `stuck` (trusted: `Net/TrustedCode/net/rpc.lean`, Perennial's `internal.gomodel.Stuck.impl`), not a silent refusal
  (gob leaves the header buffered for the next flush, which a refusal would not model): so the bound is `Call`'s
  caller's, proved from its own encoding (the user's choice, option (B) on #24; the bound on `Call`, coordinator,
  2026-11-24).
- **Decision.** Applied (branch `net-rpc-rerr`).

## 2026-11-24: `isPkgInit os` on `os.Mkdir`/`MkdirAll`/`Remove`'s specs whose errors now carry `fmtErrorOk` (prove-ps2-fmt1-errno merging `lean` `5961fd625f`, #9 7129495598)

- **Spec.** New premise `isPkgInit os` on `os.Mkdir.{specS, specSnc}`, `os.MkdirAll.{specS, specDirS}` and
  `os.Remove.{specFileS, specFileSnc}`. The helper triples `os.Mkdir.wp_takenS`, `os.model.wp_mkdirAllAbove` and
  `os.MkdirAll.wp_spineS` (`Proof/os/MkdirAllParts.lean`) take `syscall.errnoOk`, and the WAL's `wp_removeTmp`
  (`PipeLemmas.lean`) takes `isPkgInit os`. Callers discharge it from their own package's `isPkgInit`:
  `fileutil.IsDirWriteable(.specFile)`, `TouchDirAll(.specExisting)` from `isPkgInit fileutil`, and
  `filePipeline.run` from `isFilePipe`'s `isPkgInit wal`. `os.Remove.specFileSncN` (no `fmtErrorOk`) is unchanged.
- **Defect.** None in Go. `lean`'s `5961fd625f` (claim #34) gave these specs' error posts `fmtErrorOkOrNil`, proved by
  `errnoPathErr_fmtErrorOk` with no premise, because `Errno.Error` was trusted. On this branch `Errno.Error` is
  translated (entry "`Errno.Error` translated" above), so the lemma needs `syscall.errnoOk`, which only `syscall`'s
  initialization gives.
- **Evidence.** As in that entry (`syscall/syscall_unix.go`, `Proof/syscall/PkgInit.lean`).
- **Proposed change.** As above, the same rule as that entry: a path spec that promises `fmtErrorOk` takes
  `isPkgInit os`. No top-level statement changes. Every caller already has its package's `isPkgInit`.
- **Decision.** Applied (zeldovich-coordinator, #9 7129495598).

## 2026-11-24: net/url's length premises dropped (`escape`, `unescape`, `PathUnescape`, `URL.EscapedPath`), phase 7 S5 batch 7 (prove-ps2-s5srv)

- **Spec.** `Spec/net/url/{escape,unescape,PathUnescape,URL__EscapedPath}.lean`: `escape`'s `3 * len(s) < 2^63`,
  `unescape`'s and `PathUnescape`'s `len(s) + 1 < 2^63`, `EscapedPath`'s both (on `Path` and `RawPath`).
- **Defect.** None in Go. The premises were there because Perennial's `len` spec gave only `len(s) < 2^63`.
- **Evidence.** Perennial `52d62e83c` (pin bump `af4fd74b00`): `wp_string_len_maxAddr`, a string is no longer than
  the address space (`maxAddr = 2^47`). The proofs take that bound at their first `len(s)`.
- **Proposed change.** Drop the premises. This only strengthens the specs. Their only callers are the Links
  (`Net/Proof/net/http/Results.lean`) and `PathUnescape`/`EscapedPath`'s proofs.
- **Decision.** Applied (zeldovich proving session 2, s5).

## 2026-11-24: `readRequestLimit`'s error post names its errors (`reqErr`); `crHeadErr` names the error (`crErrId`), phase 7 S5 batch 8 (prove-ps2-s5srv)

- **Spec.** `Net/Spec/net/http/readRequestLimit.lean`: the error disjunct `⌜err ≠ nil⌝` becomes
  `⌜err ≠ nil⌝ ∗ reqErr E err` (`RequestDefs.lean`: the header reader's `mimeErr E err`, `io.ErrUnexpectedEOF`'s
  global, or an `*errors.errorString` whose message starts with `"malformed HTTP "`); its premise
  `□ ∀ r e, E r e -∗ errMsgOk e` keeps its text, but `errMsgOk e` now says `Error()` returns a message other than
  `"message too large"`. `crHeadErr γe r e` (`ConnReaderHead.lean`) adds `crErrId e` (`io.EOF`'s `*errorString`, or an
  `*OpError` of a read). `mimeErr`'s `ProtocolError` disjunct adds `"malformed MIME header" <+: msg`;
  `badStringError.spec`'s post adds the `*errorString` with `what` a prefix of its message.
- **Defect.** None in Go. `conn.serve` answers `errTooLarge` with `431`, an `*unsupportedTEError` with `501` and a
  `statusError` with its code, none of which net/rpc's `respProto` allows. With only `err ≠ nil`, `conn.readRequest`'s
  proof could not exclude them. `readRequestLimit` returns `errTooLarge` exactly when the header reader's error's
  `Error()` is `"message too large"`, so excluding it needs that message excluded from the stream's errors (the new
  `errMsgOk`) and from the `ProtocolError`s (all of the model's start with `"malformed MIME header"`). Our draft
  (#24 7127923593) missed the `badStringError` returns: a request line cut by the stream's error is returned whole
  with a `nil` error (bufio's `ReadLine` at `io.EOF`), and its parse or its version fails.
- **Evidence.** `models/net/http/request.go` `readRequestLimit` and `badStringError`; `textproto_model.go`
  `modelReadMIMEHeader` (its three `ProtocolError`s, `errMessageTooLarge` only past `maxHeaders`);
  `server.go` `conn.serve`'s error switch; Go's `bufio.Reader.ReadLine`.
- **Proposed change.** As above. The posts only get stronger. `errMsgOk` is stronger as a premise, but
  `readRequestLimit.spec` has no caller yet besides its Link (`conn.readRequest` is next), and `crHeadErr` gives it
  (`crHeadErr_msg`). dsverify-net agreed to the change in their files (#24 7137212490, coordinator-E 7137201940).
- **Decision.** Applied (zeldovich proving session 2, s5).
## 2026-11-24: `fmt.SprintfSlice`/`fmt.ErrorfSlice` deleted; three k8s authorizer proofs take `fmt.Sprintf.spec`/`fmt.ErrorfLeaf.spec` instead (prove-ps2-sprintfslice, #9 7135546785)

- **Spec.** Deleted: `fmt.SprintfSlice.spec`, `fmt.ErrorfSlice.spec` (both axioms) and the slice vocabulary
  `fmt.sliceArgOk`/`fmt.argOkAtSl`/`fmt.argsOkAtSl`/`fmt.argsOkSl` (`Spec/fmt/Errorf.lean`), along with
  `authorizer.Decision.sliceArgOkAt`. Callee hypotheses changed:
  - `ConditionsAwareDecision.UnconditionalPartsOrFailClosed.wp_proof` takes `_root_.Perennial.fmt.Sprintf.spec`
    in place of `SprintfSlice`;
  - `unionAuthzHandler.EvaluateConditions.wp_proof` takes `fmt.ErrorfLeaf.spec` in place of `ErrorfSlice`;
  - `ConditionsAwareDecisionUnion.Add.wp_proof` drops `ErrorfSlice`, since it already takes `ErrorfLeaf`.

  The three functions' own specs are unchanged.
- **Defect.** The two axioms were false of the semantics: a `%v` of a slice reaches the real `fmt`'s
  `printValue`, which is stuck in the translation (`notes/axiom-review/fmt-slice.md`).
- **Evidence.** The real `fmt`'s translation (Perennial `52d62e83c`), `printArg` → `printValue`.
- **Proposed change.** Rewrite the three call sites in the k8s-authz fork (`upamanyus/kubernetes`
  `goose-lean-authz-fmt2`, luxas `c67a81026c8b` plus one commit). Each spells out what `%v` prints of the
  slice with a loop and `+=`, then formats it under `[%s]`. The output is byte-identical (Go tests in the
  fork). Then prove the three sites over the specs above.
- **Decision.** Applied (coordinator-E, #9 7135546785; the fork commit was described on #9 7136404436).

## 2026-11-24: `modelReadMIMEHeader`'s and `readRequestLimit`'s error posts give the buffered reader back, phase 7 S5 batch 9 (prove-ps2-s5srv-b9)

- **Spec.** `Net/Spec/net/http/modelReadMIMEHeader.lean` and `Net/Spec/net/http/readRequestLimit.lean`: the error
  disjunct also returns `∃ rr, bufio.ownReader b ri S E rr`, the reader at what it read (before: the reader was
  lost on an error).
- **Defect.** None in Go. `conn.serve` answers a read error with Go's `400` written to the connection, and
  `sendTok` (the right to write) lives in the reader's stream state (`crHead`); without the reader back the
  proof of `conn.serve` cannot write the answer, nor put the reader back in its pool.
- **Evidence.** `models/net/http/server.go` `conn.serve` (the error switch after `c.readRequest`,
  `putBufioReader`), `conn.readRequest` (returns `err` from `readRequestLimit` as it is).
- **Proposed change.** As above; the posts only get stronger. Both are re-proved; `ReadResponse` (the other
  caller of `modelReadMIMEHeader`) drops the reader in its error case as before. dsverify-net told on #24
  (7138521711).
- **Decision.** Applied (zeldovich proving session 2, s5).

## 2026-11-24: `conn.serve`'s premises `ctxKeys` and `c ≠ null`; `readEnv` names `io.ErrUnexpectedEOF`, phase 7 S5 batch 12 (prove-ps2-s5srv-b12)

- **Spec.** `Net/Spec/net/http/conn__serve.lean` (no callers yet: `Server.Serve`, next, discharges both) takes
  `c ≠ null` and `ctxKeys` (`ServerContextKey`, `LocalAddrContextKey` hold pointers: their initializers are not
  translated, so a premise like `httpEnv`, discharged where the package initializer is).
  `net.http.readEnv` (`Net/Proof/net/http/ConnReader.lean`) gains `errors.newVar io.ErrUnexpectedEOF
  "unexpected EOF"`; `readEnv` is only a premise so far (of `connReader.Read`, `backgroundRead`,
  `startBackgroundRead`, `readRequest`, `serve`), to be established with `io`'s initializer.
- **Defect.** None in Go. `conn.serve` builds the reader's ghost state at `c` (`crConnOk c` needs `c ≠ null`,
  which no points-to of a field of `c` gives); `err == errTooLarge` must be false for every error `readRequest`
  returns, and one of them is `io.ErrUnexpectedEOF`, whose message (`"unexpected EOF"`, Go's `io.go`) tells it
  from `errTooLarge`'s.
- **Evidence.** `models/net/http/server.go` `conn.serve` (the error switch), Go's `io.ErrUnexpectedEOF =
  errors.New("unexpected EOF")`.
- **Proposed change.** As above; the two premises have no caller to weaken.
- **Decision.** Applied (zeldovich proving session 2, s5; `ctxKeys` agreed with the coordinator, session 10).

## 2026-11-24: `advertiseMatchesCluster.spec` (and so `bootstrap.spec`) -- the member's own initial-cluster URL slice is sorted in place, against its read-only claim (dist-putget-interim)

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/config/ServerConfig__advertiseMatchesCluster.lean`,
  `config.ServerConfig.advertiseMatchesCluster.spec` (claim #34, stage 2; a `?` hypothesis of the server's
  Link), and through `VerifyBootstrap` the hypotheses of `bootstrapNewClusterNoWAL`, `bootstrapCluster` and
  `bootstrap.spec` (`bootCfgRO cfg U` in the precondition: `sl ↦*□ U.initURLs k` for each entry, persistent).
- **Defect.** False of Go when this member's entry of `InitialPeerURLsMap` holds two or more URLs out of
  order (and, for 13 or more, possibly even in order: `pdqsort` swaps its pivot): the precondition gives the
  slice's elements read-only and persistent, so the caller keeps `sl ↦*□ urls` after the call, but Go writes
  the slice.
- **Evidence.** `server/config/config.go:250-251`: `urls, apurls := c.InitialPeerURLsMap[c.Name], ...;
  urls.Sort()`, and `client/pkg/types/urls.go:72-74`: `func (us *URLs) Sort() { sort.Sort(us) }`, which swaps
  the elements of the map's own slice (`URLs.Swap`, `:77`). A caller reading `cfg.InitialPeerURLsMap[name][0]`
  after `NewServer(cfg)` sees the sorted order.
- **Proposed change.** Either the precondition takes this entry's slice owned (`sl ↦* urls name`) and the post
  gives it back sorted (`↦* sortURLs (urls name)`), with `bootCfgRO` splitting that entry out; or a premise that
  the entry is sorted with fewer than 13 URLs (no swap) -- weaker, and the examples' entries are one URL. Until
  then the closed theorems use `bootstrap.specOne` (one member, one URL: `Sort` of one element writes nothing),
  the interim axiom `bootstrap.wp_proofOne`.
- **Decision.** Pending (claim #34's spec; found by the dist-putget-interim session while choosing the interim
  axiom, not raised with #34 directly).

## 2026-11-24: `isMemberBootstrapped.spec` (and so `bootstrap.spec`) -- requests sent to the other members with no protocol's consent (dist-putget-interim)

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/etcdserver/isMemberBootstrapped.lean`, `isMemberBootstrapped.spec`
  (claim #34, stage 2; a `?` hypothesis of the server's Link), for any network `H` and round tripper
  `http.roundTripperOk H prt`, and through `bootstrapNewClusterNoWAL` the hypotheses of `bootstrap.spec`.
- **Defect.** Too strong for a cluster with another member: Go sends `GET <peer URL>/members` through `prt` for
  every other member's peer URL, and `roundTripperOk`'s `RoundTrip` needs the host's protocol registration
  (`httpProtoAt`) and its request predicate (`□ (H.proto host).req R γk`), which the spec does not take; a peer's
  handler proved under its registered protocol may rely on that predicate excluding the request.
- **Evidence.** `server/etcdserver/cluster_util.go:41-42` (`getClusterFromRemotePeers(lg,
  getRemotePeerURLs(cl, member), ...)`), `:80-82` (`cc.Get(u + "/members")` per URL), `:131-141` (every member
  but `member`, its peer URLs); `Proof/net/http/Boundary.lean`, `roundTripperOk`. With one member
  `getRemotePeerURLs` is empty and nothing is sent.
- **Proposed change.** A premise that `cl`'s members other than `name` have no peer URL (one-member clusters), or
  the per-URL registration and request predicate for `GET /members` in the precondition (the multi-member
  clusters' start). Until then the closed theorems use `bootstrap.specOne` (one member), the interim axiom
  `bootstrap.wp_proofOne`.
- **Decision.** Pending (claim #34's spec; as above).
## 2026-11-24: `MustSaveMemberToBackend.spec`'s post does not see the peer-URL slice's nil-ness (prove-ps2-jsonj6, #24 J2)

- **Spec.** `schema.membershipBackend.MustSaveMemberToBackend.spec`
  (`Spec/go_etcd_io/etcd/server/v3/storage/schema/membershipBackend__MustSaveMemberToBackend.lean`), a
  trust-boundary axiom: its post puts `apply.memberEnc mm` (opaque, `apply/RestModel.lean`) for any record `m` with
  `membership.memberAt m 1 mm`.
- **Defect.** False of Go when `mm.peerURLs = []`. `memberAt` hides whether the `PeerURLs` slice is nil, and
  `json.Marshal(m)` writes `"peerURLs":null` for a nil slice and `"peerURLs":[]` for an empty non-nil one (`[]string`
  has no `omitempty` in `RaftAttributes`). So one `mm` has two encodings, but the post names one. Both kinds of
  member reach the call. `applyConfChange` decodes the context with `json.Unmarshal`, which leaves the slice nil for
  `"peerURLs":null` or an omitted key, and makes it empty non-nil for `"peerURLs":[]` (the model's generated
  `jdec_S_string`, as Go's decoder does). Both give `ccMemberOf … .peerURLs = []`, and `ccApplyOk` admits both.
  Nothing derives `False` from this, because `memberEnc` is opaque, but no definition of `memberEnc` can make the
  axiom provable. Found while planning its proof over `json.Marshal`'s proved spec (`MarshalMember.spec`:
  `memberJson v ps cs`, which reads the nil-ness off the value).
- **Evidence.** Code reading: `api/membership/member.go` (`RaftAttributes.PeerURLs []string` with tag
  `json:"peerURLs"`), go1.27.3 `encoding/json` (a nil slice encodes as `null`), the model's generated
  `jenc_S_string`/`jdec_S_string` (`membership.jsonStrSlice`), and `membership.memberJson`'s
  `decide (PeerURLs' = slice.nil)`.
- **Proposed change.** Pending a decision (coordinator, #24/#18). The candidates:
  (a) The premise `mm.peerURLs ≠ []` (then the slice is not nil), with `memberEnc mm := bootGo.memberJSON`'s formula
  (the non-nil rendering, any strings). `applyConfChange` discharges it by adding
  `(ccMemberOf m.context).peerURLs ≠ []` to `ccApplyOk`. Etcd's only conf changes after boot are bootstrap's (D3,
  static membership), whose members all have peer URLs (`bootGo.urlsNe`), and Go's `MemberAdd` API rejects empty
  peer URLs (`types.NewURLs`). `UpdateAttributes`' save (`restAfter`) needs the same fact of the cluster's members.
  (b) `memberAt` records the nil-ness (a flag in the record or the predicate), and `memberEnc` takes it. This is
  more faithful but touches every user of `memberAt`.
  Until this is decided the axiom stays, and it is the obstacle to proving it.
- **Decision.** Open.

## 2026-11-25: `transport.NewTimeoutTransport.spec` covered every `TLSInfo` (transport-emptycn)

- **Spec.** `transport.NewTimeoutTransport.spec` (`Spec/go_etcd_io/etcd/client/pkg/v3/transport/NewTimeoutTransport.lean`,
  a trust-boundary axiom), and through it `rafthttp.NewRoundTripper.spec`, `newStreamRoundTripper.spec`,
  `rafthttp.Transport.Start.spec`; in `SpecPlan/`, `Transport.TLSInfo.ClientConfig.spec` and the two round
  trippers' specs, which take any `TLSInfo` the same way.
- **Defect.** False of Go for a `TLSInfo` with a certificate: with `EmptyCN`, `ClientConfig` re-reads the
  certificate and dereferences `pem.Decode`'s block unchecked (a file rewritten between the reads panics); with
  `AllowedCN`, `baseConfig` logs through `info.Logger` (a zero `&zap.Logger{}` panics).
- **Evidence.** `issues/etcd-transport-emptycn-cert-reread-panic/` (5/5), the review's FIFO and rename tests, a
  logger probe (1/1); `notes/axiom-review/transport-emptycn.md`.
- **Proposed change.** The premise `transport.tlsEmpty info` (`info.Empty()`: no certificate, no key file),
  carried by `bootCfgOk` (`cfg.PeerTLSInfo`) and `Transport.Start.spec` (`tv.TLSInfo'`). `SpecPlan/`'s three specs
  should take the same premise (or, for `ClientConfig`, a certificate path stated with `EmptyCN` off and a zap
  logger); not edited here.
- **Decision.** `Spec/` restated (2026-11-25, branch `transport-emptycn/2026-11-25`); `SpecPlan/` open.

## 2026-11-25: `encoding.json.Encoder.Encode_conn.spec` could not be proved (dsv-vr)

- **Spec.** `encoding.json.Encoder.Encode_conn.spec` (`Spec/encoding/json/Codec/Encoder__Encode_conn.lean`), a
  statement only (vr's premise until now).
- **Defect.** Not provable of the model's `Encode` (translated with its body): its `w.Write` on a connection is
  `net.Conn.Write.spec`, which takes `internal/poll.ErrDeadlineExceeded`'s value (a write error may be it), which
  only `net`'s initialization gives; the precondition had `encoding/json`'s, which does not import `net`.
- **Evidence.** The proof attempt (`Proof/encoding/json/Codec/Encoder__Encode_conn.lean`, branch `dsv-vr`).
- **Proposed change.** Add `isPkgInit pkg_id.net` to the precondition (as vr's `events.newDecoder.spec` has);
  vr's caller (`events.Event.ToWriter`) gets it from `events.wstream`, which now holds it. No `SpecPlan/` counterpart.
- **Decision.** `Spec/` restated (2026-11-25, branch `dsv-vr`).
## 2026-11-25: `net.http.Handle.spec` admitted a `HandlerFunc` holding a non-function (s5)

- **Spec.** `net.http.Handle.spec` (`Net/Spec/net/http/Handle.lean`), the interim trust-boundary axiom
  `net.http.Handle.wp_proof` (`Net/Proof/net/http/Handle.lean`).
- **Defect.** False over the model. The premise `h ≠ interface.mkOk HandlerFunc.ty #func.nil` excludes only the nil
  function. For `h = mkOk HandlerFunc.ty v` with `v` not a function value, `registerErr`'s `if f, ok :=
  handler.(HandlerFunc); ok && f == nil` evaluates `f == nil` (`GoOp GoEquals` at a function type), which is stuck
  on a non-function value. So the axiom asserted a WP of a stuck program: instantiated there, adequacy gives
  `False`, which makes every theorem over the axiom (`rpcdriver_robust`, the dsverify kits) vacuous. (Go's types
  make such an interface impossible; the model does not.)
- **Evidence.** Found proving `wp_register_lit` (`Net/Proof/net/http/Mux22.lean`, which needs exactly the premise
  below); coordinator-E's assessment, #24 7152572897.
- **Proposed change.** The premise `∀ v, h = mkOk HandlerFunc.ty v → ∃ fv : GoFunc, v = #fv ∧ fv ≠ func.nil`.
  Stronger than the old one (it implies it), so the axiom only narrows. The one caller, `Server.HandleHTTP`,
  passes pointer-typed handlers (`*Server`, `debugHTTP`), for which it is vacuous.
- **Decision.** Pre-approved by coordinator-E (#24 7152572897); restated 2026-11-25, branch
  `fix-http-handle-premise/2026-11-25`.

## 2026-11-25: `net.http.httpSrvEnv` widened (s5)

- **Spec.** `net.http.Serve.spec_rpc` (`Net/Spec/net/http/Serve.lean`), through its premise `httpSrvEnv`
  (`Net/Proof/net/http/MuxDefs.lean`); rpcdriver's `Server.spec` takes it too.
- **Defect.** `httpSrvEnv` was `httpEnv`, which does not hold what net/http's server reads of its package
  variables (`Serve.specHandler`'s `readEnv`, `serveEnv`, `ctxKeys`, `aLongTimeAgo`, `wPools`, `rPool`), so
  `Serve.spec_rpc` could not be proved over the real code.
- **Evidence.** The proof attempt (S5 item 3): nothing produced those facts.
- **Proposed change.** `httpSrvEnv := httpEnv ∗ readEnv ∗ serveEnv ∗ ctxKeys ∗ (∃ tm, aLongTimeAgo ↦□ tm) ∗
  wPools ∗ rPool`, produced at the boot by `wp_init_first_mux` from the restated `wp_init_first`
  (`notes/axiom-review/net-http-interim.md`); rpcdriver's boot passes it in `bootRes`.
- **Decision.** Approved by coordinator-E (#24 7153375148, "widening `httpSrvEnv` to match is fine").

## 2026-11-25: gryff's net/http premises widened to `httpSrvEnv` (s5)

- **Spec.** dsv-gryff's internal specs over net/http's server: `httpInitRes` (`Dsverify/Proof/gryff/Rpc/RpcHttp.lean`,
  part of `serverBoot`), `masterOkDef` (`Server/MasterDefs.lean`), `wp_NewMaster'` (`Server/MasterNew.lean`),
  `NewMaster.wp_req`, `Serve.wp_req` (`Server/SpecsReq.lean`), `wp_Serve'` (`Server/ServeProof.lean`).
- **Defect.** They carried `net.http.httpEnv` to `http.Serve`'s `Serve.spec_rpc`, whose premise is `httpSrvEnv`
  (widened the same day, entry above), so they no longer prove once `Serve.spec_rpc` is proved over the real code.
- **Evidence.** The build of the batch that proves `Serve.spec_rpc` (`Net/Proof/net/http/Serve.lean`).
- **Proposed change.** `httpEnv` → `httpSrvEnv` in each (it holds `httpEnv`); `serverBoot`'s comes from the boot's
  `net.http.wp_init_first_mux` (`Boot/Defs.lean`'s `wp_http_own`), so every caller discharges it. `dialEnv` keeps
  `httpEnv`. The top-level statement (`gryff_remote_robust`, its Spec file and `TopLevelDefs`) is unchanged.
- **Decision.** Applied with the batch (consequence of the approved `httpSrvEnv` widening, #24 7153375148).

## 2026-11-25: `sort.Slice.spec` has no length bound; mvccrand moves to `slices.Sort` (sortslice2)

- **Spec.** `sort.Slice.spec` (`Spec/sort/Slice.lean`), a hypothesis (no proof, no axiom) of mvccrand's linked
  results and of its top-level statement `mvccrand_robust` (`Hsort`); `writer.genLease.spec`, its one user.
- **Defect.** Probably unprovable, and likely false, over the model: it takes any `s ↦* xs`, of any length, and a
  `less` specified only on in-range indices. Past `2^62` elements, `pdqsort_func`'s heapsort fallback
  (`siftDown_func`: `child := 2*root + 1` with `root < hi`) overflows `int`, so pdqsort can call `less` (and the
  swapper) on a negative index, where a `less` like `genLease`'s (`ids[i] < ids[j]`) panics. A `less` answering
  anything (the spec allows it) can drive pdqsort into that fallback. Every Perennial sort spec needs
  `len ≤ 2^62` for this reason (`sort.Sort.spec`, `slices.Sort.spec`, `slices.SortFunc.spec`,
  `sort.Sort.anyLessSpec`). Not proved false. If it is false, `mvccrand_robust` is vacuous: `Hsort` must hold at
  every ghost-state instance. mvccfull's theorems do not take it.
- **Evidence.** `zsortfunc.go` (go1.26.11) and Perennial's `sort.Sort.spec` docstring ("past that, the heapsort
  fallback's `2*root+1` overflows `int`"). Real Go never reaches it, since such a slice cannot be allocated.
- **Proposed change.** Do not fix the spec; drop it. `genLease` (our own tester, `examples/mvccrand/mvccrand.go`)
  sorts with `slices.Sort(ids)` instead of `sort.Slice(ids, func(i, j int) bool { return ids[i] < ids[j] })`,
  which is the same order, Go's recommended form, and needs no reflection. It is proved over Perennial's
  `slices.wp_Sort` and a local `cmp.Less` at `int64`. Its `2^62` bound comes from a new premise on
  `genLease`, `put`, `writeOp`, `txn` and `revoke`: every live lease id lies in `(0, 2^62]`. `run` discharges it
  from `writerLe` (live ids in `(0, nextID]`), with its own premise strengthened from
  `nid + ops < 2^63` to `nid + ops ≤ 2^62`, which `runChecks` meets (`nid = 0`, `Ops < 2^38`).
  `Spec/sort/Slice.lean` is deleted, and `Hsort` leaves `mvccrand_robust` (a strengthening).
- **Decision.** coordinator-E, 2026-11-25 (option 1, within Upamanyu's direction on #18 7119112205: rewrite
  `sort.Slice` call sites to `slices.Sort`/`SortFunc` rather than add a reflection primitive).

## 2026-11-25: `mvccfull_robust.spec` -- `HEnv : EtcdVerifyOff` is a premise the program could check (mvcc-retire, #49)

- **Spec.** `Spec/github_com/mit_pdos/etcd_grove/examples/mvccfull/TopLevelRobustness.lean`,
  `mvccfull_robust.spec`'s `(HEnv : EtcdVerifyOff)`; `MainAt.spec` (`Spec/.../mvccfull/MainAt.lean`),
  `Run.spec`'s `⌜EtcdVerifyOff⌝`.
- **Defect.** Not wrong: an environment premise with a witness (`etcdVerifyOffValue_unset`). But the
  program can read the variable itself (`os.Getenv`'s spec, an existing axiom, returns
  `etcdVerifyEnv`), so the theorem need not assume it (#49's etcd report, item 8, and cross-cutting 2).
- **Evidence.** `Proof/go_etcd_io/etcd/client/pkg/v3/verify/Env.lean` (`EtcdVerifyOff` is
  `etcdVerifyOffValue etcdVerifyEnv`); `Spec/os/Getenv.lean`.
- **Proposed change.** `MainAt` (`examples/mvccfull/start.go`) returns at once when
  `verifyOn(os.Getenv("ETCD_VERIFY"))`, a local function that lower-cases the value
  (`strings.ToLower`) and compares it with `all`, `assert`, `lock` (as `verify.getEnvVerify` does);
  else as now. `MainAt.spec` drops `⌜EtcdVerifyOff⌝` (its proof gets it from the check's `else`
  branch through `os.Getenv`'s spec and `strings.lowersTo`); `mvccfull_robust.spec` drops `HEnv`
  (a strengthening; no new axiom: `os.Getenv.wp_proof` is already in mvccfull's collection,
  `etc/tcb-collections/mvccfull.txt`). A Go test: `MainAt` with
  `ETCD_VERIFY=all` returns without creating a file, unset runs (`start_test.go`).
  `etc/premise-witness-baseline.txt` loses mvccfull's `HEnv` line.
- **Decision.** Approved (coordinator-E for Upamanyu, #49 7179589277, 2026-11-26) -- but **not done:
  the proposed change cannot be proved over the trusted `os.Getenv` spec as it stands** (branch
  `mvcc-followup`, 2026-11-26). Since its review the same day ("only offness, never the value",
  `notes/axiom-review/getenv-etcd-verify.md`), `os.Getenv.spec`'s post for `ETCD_VERIFY` is
  `EtcdVerifyOff → etcdVerifyOffValue v`, not `v = etcdVerifyEnv`: a read the program finds off does
  not give `EtcdVerifyOff`, and without it nothing links that read to the later reads inside `Run`
  (`verify.IsVerificationEnabled`, the backend's lock checks), each of which may then return an "on"
  value in the model. So `MainAt`'s check cannot discharge `Run.spec`'s `⌜EtcdVerifyOff⌝`. What would:
  a per-process environment in `os`'s semantics (the deferred Perennial change named in `Getenv.lean`'s
  header: every read of a process returns that process's one value), after which `os.Getenv` returns the
  process's value and a first read that is off makes every later one off. Strengthening the axiom
  instead (`etcdVerifyOffValue v ↔ EtcdVerifyOff`) is unsound across processes (two machines with
  different values: a program comparing their offness panics, the axiom proves it does not), and adds
  trust, outside this approval. `HEnv` stays; the entry stays open until that Perennial change.

## 2026-11-25: `mvccfull_robust.spec` -- one configuration, `MainConfig`, while the package doc spoke of every `Config` (mvcc-retire, #49)

- **Spec.** `mvccfull_robust.spec` (`Spec/.../mvccfull/TopLevelRobustness.lean`), over
  `mvccfullProgram r` (`TopLevelDefs.lean`: `MainAt(r)`, so `Run(MainConfig(r/mvccfull))`).
- **Defect.** The package doc (`examples/mvccfull/mvccfull.go`, "Coverage") described a theorem for
  every `Config`; the statement covers `MainConfig` only, whose `Mix.Read` gives the
  corruption checker's hashes weight 0 (#49's etcd report, item 8). Fixed as documentation on
  `mvcc-retire`: the statement's docstring and the Go docs (`mvccfull.go`, `config.go`) now say exactly
  what is covered (MainConfig's sizes; of its four zero weights, three exclude nothing, the hashes are
  excluded).
- **Evidence.** `examples/mvccfull/config.go` (`MainConfig`, `Read: {1, 1, 2, 1, 1, 0}`); `Run.spec`'s
  `runCfgOk` requires `readMixOk` (no hash read: `HashByRev`, `Hashes` have no spec until F2).
- **Proposed change** (beyond the docs). `MainAt` draws the configuration: each size and each weight from
  `primitive.RandomUint64` within `runCfgOk`'s bounds (`Ops < 2^38`, `2·Readers + 4·Streams + 3 ≤ 2^28`,
  batch limits, `MaxVal ≤ 2^20`, `Depth` with `keysOf` below `2^60`), returning when a drawn value is out
  of range, with `Read`'s hash weight forced to 0 until F2 proves the hashes; then checks the drawn
  configuration's `FilePaths` absent and runs `Run(cfg)`. The statement's text is unchanged, its program
  covers every configuration `Run.spec` admits (a strengthening). `MainAt.spec`'s proof over a drawn
  `cfg` (`Run.spec` already holds for every `cfg` with `runCfgOk`); a Go non-vacuity test (many seeds:
  the validation passes, `Run`'s checks are reached). The hashes remain outside until F2.
- **Decision.** Approved (coordinator-E for Upamanyu, #49 7179589277, 2026-11-26). Done on branch
  `mvcc-followup`: `MainAt` draws every field with `anyInt` (a random 64-bit value shifted right by a
  random amount below 64: every int, short ones often) and runs the configuration when `inScope` (exactly
  `runCfgOk`, `ScopeLemmas.lean`'s `runCfgOk_of`) admits it; Read's hash weight is drawn like the others
  and `inScope` rejects it through `hashing`. The statement's text is unchanged but its docstring; its
  program covers every configuration `Run.spec` admits. Go tests: `TestDrawConfig` (drawn configurations
  pass `inScope`; its bounds are the stated ones), `TestMainAt`.
## 2026-11-25: `sort.Slice.wp_proofInt32Lt` has no length bound; gryff's `ShortCircuit` moves to `slices.Sort` under a guard (dsv-fix4)

- **Spec.** `sort.Slice.wp_proofInt32Lt` (`Dsverify/Proof/sort/Slice.lean`), the trust-boundary axiom dsv-fix4 made
  of gryff's premise `SortSliceHyp` (`Dsverify/Proof/gryff/Lib/SortHyps.lean`); its one user,
  `gryffcommon.ShortCircuit`'s `sort.Slice(keys, func(i, j int) bool { return keys[i] < keys[j] })`.
- **Defect.** As the entry above: no bound on the slice's length, and past `2^62` elements pdqsort's heapsort
  fallback overflows `2*root+1`, so the triple may be false in the model (an axiom, here: it would make
  `gryff_remote_robust` rest on a false statement).
- **Evidence.** The entry above (`zsortfunc.go`, Perennial's sort specs' `2^62` premise; zeldovich, #18).
- **Proposed change.** `ShortCircuit` (the kit's gryff fork, `examples/dsverify/gryff/src/gryffcommon/coordinator.go`)
  sorts with `slices.Sort(keys)` and runs the sort and the reads short-circuit loop only while
  `len(keys) <= maxShortReads` (`1 << 20`); the writes part stays unguarded. Skipping is safe: a read in
  `ShortReads` has already sent its `Read1`s and stays in `OngoingReqs` and `rops`, so it completes by its own
  replies, as any read the loop finds already completed. The model's `shortCircuit` takes the guard
  (`shortReadsLen`, `maxShortReads`; past it nothing changes), and the proof applies Perennial's
  `slices.wp_Sort` with `cmp.Less` at `int32` (`Spec/cmp/Less.lean`'s `specInt32`), the guard giving its
  length premise. The axiom, its file and `SortSliceHyp` are deleted; the statement is unchanged (the class was
  no longer a premise since dsv-fix4).
- **Decision.** coordinator brief 2026-11-25 (#49's bar: a pure fact the program could check goes into Go).
- **Spec.** `fileutil.TouchDirAll.spec` (`Spec/go_etcd_io/etcd/client/pkg/v3/fileutil/TouchDirAll.lean`).
- **Defect.** Too weak for its consumer: `bootstrapSnapshot` carves the fresh `member/snap`'s names into the snapshot
  directory's free names, which must be durable (`backend.fileFreeDur`, so that the crash law `snapDir_crash.law`
  can keep them across a crash), and that needs every history entry writing a name of the new directory (other than
  the `.touch` probe, which `IsDirWriteable` writes and removes) to be below a commit index the caller holds.
  The post said only `h'.next ≤ n`.
- **Evidence.** The proof of `bootSnap.snapDir_carve` (`BootSnapCarve.lean`); Go: `TouchDirAll` ends with
  `IsDirWriteable`'s fsync of the directory (fileutil.go), committing the journal (ext4, configuration C).
- **Proposed change.** The post's pure part gains `∀ xe ∈ hJ.ents, ∀ b, b ≠ ".touch" → xe.2.1.op.Writes J b →
  xe.1 < n`, proved from `osNames_histCoh` (a strengthening: no caller loses anything). `SpecPlan/` has no such
  vocabulary; nothing to change there.
- **Decision.** Approved by the coordinator (round 4 of `notes/etcd-dist-d6.md`, decision 3); restated 2026-11-25,
  branch `etcd-safe-p7`.

## 2026-11-25: `remote.PendDec` (and `Run.spec`/`Check.spec`'s generator premise) cannot describe txnlin's model (P9)

- **Spec.** `remote.PendDec` (`Net/Proof/.../lib/remote/Pend.lean`), the premises of `remote.Run.spec` and
  `remote.Check.spec` (`Net/Spec/.../lib/remote/{Run,Check}.lean`): `genSpec gen (∃ i, x = R.iv i)`, `PendDec R S`,
  `hinj`; `RBase`'s one input type shared by the wire and the model.
- **Defect.** Too narrow for the kv workload (`kvremote.Orch` = `remote.Run` of `txnlin.Model()`): with `S =
  linkvtxnS` the model input is `MI`, and (1) `Gen`'s inputs are not a function of their `MI` (`genFrom` sets fields
  `decTOp`/`decCmp` ignore); (2) `ioOk_*`/`err` over every `MI` fail for inputs `decIn` cannot produce or `ValidIn`
  excludes; (3) `ok` over every output fails, since `decOut` reads an output by the input's kind; (4) `hinj` fails
  for `O = MO` (`outOf` collides across kinds), and `O = Output` breaks (3)'s equality at revisions past `2 ^ 64`.
- **Evidence.** `notes/etcd-dist-p9.md` (each with file and line); the Pend proof uses `ok` only at the invariant's
  configuration (Pend.lean:352).
- **Proposed change.** `RBase` with a wire input `I` and a model input `J` (`mi : I → J`), a state guard `good`
  with `sysState st ⊢ ⌜good st⌝`, and `PendDec`'s `ok`/`err` in the "at a configuration" form (`∃ s'`, holding the
  stepped configuration, closed), with `PendDec.ofTotal` from today's form so other instances change by a line;
  top-level statements unchanged. `notes/etcd-dist-p9.md`, "Proposal".
- **Decision.** Approved as proposed (the coordinator, `remote`'s owner, #28; 2026-11-25): `RBase GF St J I O`
  (wire input `I`, model input `J`, `mi : I → J`), `good` with `sysState_good`, `PendDec` at a configuration,
  `PendDec.ofTotal` for the existing instances; condition: no `TopLevelRobustness.lean`/`TopLevelDefs.lean` text
  changes. Applied on `etcd-safe-p9`.

## 2026-11-25: `remote.lin` cannot abort, so a far side whose system takes an atomic update cannot use it (P9)

- **Spec.** `remote.lin` (`Net/Proof/.../lib/remote/Defs.lean`), the linearization point a slot hands the far
  side (`slotUpd`, `opMaybe`): a one-shot fancy update `|={⊤ \ Eop, ∅}=> ∃ st, sysState st ∗ (sysState st' ={∅, ⊤ \
  Eop}=∗ Φ o)`, with no way back without stepping.
- **Defect.** The kv workload's far side (`kvremote.Node`, `txnlin.Call.spec`) hands the update to etcd as an Iris
  atomic update (`callUpd`: a write's `kvOpAu1 γk`, `AU <{ ∃∃ σ, etcdKV γk σ }> @ ⊤ \ kvEop, ∅ <{ … }>`), whose
  accessor must be abortable (`atomic_acc`'s abort: `etcdKV γk σ ={∅, ⊤ \ kvEop}=∗ AU`). `etcdKV γk σ` comes only
  from `lin`'s `sysState`, and `lin` once opened can only be closed by stepping, so a write's `kvOpAu1` cannot be
  built from `lin` (a read's can: `□ lin` closes at the same state, `reads_stay`). The dsverify kits never needed
  the abort (their servers fire `lin` directly; gryff's `opAU` note: "which cannot abort").
- **Evidence.** `atomic_acc` (`Iris/BI/Lib/Atomic.lean:26`); `kvAu1` (`InvRequest.lean:1024`); the producer
  (`Pend.lean`, `pend_choice`'s write case) can abort: it opens only `pendCtx` before handing `sysState` over, and
  lintest's update (`pend_commit_core`) can run in the commit branch instead, at the same mask.
- **Proposed change.** `lin` becomes the atomic update `AU <{ ∃∃ st, sysState st }> @ ⊤ \ Eop, ∅ <{ sysState
  (step st).1, COMM Φ (step st).2 }>` (stronger for the far side: `lin_linF` gives back the old form, renamed
  `linF`, for the far sides that fire it directly; `linF_read_lin` builds a read's `lin` from `□ linF`). The
  producer's write cases (`pend_choice`, `pend_fire`) abort by closing `pendCtx` unchanged; the instances' far
  sides change by a `lin_linF` each; no `TopLevelRobustness.lean`/`TopLevelDefs.lean` text changes.
- **Decision.** Applied on `etcd-safe-p9` (P9, 2026-11-25), pending the coordinator's (`remote`'s owner) review
  before landing.
- **Review** (P9, 2026-11-25, an independent `spec-reviewer`): sound, no must-fix. The new `lin` is stronger for
  the far side only for writes (for a read `□ lin ⊣⊢ □ linF`, `lin_linF` and `linF_read_lin`); every producer
  (`pend_fire`, `pend_choice`, `readNoop`, the counter client's forwarding) proves it; no `TopLevel*` text
  mentions `lin`. Applied: the elimination law `lin_acc` (the state with the abort and the commit, telescopes
  simplified; `lin_linF` now uses it), docstrings (`linF` "one-shot form", `lin`'s inner mask `∅`, "a write's
  `lin`, committed at most once" for "one-shot `lin`" in `Defs`/`Do`, `Pend`'s abort, the five dsverify kits'
  `opAU` notes now naming `linF`). Left (should-fix): an introduction law in the same plain form, so that
  `pend_fire`/`pend_choice` and `kvremote/NodeUpd` stop unfolding telescopes; `lin_mono` (counter `Shared`)
  and the two copies of `slotUpd_lin` (swiftnet `ClientOp`, epaxosnet `ClientProof`) moved into `Defs`.

## 2026-11-26: F2's and F7's proposed `NewServer.specG_dist` combined (re-review C's N1)

- **Spec.** `NewServer.specG_dist_proposed` (PROPOSED, not an axiom), written twice: F7's (P-A1,
  `Proof/.../dist/AuthServeProposed.lean`) and F2's (P-L1, `Spec/.../dist/NewServerDist.lean` on `etcd-safe-f2` @
  `54fa3c9780`), both in namespace `EtcdGrove`, so the merged branch could not even import both.
- **Defect.** F7's text had no lessor binder: its post's `E` fixes `mvccLeases E.γ` inside `NewServer` (`envAgree`
  does not fix `E.γ`), and the view is fixed before any machine runs, so no start could meet `memberUpL` or
  `memberUpOnL` at `Γ.ls mid`, and the proposed Serve was unusable in both auth modes. F2's text lacked F7's auth names.
- **Evidence.** `/shared/tmp/coord-03/rerev-f7c-report.md`, §2 N1 (`envAgree`, `InvBuild.lean:67`).
- **Proposed change.** One text, in `AuthServeProposed.lean`: F7's `γa`, `"Hγa"` (`authNamesFreshD γa` with auth on)
  and `on = true → E.authMode = .on γa`, plus F2's `γl`, `"Hlslot"` (half of `γl`'s ghost map authority at `∅` and
  `lease.lessorSlot γl`) and `mvcc.api.mvccLeases E.γ = γl`. F2's copy is deleted (`NewServerDist.lean` back to the
  current axiom's text only, its `LessorSlot` import dropped). The current `NewServer.specG_dist` is unchanged.
- **Decision.** Applied on `etcd-safe-f7` (the F2/F7 merge, 2026-11-26), as the coordinator directed; one fresh
  re-review of the merged text before it replaces the axiom (`notes/etcd-dist-f7-reviews.md`, row 20).

## 2026-11-26: one proposed `Serve_dist` (F7's), its distinct-names premise guarded (re-review C's N2)

- **Spec.** `Serve_dist_proposed.spec` (F7, `AuthServeProposed.lean`) and F2's `Serve_dist.spec_proposed`
  (`Spec/.../dist/ServeDist.lean` on `etcd-safe-f2`), both PROPOSED.
- **Defect.** Two texts for one axiom: F2's is the auth-off half of F7's (`memberUpL … Γ.kv.lm (Γ.ls mid)`, `Γ.auth =
  false`). F7's took `∀ a b, Γ.au a = Γ.au b → a = b` also for auth-off views, where `au` is never read (an auth-off
  start would have to pad it). Its docstring did not say that the tie must hold of every route serving an auth-on
  `Γ` (condition C), nor that a restarted member cannot re-serve at the same names.
- **Evidence.** `/shared/tmp/coord-03/rerev-f7c-report.md` (N2, "Limit"); `rerev-f7a-report.md` ("Condition C").
- **Proposed change.** Keep F7's text (`memberUpOnL … (Γ.au mid)` with auth on, `memberUpL` with auth off); guard the
  premise as `Γ.auth = true → ∀ a b, Γ.au a = Γ.au b → a = b`; its docstring states condition C and the restart limit
  (`lease.lessorSlot` closes once at the first `NewLessor`; `authNamesFreshD` needs the history at `[bootState]`;
  outside the no-crash line). F2's text is deleted (`ServeDist.lean` back to the current axiom only, its
  `MemberLessor` import dropped). The current `Serve_dist.spec` is unchanged.
- **Decision.** Applied on `etcd-safe-f7` (2026-11-26), as the coordinator directed; re-review with row 20.

## 2026-11-26: `readCheckedD`'s cluster-level log a committed lower bound (re-review A's N1)

- **Spec.** `readCheckedD`/`readAuthedD` (`Proof/.../dist/AuthViewDist.lean`), the success arm of the draft
  `KV_GetOn_dist`.
- **Defect.** `readAuthedD`'s prefix `L` was only `L₀ <+: L`, existential inside a pure proposition, with no
  `srvReqLogLb γR L`: the claim admitted any extension of `L₀`, uncommitted ones included. Sound (Go's success meets
  it at the member's applied prefix) but nearly empty.
- **Evidence.** `/shared/tmp/coord-03/rerev-f7a-report.md`, §2 N1.
- **Proposed change.** `readAuthedD` takes `L` as a parameter; `readCheckedD` binds it and adds `srvReqLogLb γR L`
  (as `authFloorD` and `writeCheckedD` have). `txnReadCheckedD` does not use `readAuthedD` and is unchanged.
- **Decision.** Applied on `etcd-safe-f7` (2026-11-26), as the coordinator directed.

### 2026-11-26: the main-program specs' auth premise (F7 S2, Handoff S2-5's option (a))
- **Spec.** `Spec/.../dist/server/{MainLogger,MainDeploymentLogger,MainDeployment}.lean` (and `member_boot_dist`'s `Hauth`,
  `AdequacyMember.lean`, a proof file).
- **Defect.** The premise `d.cfg.auth = false` keeps auth-on deployments out of the member's proof. Removing it outright
  leaves auth on with the revocable lease mode unprovable: `NewServer_dist` takes `lease.bootCfg lm m on`, whose auth row
  is `on = true → m = .revocable → lease.leasesNoExpiry` (`LeaseApi.lean:70`), and the specs give only `lease.runCfg lm lm`.
- **Evidence.** `notes/etcd-dist-f7.md`, Handoff S2-5, "Finding".
- **Proposed change.** Replace `d.cfg.auth = false →` by `(d.cfg.auth = true → lm = .revocable → lease.leasesNoExpiry) →`
  in the three specs, and `member_boot_dist`'s `Hauth` likewise. It is weaker than the old premise, so every caller
  (kvremote's M1 included) still discharges it.
- **Decision.** Option (a), the coordinator's (2026-11-26). **Applied** (2026-11-26, F7 S2, with `MainLogger`'s auth-on
  branch, one commit): the three specs take the new premise; `member_boot_dist`'s `Hauth` is the same, bound after `lm`;
  kvremote passes `fun _ h => nomatch h` at `lm = .none`, its statement unchanged. The full theorem (the lead's F8) must discharge `leasesNoExpiry` for authLease, as the single-process
  theorem does from its lease premises (`Spec/.../etcd/all/TopLevelRobustness.lean`, around lines 38-40 and 69-70).
## 2026-11-25: grpc `status` over its bodies: a `GRPCStatus` error is a structural `*status.Error`; `Errorf` stated for etcd's calls (status-bodies)

- **Spec.** The vocabulary in `Proof/go_etcd_io/etcd/cache/v3/Base.lean` that `status.FromError`/`Code`/`Error`'s
  specs are written in (`grpcErrMethodsOk`'s `GRPCStatus` clause, `descIs`'s and `statusCodeIs`'s third
  disjunct); `status.statusAtRaw` (`Proof/google_golang_org/grpc/status/StatusRO.lean`); `status.Errorf.spec`.
- **Defect.** (1) Unprovable over the bodies: for an error with `GRPCStatus()`, `descIs err m` and
  `statusCodeIs err c` each named a status by its own persistent WP of `GRPCStatus()`, and `FromError` calls it
  once; Iris cannot merge two WPs of one call, so no proof gives the returned status both `c` and `m` (the
  axioms claimed it, by Go's determinism). (2) `statusAtRaw` was a trusted opaque. (3) `Errorf.spec` took any
  `format` and an unowned `args`, which `fmt.Sprintf` reads (unprovable), and posted only `err ≠ nil`.
- **Evidence.** The proof attempts on `status-bodies/2026-11-25` (`FromError`, `Code`); grpc v1.84.0
  `status/status.go:96-146`, `internal/status/status.go:76-230`; `models/grpc`: `*internal/status.Error` is the
  only type with `GRPCStatus() *Status` (in the model, etcd's translated tree and the k8s code translated here).
- **Proposed change.** (1) The `GRPCStatus` case is `status.grpcStatusIs e s c m`: `e` is a `*status.Error`
  whose field `s` holds `s` read-only, and `statusAt s c m`; two agree (`grpcStatusIs_agree`), and the WP form
  follows (`status.grpcStatusIs_wp`). A strengthening of every trusted post that gives these (`status.Error`'s
  axiom, grpc's `InvGrpc*` errors), true of the model. (2) `statusAtRaw` is a definition: `s.[Status,"s"] ↦□ p`,
  `p ≠ null`, `p.[spb.Status,"Code"] ↦□ c`, `p.[spb.Status,"Message"] ↦□ m` (the read-only claim checked
  against `RawStatusProto`'s two callers in the model, which only read `GetDetails()` and `proto.Marshal`).
  (3) `Errorf.spec` is SpecPlan's: `args = nil` and `W8 37 ∉ format` (a premise its one caller,
  `checkRangeStreamRequest`, meets), and `status.Error`'s post with the format as the message (a strengthening).
  `FromError.specNE`/`Code.specNE` (an error that is no `EtcdError` value) for gRPC's robustness driver, whose
  programs have no `rpctypes` (no fact of `EtcdError.Error()`); its three proofs take them, discharging the
  premise from `statusCodeIs` (`statusCodeIs_notEtcd`).
- **Decision.** (1) #24 7175612915 (asked), (2) and the do-nothing genproto/anypb `init`s: coordinator-E,
  #24 7175520513; (3) within the user's rule (a trust-boundary spec may change when every caller still proves).
## 2026-11-25: `uuid.New.spec` takes `uuid.Assumptions`, `UUID.ID.spec` takes `isPkgInit uuid` (dsv-retire-2)

- **Spec.** `github_com.google.uuid.New.spec` and `github_com.google.uuid.UUID.ID.spec`
  (`Dsverify/Proof/github_com/imdea_software/swiftpaxos/lib/LibSpecs.lean`), the trust-boundary axioms
  `New.wp_proof`, `UUID.ID.wp_proof` of dsv-fix4 (`Dsverify/Proof/github_com/google/uuid/`).
- **Defect.** Neither is provable from uuid's translation (from its model `models/uuid`, dsv-retire-2): `New.spec`
  takes no `[github_com.google.uuid.Assumptions]`, so `New` (a `functions` value) cannot be unfolded to its
  body; `UUID.ID.spec`'s precondition is `True`, while `ID`'s body calls `(*bigEndian).Uint32` on
  `&binary.BigEndian`, which loads that global: its initialized value comes only from `isPkgInit
  encoding/binary`, reachable from `isPkgInit uuid`.
- **Evidence.** `notes/axiom-review/dsv-fix4/google-uuid.md`, last section; the translated bodies
  (`Dsverify/Code/github_com/google/uuid.lean`).
- **Proposed change.** `New.spec` gains the instance argument `[github_com.google.uuid.Assumptions]` (as
  `UUID.ID.spec` has), and `UUID.ID.spec`'s precondition becomes `isPkgInit uuid`. Their one caller,
  `client.NewClientLog.wp_proof`, has both; no top-level statement changes. Then both are proved from the
  translation and the two axioms deleted.
- **Decision.** Approved by the coordinator, 2026-11-25 (#49 step 2).
## 2026-11-26: `status.statusAtRaw` gains the read-only rest of the `*spb.Status`; `proto.Equal` (Status) (prove-statuserror)

- **Spec.** The trusted vocabulary `status.statusAtRaw` (`Proof/google_golang_org/grpc/status/StatusRO.lean`),
  through which every trusted post giving `statusAt`, `grpcStatusIs`, `descIs`, `statusCodeIs` or `statusErrOk`
  claims a read-only status; the new trust-boundary spec `proto.EqualStatus.spec`
  (`Spec/google_golang_org/protobuf/proto/EqualStatus.lean`).
- **Defect.** `status.Error.wp_proof` could not be proved over grpc's body: `grpcErrMethodsOk`'s `Is` clause needs
  `(*internal/status.Error).Is`'s `proto.Equal(e.s.s, tse.s.s)` (`internal/status/status.go:222-228`), which has
  no spec, and an honest spec of `Equal` reads every populated field (protobuf-go v1.36.12 `proto/equal.go:39-64`,
  `internal/impl/equal.go:22-133`: `Code`, `Message`, `Details` and each `*anypb.Any`'s `TypeUrl`, `Value`,
  unknown fields, then `unknownFields`), while `statusAtRaw` held `↦□` only of `Code` and `Message`: nothing
  could discharge a read permission on the rest of the target's status, and a spec without one would hide a race
  with a writer of `Details`.
- **Evidence.** The translated `Error.Is` (`Code/google_golang_org/grpc/internal/status.lean`); protobuf-go's
  `Equal`; `notes/axiom-review/proto-equal-status.md`.
- **Proposed change.** `statusAtRaw s c m` is `s.[Status,"s"] ↦□ p ∗ status.pbStatusRO p c m`: `p ≠ null`,
  `Code`/`Message` `↦□` as before, and `status.pbStatusRestRO p`, `↦□` of `unknownFields` and its bytes,
  `Details` and its elements, and each non-nil element's `TypeUrl`, `Value` (and bytes) and `unknownFields`
  (and bytes) (`status.pbAnyRO`; `anypb.Any`'s struct translated for it). Not `sizeCache` (`proto.Marshal`
  writes it) nor `state` (only atomic accesses). `proto.EqualStatus.spec`: for non-nil `p, q` with
  `pbStatusRO p c m ∗ pbStatusRO q c' m'`, `Equal` returns some `b` with `b = true → c = c' ∧ m = m'`, nothing
  about `false` or `Details`. Then `status.Error.wp_proof` is proved over grpc's body (with `codes.Code.String`
  proved over `code_string.go` and `fmt.Sprintf`), net −`status.Error.wp_proof` +`proto.EqualStatus.wp_proof`.
- **Decision.** Approved by coordinator-E, 2026-11-26 (#37 7180330705: the narrow `Equal` spec, conditions 1-5;
  7183375670: `pbStatusRestRO` in `statusAtRaw`, conditions 1-4), subject to the fresh review. The review
  (`notes/axiom-review/proto-equal-status.md`) found `Equal` panics on invalid unknown-field bytes of equal length:
  both unknown-field lists (the status's, each `Any`'s) are now `ufWire` of their schema, as the decoder leaves them.
## 2026-11-26: `grpcErrMap`'s and `grpcErrOut`'s map at `v3rpc.errKeys`; `toGRPCErrorMap_init` was false (grpcerrmap)

- **Spec.** `v3rpc.grpcErrMap` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/Base.lean`, in the package
  fact `v3rpcInit`), `v3rpc.grpcErrOut` (`InvKV.lean`), and the trust-boundary axiom `toGRPCErrorMap_init`
  (`v3rpc/Init.lean`) that gave the former.
- **Defect.** The map points-to `mp ↦$□ M` was at Perennial's interface keys (`nil` or pointers), while the
  same fact says `context.DeadlineExceeded`'s value, the struct `deadlineExceededError{}`, is a key: the post
  was unsatisfiable, and the axiom false.
- **Evidence.** `notes/axiom-review/togrpcerrormap-keys.md`; `util.go:91` (the struct key is real).
- **Proposed change.** Own the map at `v3rpc.errKeys` (the `errKeyOk` keys) in both; `togRPCError`'s lookup
  through `wp_errMap_lookup2_at`. Translate the initializer and prove it (the axiom deleted). To give the
  initializer its keys' and values' facts: `rpctypesInit` gains a last conjunct `rpctypesMapVals` (the map's
  51 values, each `statusErrOk` with its description; proved by `rpctypes`' initializer), `etcdserver/version`'s
  fact (`True`) becomes `errorsNewVars versionErrMsgs`, and `v3rpc.toml` imports `etcdserver/errors` (which
  `util.go` imports; its initializer ran only through `etcdserver`'s). Strengthenings, but the key class,
  which replaces a false statement; no top-level statement changes.
- **Decision.** Within the brief's rule for false axioms (fix the spec, record it, say so).
## 2026-11-26: `leasehttp.RenewHTTP.spec`'s post claimed `applyErrIs` of the libraries' errors (mapkeys)

- **Spec.** `leasehttp.RenewHTTP.spec` (`Spec/go_etcd_io/etcd/server/v3/lease/leasehttp/RenewHTTP.lean`), the
  trust-boundary axiom `leasehttp.RenewHTTP.wp_proof`.
- **Defect.** The post's error arm, `err ≠ nil ∗ applyErrIs err`, was claimed of every error. `RenewHTTP` passes
  some library errors on unwrapped: `proto.Marshal`'s (`*prefixError`), `http.NewRequest`'s and `Client.Do`'s
  (`*url.Error`), `io.ReadAll`'s on the body (`tls.RecordHeaderError`, a struct value, `*net.OpError`, ...),
  and the decode's behind `%w`. These are neither keys of `togRPCError`'s map (`errKeyOk`) nor leaves
  (`srvErrOk`). The map-key audit flagged this as its F2; the leaf part was found while fixing it.
- **Evidence.** `notes/axiom-review/errkeys-proto-renewhttp.md`; `server/lease/leasehttp/http.go`
  (`RenewHTTP`, `readResponse`).
- **Proposed change.** Add a third post arm, `err ≠ nil ∗ leasehttp.notLeaseNotFound err`
  (`Proof/.../lease/leasehttp/RenewErr.lean`): an error tree in which no error is or `Is`
  `lease.ErrLeaseNotFound`. This weakens the post (the old one implied it). The one consumer,
  `EtcdServer.LeaseRenew`, gets `errors.Is(err, ErrLeaseNotFound) = false` there and tries the next URL;
  every caller proves, and no top-level statement changes.
- **Decision.** Within the pre-approved class (a correction weakening a trusted post to what Go does;
  coordinator, #18, 2026-11-26).
## 2026-11-26: `proto.MarshalIRR.spec`'s error arm is false of Go (open; mapkeys)

- **Spec.** `proto.MarshalIRR.spec` (`Spec/google_golang_org/protobuf/proto/MarshalIRR.lean`), the axiom
  `proto.MarshalIRR.wp_proof`.
- **Defect.** On an invalid-UTF-8 proto3 string, the only failure, `Marshal` returns `impl.errInvalidUTF8{}`
  (the fast path) or a `*prefixError` (the reflective path), unwrapped. The post claims `applyErrIs` of it.
  The struct is no `errKeyOk` key (the map-key audit's F1), and neither error is a leaf (`srvErrOk`): both
  have `Unwrap() error`.
- **Evidence.** `notes/axiom-review/errkeys-proto-renewhttp.md`; protobuf-go v1.36.12
  `internal/impl/codec_gen.go:5041-5049`, `codec_field.go:17-21`, `internal/errors/errors.go`,
  `proto/encode.go:105-116, 198-204`.
- **Proposed change.** Either a UTF-8 premise (as `MarshalUser.spec`'s), carried by `apply.internalRaftRequestIs`
  from the decoded gRPC requests and the auth store's names; or `srvErrOk` widened to non-leaf errors (grpc's
  `status.FromError` spec walking `Unwrap`), with `errInvalidUTF8` translated as its struct and added to
  `errKeyOk`. Widening `errKeyOk` alone, the audit's preferred fix, leaves the post false. Until one of these
  lands, only the docstring is corrected: it said every protobuf error is a pointer.
- **Decision.** Open: reported to the coordinator (#18). Each fix is larger than a key-class correction.

## 2026-11-26: `Txn_CommitOn_dist`'s write arm refuses nested transactions (F7 S11)

- **Spec.** `Txn_CommitOn_dist.spec` (`Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/TxnCommitOnDist.lean`),
  the interim axiom `etcd_dist.authd.Txn_CommitOn_dist.wp_proof`.
- **Defect.** The pre takes `TxnModel.plain b.model` (no nested `OpTxn`) for both arms. `examples/etcd/auth`'s T4
  (`t.Then(OpTxn(nil, [OpPut(c/who/t3, "vt")], nil)).Commit()`, `t4M`) is a writing transaction with a nested
  `OpTxn`, so `Work.wp_proof_dist` cannot call `Commit` through the contract and took
  `then_commit_nested_refusedD.law` as a hypothesis (`notes/etcd-dist-f7.md`, "Handoff W-3").
- **Evidence.** The in-process contract it mirrors, `client.client_txn_on` (`Proof/go_etcd_io/etcd/client/v3/ResultsOn.lean`),
  has no plainness premise: its write arm (`client.txnUpdAtOn`, `KVServiceOn.lean`) takes
  `txn.txnPlain t ∨ (ρ.kv.lm = .revocable ∧ txnPlainL t)`, `txnNoZeroEnd t` and `txnNestOk t`, with nested
  transactions (`notes/txn-nested.md`); the in-process T4 (`then_commit_nested_refused`) is proved through it. etcd's
  server checks a nested transaction's operations (`checkTxnReqsPermission`), and `writeCheckedD`/`irrTxn` already
  cover nested operations.
- **Proposed change.** Drop `TxnModel.plain b.model` from the shared pure premise (a read-only transaction is flat
  anyway, `txnReadonly_plain`) and add `txnNestOk (txnWireOf b.model)` to the write arm: the write arm's condition
  becomes `client.txnUpdAtOn`'s. Everything else unchanged. Callers that passed `TxnModel.plain` get `txnNestOk`
  from `txnNestOk_of_plain`.
- **Decision.** Pending review: reviewed SOUND (`notes/axiom-review/f7-txn-nested-review.md`, Go tests in
  `notes/axiom-review/f7-txn-nested-gotest/`, 22 cases on 3 members); the lead's approval open.
## 2026-11-26: grpc's health specs take their package's `isPkgInit` (grpc-health)

- **Spec.** `health.Server.SetServingStatus.spec` (`Spec/google_golang_org/grpc/health/`) and
  `grpc_health_v1.RegisterHealthServer.spec` (`Spec/google_golang_org/grpc/health/grpc_health_v1/`),
  until today the axioms of their `wp_proof`s (`health.NewServer.spec` is unchanged).
- **Defect.** Neither premised its package's `isPkgInit`, which the proofs over the real code need:
  `SetServingStatus` takes the server's lock (Perennial's `RWMutex.wp_Lock_guard` takes `sync`'s), and
  `RegisterHealthServer` reads `Health_ServiceDesc`, which the package's fact (`healthDescs`) describes.
- **Evidence.** The proofs (`Proof/google_golang_org/grpc/health/`); `health/server.go`,
  `health/grpc_health_v1/health_grpc.pb.go` (grpc v1.84, `models/grpc`).
- **Proposed change.** Premise `isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.health`
  (`SetServingStatus`) and `pkg_id.google_golang_org.grpc.health.grpc_health_v1`
  (`RegisterHealthServer`). The posts are unchanged. Every caller discharges it with `iPkgInit` from
  `v3rpc`'s `isPkgInit`: `v3rpc.Server` and `v3rpc.healthNotifier.startServe`. No top-level statement
  changes.
- **Decision.** Within the approved class (a premise every caller discharges; the user, 2026-11-21).
- **Decision.** Open: reported to the coordinator (#18). Each fix is larger than a key-class correction. Fixed 2026-11-26 by nonleaf-status-errs (next entry).
## 2026-11-26: `proto.MarshalIRR.spec`'s error arm made true (nonleaf-status-errs)

- **Spec.** `applyErrIs` (`Proof/.../etcdserver/apply/Base.lean`), and with it the error arm of `proto.MarshalIRR.spec`;
  `errKeyOk`.
- **Defect.** The entry above: Go's invalid-UTF-8 errors are neither leaves (`srvErrOk`) nor, for
  `errInvalidUTF8{}`, keys (`errKeyOk`).
- **Evidence.** `notes/axiom-review/nonleaf-status-errs.md` (protobuf-go v1.36.12 file:line; etcd `util.go:98-108`).
- **Change.** `applyErrIs`'s third conjunct `srvErrOk` → `srvErrOk ∨ notCtxTree` (no context error, the shape of
  `leasehttp.notLeaseNotFound`, shared as `errors.noMatchTree`): `togRPCError` passes on only context errors, so a
  `notCtxTree` error never reaches grpc's server as it is. `errInvalidUTF8` translated as its struct
  (`impl.toml`), and `errKeyOk` gains `errInvalidUTF8{}`. Posts that give `applyErrIs` weaken; the axioms whose
  preconditions hold contracts posting it are checked against Go one by one in the review note. `statusErrOk`,
  `srvErrOk` and their receivers are unchanged; no UTF-8 premise.
- **Decision.** Design (2) approved by the dsverify-net lead and coordinator-E (2026-11-26, in place of widening
  `statusErrOk`); independent axiom review pending before landing.
## 2026-11-26: the stream stubs' `NewStream` error arm without `streamErr`; `NewStream` interceptor-generic (phase7-s3-interceptor)

- **Spec.** `watchClient.Watch.spec`, `leaseClient.LeaseKeepAlive.spec` (`Spec/go_etcd_io/etcd/api/v3/etcdserverpb/`)
  and the two that pass the lease stub's error on, `retryLeaseClient.LeaseKeepAlive.spec`, `lessor.resetRecv.spec`
  (`Spec/go_etcd_io/etcd/client/v3/`): the `nil`-stream arm's `cliStreamErr err`. And the trust-boundary
  `grpc.ClientConn.NewStream.spec` with the axiomatized `streamIcMdIs`/`streamMdOk` (`InvDial.lean`).
- **Defect.** (1) `cliStreamErr` holds `streamErr err` (an error tree for every `errors.Is` target). etcd's stream
  interceptor (`retry_interceptor.go:117-157`) returns two errors of its own: `getToken`'s (its post `clientErrOk`:
  `clientErr`, `statusErrOk`, `errCellOk`; so are `authClient.Authenticate`'s and `etcdInterceptorOk`'s) and
  `status.Errorf(codes.Unimplemented, …)` (`max > 0` on a client stream; reachable: a call's `withMax(n)`). A
  `*status.Error` has an `Is` method, whose spec `statusErrOk`'s `grpcErrMethodsOk` gives only at a target with a
  `descIs`, so no fact gives `streamErr` of either at every target: the axiom asserted it, and no proof of the
  interceptor can supply it. (2) `withVersion`'s axiom gives the API version as `∃ v`, so an interceptor over a
  streamer that states the stream specification only at the actual attempt's metadata cannot give the stubs' post
  (the specification at every metadata `clientAttemptMd` admits, every `v`).
- **Evidence.** The only consumers of the arm: `watchGRPCStream__openWatchClient.lean:160` (keeps `statusErrOk`,
  uses `cliStreamErr_closeErrOk`: `errCellOk`, `statusErrOk`) and `lessor__resetRecv.lean:174` →
  `lessor__recvKeepAliveLoop.lean:738` (`⟨%Hne, #Hse, -⟩`): neither reads `streamErr`. For (2): the registration
  (`grpcStreamSvcAt`, `InvGrpcWire.lean:505`) holds `□ ∀ md γ, spec₀ md γ (dn₀ md γ)`, and the stream's content is
  the table's `dn₀ md γ`, so the specification holds at every metadata.
- **Change.** (1) The arm becomes `cliOpenErr err` (`InvGrpcStreamer.lean`: `cliStreamErr` without `streamErr`; the
  stream's own operations keep `cliStreamErr`). (2) `NewStream`'s axiom restated interceptor-generic (WP form, as
  `Invoke`'s and SpecPlan's): the connection's stream interceptor over grpc's streamer, whose contract
  `grpcStreamerOk` (trusted text) is the old post at no interceptor with the stream specification at every address
  and metadata; `streamIcMdIs` (axiom) and `streamMdOk` deleted; the old form at no interceptor is the theorem
  `NewStreamNoIc_of`, at etcd's interceptor `etcdNewStream_of` (over the proved `Client.streamClientInterceptor`).
  `filterCallOptions.spec` generalized (a retry option's closure meets any persistent `A`; `callOptsOk` is `A :=
  retryApplyOk`). No top-level statement changes.
- **Decision.** (1) option (a) and (2) decided by the user (through the coordinator, 2026-11-26); (2) with an
  independent axiom review before landing (`notes/axiom-review/s3-interceptor.md`).

## 2026-11-27: B2 raft statements, round 2 (antithesis parity B2, #33)

- **Spec.** `stepTypes`, `RawNode.Ready.asyncForm`, `ownRawNodeAt` (`RawNodeAt.lean`), `ownRawNodeAt_ownRawNode.law`,
  `NewRawNode.restartAtSpec`/`restartAtApiSpec` (`Proof/go_etcd_io/raft/v3/`), the Sim's `RestartR` (`Sim/Stmts.lean`).
- **Defect.** (i) `stepTypes md` put `MsgStorageAppendResp`/`MsgStorageApplyResp` under `RawNode.Step.form`, whose post
  keeps `capplied` and gives no effect for a type without `mtypeOf` (vacuous `%Hend`). (ii) `ownRawNodeAt`'s `%Hasync`
  was `asyncStorageWrites = false` at every scope, so a spec over `rawNode γ md` at `md.async = true` had an
  unsatisfiable node. (iii) the Sim's `RestartR` did not give the restarted node's empty read queue (design §7 Q8).
  (iv) E1: `asyncForm` gave a non-leader's early messages `isRaftMsg` only through the write's enter.
- **Evidence.** (i) `RawNodeAbsSpecs.lean` (`Step.form`'s `%Hend`); (ii) `RawNodeAt.lean`; (iii) `restartR_rd` (rfl);
  (iv) `isMessage` (`Protocol/GhostState.lean`): only a vote request (`isCamp`), a granted vote (`isVote`) and an
  accepting acknowledgement (`isAcked`) rest on promises the write enters; every outbox site that queues a message
  behind the fragments (`Protocol/Refinement.lean`) is of those three types.
- **Change.** (i) the storage acknowledgements out of `stepTypes` (they are `RawNode.StoreAck.form`'s). (ii) `%Hasync`
  is `asyncStorageWrites = scAsync sc` (`md.async` in the scope, `false` outside); `ownRawNodeAt_ownRawNode.law`,
  `restartAtSpec sc` take `scAsync sc = false`, `restartAtApiSpec` `md.async = false` (the async restart is
  `restartAtApiSpecAsync`). (iii) `RestartR` gives `r0.p.rd.pend = []`. (iv) `asyncForm`'s post gains
  `"#Hearly" ∷ [∗list] q ∈ ms, ⌜q.st.msg.Type' ≠ MsgVote⌝ -∗ isRaftMsg γ id q.st`; the ghost's `outMsgOk` lets only a
  `PendTy` message (vote, granted vote, accepting acknowledgement) wait for the fragments (`ownRaftGhost_early_outbox`).
- **Decision.** (i)-(iii) lead-approved; (iv) option (b), the coordinator's decision (2026-11-27).
- **Addendum (the harness's asks, lead 2026-11-27).** `asyncForm`'s `%Hout` gains `∀ q ∈ ms, q.st.msg.Type' =
  MsgVote → la.isSome` (a campaign changes the term and vote, so its `Ready` has a non-empty hard state differing
  from `prevHardSt`: `needStorageAppendMsg`); new `RawNode.BasicStatus.form`/`.apiSpec` (the hard state handed
  out the node's term, vote and commit; the role `roleProto`'s). Statements, not yet proved.

## 2026-11-27: B2 raft round 3, (B) the async restart (antithesis parity B2, #33)

- **Spec.** `NewRawNode.spec` (`Spec/go_etcd_io/raft/v3/NewRawNode.lean`), `rawNodeAt` (`InvBoot.lean`),
  `NewRawNode.restartAtSpec`, `NewRawNode.restartAtApiSpec`, `NewRawNode.restartAtApiSpecAsync`.
- **Defect.** `NewRawNode.spec` took `cv.AsyncStorageWrites' = false` and its post's `rawNodeAt` fixed the node's
  `asyncStorageWrites` at `false`, so no restart spec covered an async node (`restartAtApiSpecAsync` unprovable);
  `restartAtApiSpec` took `md.async = false`.
- **Evidence.** `NewRawNode` copies `Config.AsyncStorageWrites` into `rn.asyncStorageWrites` and reads it nowhere
  else (`rawnode.go:51`); the proof's `%Hasync` is that copy (`NewRawNode.lean`).
- **Change.** `rawNodeAt … s (async : Bool := false)` (`%Hasync` `= async`); `NewRawNode.spec` without the
  premise, its post's `rawNodeAt … cv.AsyncStorageWrites'` (a strengthening); `restartAtSpec sc` takes
  `cv.AsyncStorageWrites' = scAsync sc` in place of `cv.AsyncStorageWrites' = false` and `scAsync sc = false`;
  `restartAtApiSpec` takes `cv.AsyncStorageWrites' = md.async`, without `md.async = false` (a strengthening:
  the old premises imply it); `restartAtApiSpecAsync` deleted (now `restartAtApiSpec`). `ownRawNode` unchanged:
  the restart builds `ownRawNodeAt` from `rawNodeAt` directly, and `ownRawNode` stays node.go's synchronous node.
- **Decision.** Lead-approved (B) (b2raft3, 2026-11-27).

## 2026-11-27: B2 raft round 4, (C) the slot queue and `asyncForm` restated (antithesis parity B2, #33)

- **Spec.** `RawNode.Ready.asyncForm` (`RawNodeAbsSpecs.lean`); the slot ghost (`Protocol/GhostState.lean`:
  `slotBody`, `slotFree`, `pendBatch` bodies; new `slotTail`, `slotHeadW`, `pendBatchAt`, `SlotEnt`, `virtL`,
  `QChain`, `SlotOk`); internal lemma statements `raft_enter_core`, `slot_bump` (`Protocol/Enter.lean`).
- **Defect.** `slotBody` held one batch per generation: the cut needed `slotFree g`, which only *enter* gave back,
  so an async client could not ask for the next `Ready` before the previous write was entered (their rawnode
  driver does: `AsyncStorageWrites`). `asyncForm` took `rs.steps = []` and `rs.unpersisted = []` for the same reason.
- **Evidence.** raft's async `acceptReady` hands out a `Ready` whatever is in flight (`rawnode.go` `acceptReady`,
  no `stepsOnAdvance` check in async mode); the storage thread writes the appends in order.
- **Change.** The slot keys `(generation, sequence number)`: entered below a head, the queue `Q` (a chain from the
  entered maps), the next cut's place (`SlotOk`); `slotFree g = ∃ n, slotTail g n ∗ slotHeadW g n`, `pendBatch g =
  ∃ n, pendBatchAt g n ∗ slotHeadW g n ∗ slotTail g (n+1)` (same meaning for a synchronous client).
  `nodeVacantA`, `raftState`, `ownDurGhost`, `durPers`, `raftIdSlot`, `raftArmed` and the statements of
  `raft_enter`, `raft_crash_enter`, `ownRaftGhost_cut`, `raft_stop`, `raft_crash`, `raft_arm`, `raft_restart`,
  `raft_start_boot` unchanged (text). New queue forms `ownRaftGhost_cutQ`, `raft_enterQ`, `raft_crash_enterQ`.
  `asyncForm`: pre `slotTail γ id g n` (not `slotFree`), premises `rs.steps = []`, `rs.unpersisted = []` dropped;
  post `steps` unchanged (async `acceptReady` queues nothing for `Advance`), `unpersisted := rs.unpersisted ++ es`;
  only with an append message (`la.isSome`, the lead's decision; `needStorageAppendMsg`, `rawnode.go:200`: entries,
  a non-empty hard state, a snapshot or `msgsAfterAppend`) a batch is cut: `slotTail γ id g (n+1)` at once,
  `dur := readyDurable …`, `Henter` on `slotHeadW g n` giving `slotHeadW g (n+1)`, conjoined (`∧`) with its crash
  form (`raft_crash_enterQ`: `crashed`, the arm's token kept); without one `slotTail γ id g n` back, `dur`
  unchanged, `W = rs.bw` and every message's `isRaftMsg` at once; the responses `rsp ++ ack ++ apr` owned
  by `readyRespOwn` (a self-addressed one whole, `msgPtsCC … (DFrac.own 1) DFrac.discard … ∗ ⌜c.model = st ∧
  c.csUfNil⌝`, as `RawNode.Step`/`StoreAck` take it; to a peer frozen as before).
- **Decision.** Lead-approved design (b2raft3/slot-design.md); asyncForm's response form the lead's ask (D).

## 2026-11-28: B2 Sim round 25, `antSim_readyS_in.stmt` (antithesis parity B2, #33)

- **Spec.** `antSim_readyS_in.stmt` (`Sim/StmtsB2.lean`); the split write's first part renamed
  `antSim_readySplit_in.stmt` (B2.5, unused, text unchanged).
- **Defect.** The name `antSim_readyS_in` held the split write's first part (B2.5 scope); the sync drain needs
  the plain sync `ready` over `AntSimD`, which no statement gave.
- **Evidence.** `node.go` drain's non-`-parallel` `Ready` arm reports one `ready` (B 439-447) per `Ready`
  (split off in B2, `scopeSplit = false`).
- **Change.** `antSim_readyS_in.stmt`: B1's `antSim_ready_in` over `SimPreD`/`SimStepD` at `msk ≤ mskB2`,
  premises `R.md.async = false`, `R.drv.batch = false`, `(V n).mems = []`, `(V n).parts = []`,
  `¬ (R.drv.parallel = true ∧ rd.role = .leader)`, `rd.snap = none`, and `LogTermsLe r₁.p` (raft's log terms
  at most its term at the `Ready`'s state: the harness's `rawNode_logTerms`; a follower's store has no other
  source of it); event without the snapshot argument. Proved (`Sim/ReadyS.lean`, std axioms).
- **Decision.** The Antithesis lead (zeldovich-proving-3, track b2), 2026-11-28: shape approved (Sim r23);
  the `LogTermsLe r₁.p` premise reported for approval with the proof.

## 2026-11-28: B2 Sim round 27, batching staged to B2.5 (`mskB2`, `b2Scope`, `DrainB2`; antithesis parity B2, #33)

- **Spec.** `mskB2`, `mskB25` and the batch kinds' statements (`antSim_{batchEnd,note,noteQ,readyB,flush,net,made,
  sendB}_in.stmt`, `Sim/StmtsB2.lean`); the harness's `b2Scope` and `DrainB2` (`HarnessDur.lean`), `inMask_b2_of`
  (`RunInMaskB2.lean`).
- **Defect.** The batch kinds' statements are false as written (Sim r26's F1, F2, F3, F5: a batch's messages are raft's
  at several states; batch GC; the net premise; `EffTerm` after a batch's first vote request), and their invariants
  (`OutOkB`, `BatchMemsOk`) are not designed (`notes/antithesis-b25-plan.md`).
- **Evidence.** The counterexamples of `notes/antithesis-b25-plan.md` (Sim r26), checked against `check/binding.go`.
- **Change.** `mskB2.batch := false`; `mskB25 := { mskB2 with md.async := true, batch := true, split := true }`; the
  batch kinds' statements at `msk ≤ mskB25` (at `mskB2` they would hold vacuously). Harness: `b2Scope` drops
  `Batch' := true` (`InScope b2Scope m` then gives `m.Batch' = false`); `DrainB2 += mode.Batch' = false` (appended;
  B2.5 drops it); `inMask_b2_of` takes `R.drv.batch = false` (from `DrainB2` in `inMask_b2_run`). Theorems over
  `msk ≤ mskB2` only get weaker; `RunCluster.specB2`'s scope (`InScope b2Scope`) narrows to unbatched modes.
- **Decision.** Coordinator-E, 2026-11-28 (B2 lands `_durable` with Batch, Async and Split staged to B2.5), relayed by
  the Antithesis lead (zeldovich-proving-3, track b2), 2026-11-28. No axiom, no top-level premise.

## 2026-11-28: B2 harness round 25, `OkB2`, `drainDeadB2`, `node.drain.batchB2` (antithesis parity B2, #33)

- **Spec.** `DrainIterB1.OkB2` (`DrainB2Phases.lean`), `drainDeadB2` (`DrainB2Tail.lean`), `node.drain.batchB2.stmt`
  (`DrainB2Enter.lean`).
- **Defect.** `drainAdvanceB2.stmt` was unprovable from them: (P1) `ReachIn.advance` at the iteration's end needs
  `DrainBy v.byE`, which `OkB2`'s `ByOkB2` does not give (`"batch"` is a `ByOkB2` but no drain's `by`) and
  `drainMidB2` keeps no `ReachIn`; (P2) in the dead arm `tailE` still calls `rn.Advance`, whose premises (no queued
  `MsgPreVoteResp` at pre-vote off; `undecFree` of the delivered entries) need the frozen view's queue and state the
  `Ready`'s and the iteration's facts, which `drainDeadB2` did not pin.
- **Evidence.** `node.go` `drain`: `n.reads(rd)`, `n.applyCommitted`, `n.rn.Advance(rd)`, `sent` run whether or not a
  fuse burnt out on the way.
- **Change.** (P1) `OkB2 += AntSim.DrainBy I.v.byE` (last conjunct; produced at the loop head from its `ReachIn`,
  `drainBy_of_reachIn`). (P2) `drainDeadB2`'s pure `+= v.qs = I.qs ∧ v.r = AntSim.accepted I.r ∧ I.OkB2 γ.toAntNames j`
  (produced by `drainMidB2_open`'s dead closer from `drainMidB2`'s pure). Batching staged to B2.5 (the Sim r27 entry
  above): `node.drain.batchB2` proved vacuously (`DrainB2`'s `mode.Batch' = false`), `node.drain.wp_proofB2` no longer
  takes it. With these, `drainAdvanceB2 : drainAdvanceB2.stmt` is proved (`DrainB2AdvWp.lean`, std axioms).
- **Decision.** The Antithesis lead (zeldovich-proving-3, track b2), 2026-11-28 (P1, P2 approved; the batch staging
  coordinator-E's). Strengthenings of premises whose only producers are the harness's own proofs; no axiom.

## 2026-11-28: B2 harness round 25, `RawNode.Ready.form`'s `#HearlyX` and `drainPreB2` (antithesis parity B2, #33)

- **Spec.** `RawNode.Ready.form` (`Proof/go_etcd_io/raft/v3/RawNodeAbsSpecs.lean`, the sync `Ready`'s post);
  `drainPreB2` (`DrainB2Phases.lean`).
- **Defect.** `drainSyncB2.stmt` was unprovable: a reported (writing) non-leader `Ready` with a forwarded
  `MsgTransferLeader` must announce (`antSim_readyS_in`, `ReadyOutP`) before `saveDisk`, which needs the transfer
  messages' `XPendOk`, i.e. raft's certificate (`isRaftMsg`); the sync post gave it only through the write's enter
  promise (`Henter`, fired at `saveDisk`: firing it earlier leaves the durable ghost ahead of the disk at a kill) or
  through `Hlead` (leaders only).
- **Evidence.** Raft's facts of a transfer message (`isRaftMsg`: shape, origin, `xfW`'s leader/ack witnesses) read
  only the queue's records, not the unwritten durable state (`isRaftMsg_of_noModel`); the async form already hands
  such messages out at once (`asyncForm`'s `#Hearly`).
- **Change.** `RawNode.Ready.form`'s post `+= "#HearlyX" ∷ ([∗list] q ∈ ms, ⌜(xmsgOf q.st).isSome⌝ -∗ isRaftMsg γ id
  q.st)` (a strengthening of a raft post, proved: `ownRawNodeReadyS_xcerts`, `isRaftMsg_of_noModel` in
  `RawNode__ReadyAbs.lean`; part copies regenerated); `drainPreB2 += [∗list] q ∈ I.ms, ⌜(xmsgOf q.st).isSome⌝ -∗
  isRaftMsg γ.raft.raftNames (AntSim.nodeId j) q.st` (produced in `node.drain.wp_proofB2` from `#HearlyX`).
- **Decision.** The Antithesis lead (zeldovich-proving-3, track b2), 2026-11-28 (confirmed by coordinator-E); a
  strengthening of a raft post, no new axiom.
## 2026-11-28: B2 Sim round 27, F4: the restart facts (`UndoRevD`, `NetUndoOk`), `NodeView.boot`, `antSim_bootR_in.stmt` (antithesis parity B2, #33)

- **Spec.** `UndoBindOk` and `NetOkD` (`Sim/StmtsB2.lean`, both in `AntSimD`); `NodeView.boot` (`Sim/Stmts.lean`);
  `antSim_bootR_in.stmt`.
- **Defect.** (F4, Sim r26) `AntSimD` does not give the binding's state after `Boot`'s revert to an unmade write's undo record
  (B 170-181): the revert lowers `currentTerm[n]` to the undo term and removes the write's facts and votes, so `NetOkD`'s sync
  clause, `BindingOkM`'s per-node clauses (commit recorded, confirmation a prefix, leader records, the vote recorded) and the
  facts other nodes rely on are not implied. (Sim r27) `antSim_bootR_in.stmt` is false as written: `NodeView.boot` kept the
  stopped process's drain fields, so a node killed mid-drain (`pend = [hb]` of a leader) boots a follower with a pending
  heartbeat (`PendOk .heartbeat` false), and `told = true` contradicts `Boot` clearing `pending[n]`; and the boot view's
  `NodeFactsD` needs the restarted log's terms within its term (`LogTermsLe`), which nothing gives for the undo branch.
- **Evidence.** The binding's `Boot` (B 162-194, `Tla/Binding.lean` `State.boot`); `node.start` resets a node's fields.
  Several unmade undo records can coexist (parallel nodes), so the facts are stated over `EffTerm` and compose.
- **Change.** `UndoBindOk += UndoRevD N S`: per unmade undo record `u` of `j` (`UndoRevOk`): `u.term ≤ currentTerm[j]`; its
  commit recorded in `termLen` at a term `≤ u.term`; `u.confirmed` a prefix of its term's leader log over the reverted log
  (`revLog`) and either empty, at a term `ledLog` has, or below every `EffTerm`; `j`'s leader records `≤ u.term`; `u`'s vote
  recorded in `votes \ u.votes`; `u.votes` are `j`'s; `u.msgs` are `j`'s acks or `j`'s vote requests above `u.term`; and,
  globally, a vote for another node `i`, or a grant to `i`, at a term `≤ EffTerm(i)`. `NetOkD += NetUndoOk`: a message from a
  node with an unmade undo record `u` is `PreTermKeep` or of a term `≤ u.term` (the approved source clause). The lead's
  literal conjunct `BindingOkM (revertS S j u)` is replaced by these per-record facts, from which it is a lemma (lead's
  preference, 2026-11-28). `NodeView.boot` also clears `qs`, `pend`, `xpend`, `ce`, `rpend`, `cause`, `xcause`, `told`,
  `jobs`, `ajobs`, `parts`. `antSim_bootR_in.stmt += LogTermsLe r0.p` (the harness's `rawNode_logTerms` at the restart).
  Re-established in every B2 step over `AntSimD` (kill, GC, recv/readreq/read, memP, writeP, wroteP, applyD, quietP,
  noReady/silent, sendD, sendXD, readyS, batchEnd); the internal step records gained fields (`SendOk.grantV`,
  `ReadyOk.pvotes/mvote/lterm/vcause`, `WriteOk.pvotes`, `MemOk.lundo`; the `OnDisk` evaluations return `pre.votes`). A
  `-parallel` win's leader record needs the winner's undo term at its term: from its quorum's other voter's grant (`3 ≤ K`,
  `hKpar`) and the grants' `EffTerm` bound (`win_effTerm`). (Sim r27, same spirit) `UndoRevOk` also keeps the record's kept
  prefix within the log (`u.keep ≤ Len(log[j])`: `Boot`'s `SubSeq(log[n], 1, keep)` is defined, B 171), from `OnDisk`'s
  `pre` (`PreOk += keep ≤ Len(L1)`). Proved: `antSim_bootR_in_len` (`Sim/BootR.lean`, std axioms) is `antSim_bootR_in.stmt`
  with the premise `a ≤ d.log.length` (raft's `applied ≤ lastIndex` at the restart; `Boot` checks `a ≤ Len(log)`, B 184,
  and nothing in `AntSimD` bounds a commit by the log's length): PROPOSED for the statement (or for `RestartR`), not yet
  approved.
- **Decision.** The Antithesis lead (zeldovich-proving-3, track b2), 2026-11-28 (F4 approved; `NodeView.boot` reset and the
  `LogTermsLe r0.p` premise approved; the lemma form preferred). No axiom, no top-level premise.

## 2026-11-28: B2 harness round 27, `downInvB2`'s thread token, `antClusterB2`'s `DrainB2` (antithesis parity B2, #33)

- **Spec.** `downInvB2` and `antClusterB2` (`HarnessDur.lean`), hence `Cluster.restart.spec`, `Cluster.run.specB2`.
- **Defect.** (harness r26) `Cluster.restart.spec` was unprovable: `nodesWg` is a `sync.tokJoin` without lending
  (`L = False`), so `nodesWg.Add(1)` takes the restarter's thread token into the new slot and `go` gives back one,
  but both the restarter's post and the new goroutine's `Cluster.run.specB2` pre need one. And `Cluster.run.specB2`
  needs `DrainB2 γ.scope γ.mode`, which `antClusterB2` (only `InScope`) did not give the restarter.
- **Evidence.** `sync.tokJoin.WaitGroup.wp_Add_of` (pre `threadTok`), `wp_fork_tok_self` (one token, to the forking
  thread), `wp_Done_of` (post `threadTok`: the slot's).
- **Change.** `downInvB2`: a down node's deposit is `(∃ v, nodeOwnB2 c γ j ns[j]! v .down) ∗ threadTok` (the dying
  goroutine deposits its own token before `Done`, which returns the slot's; `Cluster.run.specB2`'s text unchanged).
  `antClusterB2 += ⌜DrainB2 γ.scope γ.mode⌝` (last conjunct; established at `RunCluster` from `drainB2_of_inScope` at
  `b2Scope`); `antClusterB2_drainB2` (`HarnessReportB2.lean`) reads it. The specs that take `⌜DrainB2 …⌝` separately keep
  it (not dropped: their proofs and callers would change, not mechanically). New, cluster-free restatements
  `Cluster.pick.specB2`, `Cluster.running.specB2` (B1's text over `antClusterB2`, `nodeROB2`).
- **Decision.** The Antithesis lead (zeldovich-proving-3, track b2), 2026-11-28 (token deposit and `DrainB2` in
  `antClusterB2` approved). No axiom, no top-level premise.
## 2026-11-28: B2 Sim round 28, `antSim_bootR_in.stmt` += `a ≤ d.log.length` (antithesis parity B2, #33)

- **Spec.** `antSim_bootR_in.stmt` (`Sim/StmtsB2.lean`).
- **Defect.** `Boot` checks the reported applied index within the restarted log (`a ≤ Len(log)`, B 184); nothing in
  `AntSimD` bounds it (a commit is not bounded by the log's length there), so the statement without it was unprovable.
- **Evidence.** Sim round 27: `antSim_bootR_in_len` proves the statement with the premise (std axioms).
- **Change.** The premise `a ≤ d.log.length` (raft's `applied ≤ lastIndex` at the restart, which the harness supplies),
  after `LogTermsLe r0.p`; `antSim_bootR_in : antSim_bootR_in.stmt := antSim_bootR_in_len` (`Sim/BootR.lean`).
- **Decision.** The Antithesis lead (zeldovich-proving-3, track b2), 2026-11-28 (decision 1 of Sim round 28).
## 2026-11-28: B2 harness round 29, `antClusterB2` += `raftStaticB2` (antithesis parity B2, #33)

- **Spec.** `antClusterB2` (`HarnessDur.lean`).
- **Defect.** `Cluster.run.specB2`'s death path must deposit the killed node's `nodeOwnB2 … .down`, whose `restartRaft`
  asks for `confAt γ.raft 0 (simple voters0)`, the cluster with its receipts' fit, `¬ clusterNoSnap`, no trace hook, no
  `MaxData`, the boot log's length and `reCfg = voters0`; the started node's state and `antClusterB2` held none of them
  (`NewRawNode` consumed `nodeDownRaft`'s).
- **Evidence.** Harness round 28 (blocker 3): no resource of the started node or the cluster gives them.
- **Change.** The persistent `raftStaticB2 γ` (those facts) as a conjunct of `antClusterB2`, just before `⌜DrainB2 …⌝`;
  `antClusterB2_static`. Its introduction (at `RunCluster`) from `nodeDownRaft`'s, which hold them for every node.
- **Decision.** The Antithesis lead (zeldovich-proving-3, track b2), 2026-11-28 (blocker 3 approved). No axiom, no
  top-level premise.

## 2026-11-28: B2 Sim round 28, the unwritten vote at `ready`: `GlobalOkV`, `VotesCur`, `antSim_readyS_in.stmt`, `antSim_enterD_in.stmt` (antithesis parity B2, #33)

- **Spec.** `SimPreD`/`SimStepD` and the B2 statements taking `GlobalOk` directly (`Sim/StmtsB2.lean`: kill and the B2.5
  reportless ones; `antSim_quietP_in`, `antSim_noReadyD_in`, `antSim_silentD_in`, whose texts are the harness's
  `DrainB2Sync` laws); `UndoRevD`, `UndoRevOk` (in `AntSimD`); `antSim_readyS_in.stmt`; new `antSim_enterD_in.stmt`;
  the harness's `antOpenB2` (`HarnessDur.lean`).
- **Defect.** `antSim_readyS_in.stmt` took `ReadyFacts G (nodeId n) r₁`, whose vote conjunct the harness cannot give:
  raft mints `isVote` only at the `Ready`'s enter, which under B2 fires after the `ready` report (a kill between them
  leaves the binding's vote, which `Boot`'s revert removes, B 206, never certified); and `GlobalOk`'s `S.votes ⊆ G.votes`
  is false in that window.
- **Evidence.** Harness round 26 (`drainSyncB2` blocked); binding B 316-326, 410, 162-206 (`check/binding.go`).
- **Change.** (Lead's direction 2, as implemented.) `GlobalOkV R S V net G := GlobalOk R (certPart V S) net G`: `GlobalOk`
  but for each node's vote as its view's disk holds it (`diskVote V j`, the vote of the last `Ready` the binding took).
  Keyed on the view's disk rather than on the undo record (the lead's (b)), because an undo record ends at the first
  `send`/`apply`/`wrote` or the next `ready`/`write`, each of which would then need the vote certified as a new premise;
  the disk changes only at `ready` (and a leader's `write`, same term and vote, and `boot`), so only `ready` needs one.
  `SimPreD`/`SimStepD` and the statements taking `GlobalOk` take `GlobalOkV`. `UndoRevD += VotesCur N S` (a node's
  recorded votes at most its term, at its term its vote, which is nonempty) and `UndoRevOk += ` the record's node's other
  recorded votes at most the undo term, at it the undo vote: what makes an exempt vote the only one of its voter at its
  term (`OneVotePerTerm`) and what the revert keeps. `antSim_readyS_in.stmt`: `ReadyFacts G (nodeId n) r₁` replaced by
  `ReadyFactsNV G (nodeId n) r₁` (`ReadyFacts` without the vote) and `DurVoteIn G (nodeId n) (V n).dur` (the disk's vote
  before the `Ready` certified: raft's `rawNode_vote` over the durable state; the lead's (a), "r₁'s vote certified when it
  is the disk's", does not suffice: a `Ready` that changes the term or vote leaves the old disk's record in `S.votes`
  without its exemption). `antSim_enterD_in.stmt` (new, reportless): raft's facts grown by votes keep `SimPreD` (the
  binding and the views do not move: `GlobalOkV` already exempts the disk's vote). Proofs: the steps over `GlobalOk` at
  `plusG V G` (`Sim/PlusG.lean`: raft's facts with the disk votes, the clashing raft votes dropped; `simStepD_adapt`), a
  reported `Ready` keeps a nonzero vote at the disk's term (`Sim/KindVote.lean`). Harness: `antOpenB2` holds `GlobalOkV`.
- **Decision.** The Antithesis lead (zeldovich-proving-3, track b2), 2026-11-28 (direction 2 of Sim round 28; the
  disk-keyed exemption with `GlobalOkV`, the `VotesCur`/`UndoRevOk` conjuncts and readyS taking `ReadyFactsNV` +
  `DurVoteIn` in place of (a), proposed by the Sim helper, APPROVED by the lead, 2026-11-28).

## 2026-11-28: B2 Sim round 28, `antSim_bootD_in.stmt` (new; antithesis parity B2, #33)

- **Spec.** `antSim_bootD_in.stmt` (`Sim/StmtsB2.lean`): B1's `antSim_boot` over `SimPreD`/`SimStepD` at `msk ≤ mskB2`
  with `InMask msk R net xnet`, a `FreshView` node booting (the harness's fresh boot under B2; `antSim_bootR_in` needs
  restarts). Text as the lead gave it, premises unchanged. Proved (`Sim/BootD.lean`, std axioms).
- **Decision.** The Antithesis lead (zeldovich-proving-3, track b2), 2026-11-28 (added to Sim round 28).

## 2026-11-28: B2 Sim round 29, `NodeFactsD` and `UndoFacts` += the boot-log bound (antithesis parity B2, #33)

- **Spec.** `NodeFactsD`, `UndoFacts` (`Sim/StmtsB2.lean`; in `AntSimD`).
- **Defect.** The harness's restart (`node.start`'s restart arm) needs a lower bound on a killed node's disk log: raft's
  `restartAtApiSpec` takes `γ.bootLen ≤ σ.last`, and `node.start` must not redo the boot write on that disk
  (`m.Boot && len(d.ents) == 0 && …` false). `AntSimD` said nothing of the disk log's length, and raft's durable
  invariants do not give it (raft round 6: `bootLen` not derivable, dropped).
- **Evidence.** Every write truncates the log at its first entry's index and appends its entries (`DurW.write`), a sync
  `Ready` without entries or snapshot leaves the full log the disk's (`ReadyOutP`), a restart's disk is the disk or an
  undo record's, and every node starts with `bootLog R`.
- **Change.** `NodeFactsD += (R.boot = true → (bootLog R).length ≤ v.dur.log.length)` (last conjunct) and `UndoFacts`'
  per-record conjunction `+= (R.boot = true → (bootLog R).length ≤ d.log.length)`. The length form, not the asked-for
  prefix `bootLog R <+: v.dur.log`: at a `Ready` whose entries start at index 1 (`ReadyOutP`'s conflict with the disk's
  entry there), only raft's internal `reBoot <+:` invariant excludes a non-boot first entry, and neither raft's API nor
  `RaftLaws` (log matching needs equal terms at the index) gives it; the length is all the restart needs. Re-proved at
  every B2 step (readyS: `bootLen_ready`; writeP: `bootLen_write`; memP, quiet/noReady/silent, wroteP, sendD/sendXD,
  applyD, kill: the disk unchanged; bootR: the disk or the undo record's; bootD: unchanged). Lemmas for the harness
  (`Sim/BootLen.lean`): `simPreD_bootLen`, `simPreD_undoBootLen` (and `antSimD_bootLen`, `antSimD_undoBootLen`).
- **Decision.** The Antithesis lead (zeldovich-proving-3, track b2), 2026-11-28 (task of Sim round 29; the length form
  chosen by the Sim helper as the lead allowed if the prefix is hard).

## 2026-11-28: B2 Sim round 30, `antSim_initD.stmt` (new; antithesis parity B2, #33)

- **Spec.** `antSim_initD.stmt` (`Sim/StmtsB2.lean`): B1's `antSim_init` over `AntSimD` and `GlobalOkV`, what the B2
  `RunCluster` allocates its invariant from: `∀ R dec V, (∀ n, FreshView R (V n) ∧ (V n).jobs = [] ∧ (V n).ajobs = []) →
  ∃ S, Prefix R.cfg [] S ∧ AntSimD R dec S V [] [] ∧ ∀ G, BootFacts R G → GlobalOkV R S V [] G`.
- **Change from B1's shape.** The premise gains `jobs = [] ∧ ajobs = []`: `FreshView` does not name async's queues, and
  `JobsOk`/`ApplyChainOk` are false for a fresh view with a queued job or apply (nothing sent, nothing handed out). The
  harness's `viewInit` has both empty (defaults). Bootstrapped, a fresh view's disk is its own state (term 1, the boot
  log), so `NodeFactsD`'s boot-length bound holds with equality; no disk fact of the Go side is read (`nodeOwnB2HD`'s
  `down` arm no longer needs `DiskRel`).
- **Evidence.** Proved (`Sim/InitD.lean`, at B1's `initS`: `antSim_initS`, the B1 proof restated at that state, with
  `antSim_init` from it, its statement unchanged), std axioms.
- **Decision.** The Antithesis lead (zeldovich-proving-3, track b2), 2026-11-28 (task of Sim round 30, pre-approved
  within B1's shape).
## 2026-11-28: B2 harness round 29, `nodeOwnB2HD`'s `down` arm += `nodeFieldsB2` (antithesis parity B2, #33)

- **Spec.** `nodeOwnB2HD` (`HarnessDur.lean`), its `.down` arm.
- **Defect.** `node.start` writes the bookkeeping fields (`items`, `mhs`, `rhs`, `writes`, `inflight`, `applies`,
  `applying`, `restoring`, `wip`, `aip`, `confs`, `confBase`; `node.go` 305-311); the started arms own them (`nodeMemB2`),
  the `down` arm owned none, so `node.start.specB2` was unprovable (B1's `nodeOwn` had `nodeMemB1` at every phase).
- **Evidence.** Harness round 29, `node.start.wp_proofB2`: no points-to for `n.items` at the `down` phase.
- **Change.** `nodeFieldsB2 n` (the twelve fields at any values) at the head of the `.down` arm. The death path of
  `Cluster.run` gets them from `nodeMemB2`, `RunCluster` from the node's allocation.
- **Later (same round).** The text parenthesized as intended (`nodeFieldsB2 n ∗ ((fresh) ∨ (killed))`; the first commit
  parsed as `(nodeFieldsB2 n ∗ fresh) ∨ killed`). `node.start.specB2`'s post gets B1's `⌜v'.byE = go!"boot"⌝` back and
  `node.alone.specB2`'s post `⌜v'.byE = v.byE⌝`: `Cluster.run.wp_proofB2` needs the started node idle (its cause cell
  `nil`, from `byE ≠ "recv"`, as B1's `nodeOwn_drained_idle`).
- **Decision.** The Antithesis lead (zeldovich-proving-3, track b2), 2026-11-28 (all three). No axiom, no top-level premise.

## 2026-11-28: B2 harness round 31, `nodeOwnB2HD`'s `down` arms (antithesis parity B2, #33)

- **Spec.** `nodeOwnB2HD` (`HarnessDur.lean`), its `.down` arm's two disjuncts.
- **Defect.** (1) The killed arm `⌜v.alive = false⌝ ∗ restartRaft γ j dk` did not carry the mode's restarts bit,
  which the restart's Sim step needs (`antSim_bootR_in`'s premise `R.drv.restarts = true`); `node.start.specB2`
  receives no other source of it (its `DrainB2` does not test `Restarts'`). (2) The fresh arm
  `⌜FreshView γ.R v ∧ v.byE = go!"boot" ∧ dk = emptyDisk⌝` did not give `v.parts = []`, which the `.loop` arm's
  synchronous conjunct needs at the boot drain (`FreshView` does not mention `parts`).
- **Evidence.** Harness round 30, `node.start.wp_proofB2`'s plan; the death path (`nodeOwnB2_vacate`) already
  derives `γ.mode.Restarts' = true` (`hre`), and `RunCluster`'s initial views have `parts = []`.
- **Change.** Killed arm: `⌜v.alive = false ∧ γ.mode.Restarts' = true⌝ ∗ restartRaft γ j dk` (`nodeOwnB2_vacate`
  adapted: `⟨rfl, hre⟩`). Fresh arm: `⌜FreshView γ.R v ∧ v.byE = go!"boot" ∧ dk = emptyDisk ∧ v.parts = []⌝`.
  Untrusted (no top-level text). `node.start.wp_proofB2` proved over them (`node__start.lean`, `StartB2.lean`).
- **Decision.** The Antithesis lead (zeldovich-proving-3, track b2), 2026-11-28 (harness round 30's proposals 1, 2).

## 2026-11-28: B2 harness round 31, `RunCluster.specB2`'s thread bound (antithesis parity B2, #33)

- **Spec.** `RunCluster.specB2` (`SpecsB2.lean`), its premise `∀ [ThreadBoundLe GF (2 ^ 31)]`.
- **Defect.** Under B2 `nodesWg` is a thread-token join (`sync.tokJoin`: the restarter adds without bound). Each
  node goroutine needs a running thread token besides its slot's; the initial `go c.run(n)` loop has one token per
  `go`, so it lends the slots out (receipts), and `WaitGroup.Add`'s `int32` counter is then bounded only through
  the lending law at the counter's limit, `threadBound GF + K ≤ 2 ^ 31` with `K` receipts at most
  (`lendLawCtr_of_bound`): unprovable at `ThreadBoundLe GF (2 ^ 31)`.
- **Change.** `∀ [ThreadBoundLe GF (2 ^ 31 - 9)]` (`K = 9 ≥ R.N`). Interim: it lowers the thread bound the
  top-level theorem may assume; listed in the B2 packet for the coordinator.
- **Decision.** The Antithesis lead (zeldovich-proving-3, track b2), 2026-11-28 (harness round 30's proposal 3).

## 2026-11-28: B2 harness round 32, every node goroutine's `nodesWg` slot lent (antithesis parity B2, #33)

- **Spec.** `AntNamesB2`, `nodeDoneB2`, `restarterOwn`, `downInvB2` (`HarnessDur.lean`); new `slotRcpt`, `antLendN`.
- **Defect.** Harness round 31's plan (only the initial goroutines lent, the restarter token-backed, `downInvB2`
  holding a `threadTok`) is token-unbalanced: a killed initial goroutine holds its running token and a lent slot, but
  must deposit a token in `downInvB2`, refill its slot before `nodesWg.Done` (`tokJoin`'s `Done` takes `ownDone`) and
  still exit with a token.
- **Change.** `AntNamesB2` gains `lendR : GName`; `slotRcpt γ := ownToks γ.lendR 1`, its authority
  `ownTokAuth γ.lendR R.N` in an invariant (`antLendN`) `RunCluster` allocates, whence the lending law
  (`lendLawCtr_of_bound` at `K = 9`). `nodeDoneB2 c γ q := sync.tokJoin.ownLent antNodesN (slotRcpt γ) (c.[H.Cluster,
  go!"nodesWg"]) (nodeExitB2 c γ q)`; `restarterOwn`'s `ownAdder` at `L := slotRcpt γ`; `downInvB2`'s down entry
  `(∃ v, nodeOwnB2 c γ j ns[j.val]! v .down) ∗ slotRcpt γ` (was `∗ threadTok`). Proofs: `Cluster.run` refills its slot
  with its own token at both exits (`tokJoin.unlend`), calls `Done` and exits with the returned token; on death the
  receipt goes into `downInvB2`. `Cluster.restart` adds with the restarter's token, lends with the deposited receipt
  (`tokJoin.lend`) and runs the child on the lent token. The spec texts of `Cluster.run`, `Cluster.restart` and
  `RunCluster` are unchanged, but for its thread bound: `RunCluster.specB2`'s premise
  `∀ [ThreadBoundLe GF (2 ^ 31 - 9)]` (harness round 31) becomes `∀ [ThreadBoundLe GF (2 ^ 31 - 5)]`, the lending
  law at `K = 5` (`R.N ≤ 5`: `InScope`'s `Nodes ∈ {3, 5}`), at the lead's request. Untrusted (no top-level text;
  the top-level statement's thread bound follows it).
- **Decision.** The Antithesis lead (zeldovich-proving-3, track b2), 2026-11-28 (harness round 31's redesign).

## 2026-11-28: B2 harness round 33, a fresh node's disk not related to its view (antithesis parity B2, #33)

- **Spec.** `nodeOwnB2HD` (`HarnessDur.lean`).
- **Defect.** Its shared conjunct `DiskRel v dk` is false for a fresh node of a bootstrapped run, which
  `RunCluster` must give `Cluster.run`: the fresh view is `viewInit R` (`FreshView`: `v.dur = durOf (rInit R)`, term
  `1` and the boot log), its disk `emptyDisk` (the down arm's fresh case), and `v.undo = none`, so neither
  `dk = v.dur` nor the undo case holds.
- **Change.** The shared conjunct `⌜ViewNormal v ∧ (ph = .down ∨ DiskRel v dk) ∧ (γ.mode.Restarts' = false →
  dead = false ∧ fuse = W64 0)⌝`; the down arm's killed case `⌜v.alive = false ∧ γ.mode.Restarts' = true ∧
  DiskRel v dk⌝ ∗ restartRaft γ j dk` (what `node.start`'s restart reads). Every other phase keeps `DiskRel` as before.
  Proofs adapted (the unfold sites in `DrainB2Exit`, `DrainB2Loop`, `IdleOpenB2`, `ReadB2`, `StepB2`, `RunDeathB2`,
  `node__start`). Untrusted (no top-level text).
- **Decision.** The Antithesis lead (zeldovich-proving-3, track b2), 2026-11-28 (harness round 32's proposal).

## 2026-11-28: B2 raft round 6, `raftState_durLog.law` (antithesis parity B2, #33)

- **Spec.** New raft API law `raftState_durLog.law` (`Proof/go_etcd_io/raft/v3/RawNodeStartApi.lean`), proved by
  `raftState_durLog_holds` (`RawNodeApiLinked.lean`).
- **Defect.** The harness's restart (`node.start.specB2`'s restart arm, `Cluster.run`'s death path) holds only
  `raftState γ id S` (after `rawNode_vacate`) and `StorageHolds`; the durable log's facts it needs (terms at most the
  term, records, indices) were only laws of a live `rawNode` (`rawNode_logTerms`, `rawNode_logRecs`, `rawNode_wf`).
- **Evidence.** `durPers` (`Protocol/GhostState.lean`) holds them of `S`: `PlogWf S.base S.ents`, the term bound over
  `fp ++ S.ents` with `FullOk S.base fp` (`fp = []` at `base0`), `logRecs γ S.base S.ents`.
- **Change.** At `S.base = base0`: `raftState γ id S -∗ ⌜(∀ k e, S.ents[k]? = some e → uint.Z e.Index' = k + 1) ∧
  ∀ e ∈ S.ents, uint.Z e.Term' ≤ uint.Z S.term⌝ ∗ logRecs γ.raftNames base0 S.ents ∗ raftState γ id S`. Dropped from
  the harness's draft, as raft's durable invariants do not give them: `γ.bootLen ≤ S.ents.length` (`durPers` bounds
  the log from above only; `NewRawNode.restartAtApiSpec` takes `γ.bootLen ≤ σ.last` as a premise), `AllNormal S.ents`
  (no record states an entry's type), `1 + |S.ents| ≤ 2^61` (derivable by the harness from the returned `logRecs`,
  as `rawNode_stateNums_b1` does). No change to `StorageHolds`, `memStorRestarted`, `durPers`, `raftState`.
- **Decision.** The Antithesis lead (zeldovich-proving-3, track b2), 2026-11-28; a new raft API law, untrusted.

## 2026-11-28: B2 callee round 1, the input calls take a live node; `nodeOwnB2HD`'s idle and drained arms += disk and parts (antithesis parity B2, #33)

- **Spec.** (P1) `node.tick/campaign/propose/readIndex/unreachable/transferLeader/step.specB2` and
  `Cluster.handle.specB2` (`SpecsB2.lean`), their preconditions; (P2) `nodeOwnB2HD` (`HarnessDur.lean`), its `.idle`
  and `.drained` arms.
- **Defect.** (P1) The precondition `nodeOwnB2 … .idle` allowed a dead node, whose arm gives neither `v.Idle` nor
  `RsViewB2` (`rs.flw = false`, which `RawNode.Tick`/`Step` require); a node killed by its fuse mid-drain keeps a frozen
  view with `pend ≠ []`, so the post's `⌜v'.byE = go!"tick"⌝` (etc.) is out of reach (the input step needs `Idle`,
  `nodeOkD_byE` needs `pend = []`). (P2) An input builds the drain's loop head, whose sync arm needs `dk = v.dur ∧
  v.parts = []`; at idle neither is derivable (`DiskRel` allows the undo record, `StorageHolds` bounds the commit only,
  no `AntSimD` fact on `parts`).
- **Evidence.** Callee round 1 (callee helper), `node.tick.wp_proofB2`; `run`'s loop calls the input functions only while
  `!n.dead` (`driver.go` 340), and `Cluster.run.wp_proofB2` already calls them at `dead = false`.
- **Change.** (P1) `nodeOwnB2 c γ j n v .idle` → `nodeOwnB2HD c γ j n v .idle none false` in those eight
  preconditions (`Cluster.run.wp_proofB2` drops its `nodeOwnB2HD_own` wrap). (P2) both arms' `(γ.mode.Async' = false →
  hn = HardStateM.mk v.dur.term v.dur.vote v.dur.commit)` += `∧ dk = v.dur ∧ v.parts = []` (`drain_exitB2` supplies them
  from the loop arm; `node.start.specB2`'s proof, the harness helper's, supplies them at the boot drain).
- **Decision.** The Antithesis lead (zeldovich-proving-3, track b2), 2026-11-28 (both). Untrusted; no axiom, no
  top-level premise.
## 2026-11-27: Q2 widening stopped: the model's verdict on an empty or inverted range is not Go's (q2)

- **Spec.** The auth-on request-shape premises the Q2 widening was to remove: `auth.reqShape` (`auth/Model.lean`;
  in `granted`, `refusedV`, hence `auth.permitted`) and `kvShapeAll`/`kvDet` (`KVAuthModel.lean`), through the
  member specs `etcdDeleteSpecV_M`/`etcdTxnSpecOn` and `client_delete_on`/`client_txn_on`. And the vocabulary they
  guard: `kvGranted` (in `grantedAt`, so in `writeGrantG`, `opGrantD`/`writeAuD` and `writeCheckedD`: the posts
  and premises of `KV_PutOn_dist`, `KV_DeleteOn_dist`, `Txn_CommitOn_dist`), and `auth.permitted`/`refusedV`
  (`readAuthedD` in `KV_GetOn_dist`; `Spec/.../examples/etcd/auth/Main.lean`).
- **Defect.** For a range whose end is non-empty, not `"\x00"` and at or below its key (`[a,a)`, `[e,b)`),
  `auth.covers` is `coversRange`, vacuous: the model grants it to any existing user. Go's `checkKeyInterval` asks
  `IntervalTree.Contains`, which refuses it in general, and for an inverted query answers by the tree's shape
  (the order the permissions were inserted), not by the set of intervals. So (1) for a writing transaction with
  such a compare (or nested get/delete) range and a covered put, the model applies the put and Go refuses the
  whole transaction: `kvShapeAll` cannot be dropped from `client_txn_on`/`etcdTxnSpecOn` over the current
  `kvGranted`, and no `Contains` spec over the interval set can state the inverted answer. (2) Restating
  `granted`/`refusedV` without `reqShape →` (the plan's step 3) changes `auth.permitted`/`refusedV`, trusted
  vocabulary (`KV_GetOn_dist`'s `readAuthedD`, the auth example's `Main`), and `refusedV` would become false
  (a Go refusal of `[e,b)` with `covers` true). (3) `Txn_CommitOn_dist` (and `KV_DeleteOn_dist`) take no shape
  premise, so they cover requests whose in-process counterpart needs `kvShapeAll`/`reqShape`: proving
  `Txn_CommitOn_dist` (its retirement by #24) needs `kvGranted` changed. Not shown exploitable: the error arm claims
  nothing, and no axiom tells a program that a refused entry is in a committed prefix it learns; but the model's
  KV state `kvStateOf (kvModelOn L)` after such an entry is not Go's (the put applied, the revision bumped).
  For a delete the outcome agrees (an empty range deletes nothing: `kvOpStep` is the identity,
  `KVState.commit_nil`), so `KV_DeleteOn_dist` is consistent with Go, and a delete outside `reqShape` is provable
  without trusted change, but by a different route than planned: the apply thread taking an inexact verdict for
  a no-op request (Go grant implies model grant; a Go refusal of a model-granted no-op keeps the state), not by
  widening `Contains`/`Visit` (the inverted answer is shape-dependent; the specs' "some boolean" is all there is).
  The empty key is as analysed (the gRPC layer refuses it before auth, `ErrGRPCEmptyKey`).
- **Evidence.** Go tests `notes/axiom-review/q2-shape-gotest/` (etcd `8c28a4296`, go1.27.3): the three
  transactions and the delete refused with `permission denied`, `p` absent and the revision unchanged; `Contains`
  `false` on `[a,a)`/`[e,b)` over `{p}`, and `false`/`true` on `[e,b)` over `{[c,d),[d,z)}` by insertion order.
  The model's grant by unfolding `kvGranted`, `auth.covers`, `inRange` (`Model.lean:147-166`).
- **Proposed change.** Needs a decision (trusted text either way): (a) a scope premise on `Txn_CommitOn_dist`'s
  write arm, `∀ tw, tw.toModel = txnWireOf b.model → kvShapeAll (irrTxn tw)`, as `client_txn_on` has (a
  weakening of the axiom: the user's sign-off); or (b) keep the axiom and record that its retirement needs a
  model verdict for these ranges, which is Go's only if it follows the cache tree's shape (the red-black tree
  built from the user's permissions in `getMergedPerms`' order), not the permission set. Recommendation: (a).
  For the member specs: keep `kvShapeAll` on transactions; the delete can drop `reqShape` by the inexact-verdict
  route above (untrusted, a few days), if wanted.
- **Decision.** Open: stopped and reported to the dsverify-net lead (2026-11-27); no spec or proof changed.
## 2026-11-27: the auth verdict as Go's, for every request (nomode X-a3)

- **Spec.** The auth model's verdict vocabulary (`auth/Model.lean`: `granted`, `refusedV`; `auth/PermTree.lean`:
  `cacheVerdictP`, `cacheEntryIs`; `InvAuth.lean`: `permsAt`, `cacheVerdict`; `FreshCheck.lean`: `permRefusalFrom`;
  `Latest.lean`: `permVerdictL`) and the cache's specs (`checkKeyInterval`, `checkKeyPoint`, `getMergedPerms`,
  adt's `Insert_bytes`, `Contains_bytes`).
- **Defect.** The verdict was stated only for requests of the cache's shape (`reqShape`: non-empty key, point,
  open-ended or proper range); for the others (`[k, k)`, inverted, empty key) nothing, so the request side needed
  shape premises (`reqShape`, `kvShapeAll`, `kvDet`), which the decision of 2026-11-27 (no shape premise) removes.
- **Evidence.** Go's verdict for every class (measured, `d2_*_test.go`): a function of the state once the trees are
  exact (X-a1: canonical role order; X-a2: exact tree specs). `coversX` states it: `Intersects` of the point for an
  empty range end, `containsT` of the queried interval on `treeOf` (the tree `getMergedPerms` builds) otherwise.
- **Change.** As in `notes/nomode-x.md`, "X-a3" (before/after of each definition): `granted`/`refusedV`/
  `cacheVerdictP`/`cacheVerdict`/`permRefusalFrom` over `coversX`, no `reqShape` guard, no `permKeysOk` premise;
  the cache entry is the exact trees (`permsAt` over `adt.ownIvtTB`, `cacheEntryIs`: `Tr = treeOf .read …`);
  `checkKeyInterval` returns `containsT` for every query; `permVerdictL` also carries `permKeysOk` of the latest
  state (for the bridge `permVerdictL_granted`). Bridges (`PermTree.lean`): `coversX_iff_covers`,
  `granted_iff_covers` (under `reqShape` and `permKeysOk`), `coversX_emptyKey`, `coversX_point_of_not_lt`. The
  request side's shape premises stay until N1b.
- **Decision.** Design X, decided by the user 2026-11-27 (`~/coordinator-notes/plans/nomode-packet.md`); trusted-
  visible definitions to independent review before landing.

## 2026-11-28: a role holds its stored permissions, unknown types included (nomode X-a4)

- **Spec.** The auth model's `Perm` (`auth/Model.lean`), `permOfWire`/`RoleRec.toRole` (`Buckets.lean`),
  `grantPerms`/`roleRevokePermissionR` (`Steps.lean`), and through `Perm.covers`/`ivlsOf` the verdict
  vocabulary (`coversPoint`, `coversRange`, `covers`, `coversX`, `granted`; `kvGranted` uses `covers`).
- **Defect.** `RoleGrantPermission` stores a permission of any `PermType` unchecked (`store.go:845-849 at the pin `18ab647b0``);
  `RoleRevokePermission` removes on `(Key, RangeEnd)` whatever the type (`store.go:700-704`). The model
  dropped unknown types (`permOfWire = none`), so revoke was a relation (a success allowed whatever the
  model's role), not a function of the model's state (the D3 blocker, `notes/nomode-n1.md` on
  `nomode-n1/2026-11-27`; `nonissues/etcd-auth-unknown-permtype-stored.md`).
- **Evidence.** `TestD3RevokeUnknownTypedPermission` (the nonissue's test): grant of `PermType 7`, revoke
  succeeds (revision +1); on a role without it, `ErrPermissionNotGranted`.
- **Change.** `Perm.ty` is the stored `int32` (`w32`, any value); `permKind` decodes READ/WRITE/READWRITE
  (`range_perm_cache.go:53-63`'s switch, no default), `Perm.grants` is false for another value, so the
  checks and the tree build ignore it exactly where Go does; `permOfWire` is total, `toRole` a `map`;
  `grantPerms` always inserts the granted permission; `roleRevokePermissionR` is a function (an error iff
  no stored permission is on the range). Before/after in `notes/nomode-x.md`, "X-a4".
- **Decision.** Option 1 of the D3 blocker, decided by the coordinator for the user (2026-11-28).
## 2026-11-27: the k8s storage library's specs take the etcd client through `k8sClient` (k8s-dist K5)

- **Specs.** `Spec/k8s_io/apiserver/pkg/storage/etcd3/*` that name `StoreCfg.ms`/`V` (store `Get`, `GetList`,
  `getList`, `pagedChunks`, `Create`, `Delete`, `conditionalDelete`, `deleteOnce`, `updateOnce`,
  `GuaranteedUpdate`, `GetCurrentResourceVersion`, `refreshOnError`, `Watch`, `watcher.Watch`,
  `watchChan.{run,startWatching,sync,syncPaginated}`, `New`, the compactor's), and the driver's
  (`Spec/github_com/mit_pdos/etcd_grove/examples/k8s/etcd3/{Apply,Check,call,watchEvents,runWatch}`).
- **Defect.** Not a wrong spec: the statements hard-code the in-process client (`StoreCfg.ms : List SrvAt`, `V`,
  `isNewClient … ∗ [∗list] kvRegsAt`, per-member `x.γr.kv`, `noRefusalAt x.addr`), so a client of a cluster over
  the network (k8s-dist K7, #24 S2) would re-thread about 550 modules.
- **Evidence.** `notes/k8s-dist-lean-plan.md` §2.3 and §4.1.
- **Change.** `StoreCfg`'s `ms`/`V` become `K : K8sEtcd GF` (`EtcdClient.lean`); `isStore` holds `k8sClient c.K
  c.cl`; in the specs `∀ x ∈ c.ms, noRefusalAt x.addr` becomes `c.K.live`, `[∗list]/[∧list] x ∈ c.ms, F x.γr.kv`
  becomes `[∗list]/[∧list] γ ∈ c.K.kvs, F γ`, `c.ms ≠ []` becomes `c.K.kvs ≠ []`. The in-process instance
  `inProcEtcd ms V` gives back exactly the old statements (`bigAndL_map`/`bigSepL_map`, definitional `live`).
  The library's proofs take no client spec as a callee. No top-level statement, axiom, premise or trusted text
  changes (`k8s_all`'s and authz's `TopLevelRobustness` Spec files byte-identical).
- **Decision.** Coordinator brief (K5, 2026-11-27); intermediate specs only.
- **Extension (K5-3, 2026-11-27).** The interface grew while the specs moved onto it; each addition is a
  Spec-visible part of `K8sEtcd`/`K8sEtcd.Laws` (defs `EtcdClient.lean`), named by the specs through
  `k8sClient`: `K.kvAt api` and the laws `kvField`/`kvGet` (the watch's initial list, C2: `wp_syncGet` now takes
  `□ c.K.kvAt api`), `ctxFields` (`New`'s ctx and `CheckClient` fields), the derived `K8sEtcd.Laws.getLatest`,
  and C3 for the compactor: `K.txnAt` (a transaction of the client's `KV.Txn`) and the laws `endpoints` (returns
  `K.eps`), `kvTxn`, `txnIf`/`txnThen`/`txnElse`, `casCommit` (the round's `casClientTxn`, update at each of
  `K.kvs`). The compactor's specs (`Compact`, `compactor.{runCompactLoop,runWatchLoop}`, `NewCompactor`,
  `StartCompactorPerEndpoint`) take `K` and `k8sClient K cl` for `ms`/`V`/`isNewClient … ∗ clientWriteOnce … ∗
  [∗list] kvRegsAt` (also dropped from `Compact`'s post: persistent), `∀ γ ∈ K.kvs, kvSame γ γk`, `casOk K.kvs`
  (`casOk` over `List KVNames`), `[∗list] ep ∈ K.eps, epOf …`. `Compact`'s `Client.Compact` and
  `getCompactRev`'s `Get` still go through `clientKvOk cl γk`, and `runWatchLoop`'s `Watch` through
  `clientWatchOk`: per-cluster predicates already, as the store's watch (K5-2), so no law. The in-process
  proofs (`inProcEtcd_laws`) take the specs as hypotheses; `inProcEtcd_laws.law` is proved in the linking
  module `InProcLinked.lean` and passed to the drivers' proofs (`newStore`) as `=k8s.inProcEtcd_laws_law_holds`.
## 2026-11-27: grpc health `HealthCheckResponse_ServingStatus.String.spec` takes its package's `isPkgInit` (prove-healthstr)

- **Spec.** `grpc_health_v1.HealthCheckResponse_ServingStatus.String.spec`
  (`Spec/google_golang_org/grpc/health/grpc_health_v1/HealthCheckResponse_ServingStatus__String.lean`), until now the
  trust-boundary axiom `….String.wp_proof` with precondition `True`.
- **Defect.** None of Go: the axiom is replaced by a proof over goose's translation of the grpc model's method
  (`models/grpc/health/grpc_health_v1/health.pb.go`, a `MODEL:` switch in place of protoimpl's `EnumStringOf`;
  etcd-grove#24 7225943254), whose decimal fallback `strconv.Itoa` needs `strconv`'s `isPkgInit`, which the
  precondition `True` does not give.
- **Evidence.** `EnumStringOf` calls `strconv.Itoa` (protobuf-go v1.36.12 `internal/impl/api_export.go:74-80`); the
  model's package imports `strconv`. The only caller, `healthNotifier.startServe` (`v3rpc/health.go`), derives the
  package's `isPkgInit` from v3rpc's (`iPkgInit`).
- **Change.** The precondition becomes `isPkgInit pkg_id.google_golang_org.grpc.health.grpc_health_v1`, SpecPlan's
  (`SpecPlan/Spec/google_golang_org/grpc/health/grpc_health_v1/HealthCheckResponse_ServingStatus__String.lean`); the
  post is unchanged. No top-level statement changes.
- **Decision.** Upamanyu, through coordinator-E (#24 7225943254: a Go model overlay, not a TrustedCode model).
## 2026-11-27: `io.Copy.spec`, `io.Copy_Discard.spec`: the reader not a `*LimitedReader`, its errors well-typed, the calls in resolved form (hraft-iocopy)

- **Spec.** `io.Copy.spec`, `io.Copy_Discard.spec` and their vocabulary `io.streamReader`, `io.streamWriter`
  (`Spec/io/Copy.lean`, the lab's `KitStd.Spec.io.Copy`, ported in hraft P3; callee hypotheses of
  `Raft__installSnapshot`), assumed in the lab, to be proved over Perennial's translated `io.Copy`, `copyBuffer` and
  `discard.ReadFrom`.
- **Defect.** Not provable as stated (P4 group C, `notes/dsv-hraft.md`): (1) `io.Copy.spec` admits a reader whose
  dynamic type is `*io.LimitedReader` (not an `io.WriterTo`), for which `copyBuffer` loads `l.N` to size its buffer,
  memory `streamReader` does not own; (2) `copyBuffer` and `discard.ReadFrom` compare the reader's error with
  `io.EOF` (`er != EOF`), which the model steps only for a pointer-typed error whose value is a location
  (`io.ptrTyped`), which `streamReader` does not say; (3) `io.Copy_Discard.spec`'s `w` is any value `Discard`
  holds, and Perennial's `io` fact said nothing of which (nor of `blackHolePool`, where `ReadFrom` takes its buffer).
- **Evidence.** Go 1.27 `io.go` `copyBuffer` (`if l, ok := src.(*LimitedReader); ok && int64(size) > l.N`, `if er
  != EOF`) and `discard.ReadFrom` (`blackHolePool.Get().(*[]byte)`, `if err == EOF`); Perennial's
  `Perennial/Code/io.lean`. The only caller's readers: the RPC's stream and the install's `*countingReader`
  (`streamReaderOk`: errors `nil` or `io.EOF`, an `*errors.errorString`), so both premises hold there.
- **Change.** (1) `io.Copy.spec` takes `ts ≠ *io.LimitedReader` (exactly what makes `copyBuffer` keep the 32 KiB
  buffer); (2) `io.streamReader`'s post adds `io.ptrTyped err` (Perennial's `io.readerOk` has it too); (3) Perennial
  `io.isInit` gains `"#HDiscardV"` (`Discard` holds `discard{}`) and `"#HblackHolePool"` (a pool of 8192-byte
  buffers), proved from the translated initializer (no axiom; Perennial branch `io-discard-init`); the spec's `w`
  stays any value `Discard` holds. Also `streamReader`/`streamWriter` take the reader and writer as
  `GoInterfaceOk`, state the call in its resolved form (`methods ty "Read" v`, as Perennial's `io.readerOk` and
  this repository's `io.readerStream`), the form a proof reaches after the call's method resolution, and are WP
  specs in `streamReaderOk`'s form (continuation not under a later: the readers and sinks that meet them are given by
  such WP specs, with no step to take a later off); pre and post otherwise unchanged. Proved in `Proof/io/Copy.lean`; `Raft__installSnapshot` and `InstallBase` discharge the premises. No
  top-level statement changes.
- **Decision.** Untrusted spec, proved here; the caller still proves (the task, coordinator-E on #48).
## 2026-11-28: the request model, its decoder axioms and the admin step for the six unmodelled admin kinds (nomode D3)

- **Spec.** `apply.IRRModel` (`authUserDelete`, `authUserChangePassword`, `authUserRevokeRole`, `authRoleDelete`,
  `authRoleRevokePermission`), `apply.internalRaftRequestIs` and `irrNoHdrIs` (their fields), so the trust-boundary
  statements written in them (`pbutil.MustUnmarshalMessage.wp_proof`'s `irrDecode`, `proto.MarshalIRR.spec`);
  `adminStateR`/`adminStepO`/`adminNext` (`KVAuthModelDefs.lean`), `apply.adminKindOk` (`Chain.lean`); the store's
  `X.specTB` for `AuthDisable`, `UserDelete`, `UserRevokeRole`, `RoleDelete`, `RoleRevokePermission` and
  `UserChangePassword.specTSureB` (`LatestTie.lean`); `apply.isAuthStepsX` (six clauses), the backend's
  `X.stepSpecX`/`fuelSpecX`, `apply.AdminReq` (six constructors); `EtcdServer.{UserDelete,UserRevokeRole,RoleDelete,
  RoleRevokePermission}.spec` (the request's names, as `RoleAdd.spec`'s).
- **Defect.** The six kinds were a `Bool` in the request model and excluded by `adminKindOk`, so a log with one of
  them was outside every mode-`on` statement (`notes/nomode-n1.md`, Step 3).
- **Evidence.** `store.go` at the fork pin `18ab647b0` (`AuthDisable` 305-324, `UserDelete` 473-500,
  `UserChangePassword` 502-545, `UserRevokeRole` 611-656, `RoleRevokePermission` 686-722, `RoleDelete` 724-765);
  `apply/auth.go` `needAdminPermission` (all six need the admin permission); `v3_server.go:949-964`
  (`EtcdServer.UserChangePassword` proposes the bcrypt hash, base64-encoded, with `Password` cleared).
- **Change.** Each field an `Option` of the request's model (`authUserDeleteIs` = `auth.userDeleteReqIs`, ...;
  `ChangePasswordModel` with its `pwSure`); `adminStateR` steps the six (the flag the steps read the state's own);
  `adminKindOk` admits them (the user's or role's name a bbolt key where the store writes that key; a
  `UserChangePassword`'s password choice that cannot fail). Exact before/after: `notes/nomode-n1.md`, "D3".
- **Decision.** D3 approved by the coordinator for Upamanyu (2026-11-27/28); the trusted-visible text goes to his
  review packet before landing.

## 2026-11-28: `Raft.GetConfiguration.spec` gives the future's `deferWait` (hraft S5c)

- **Spec.** `Dsverify/Spec/github_com/hashicorp/raft/Raft__GetConfiguration.lean` (hashicorp/raft, ported from
  dsverify-lab; its only user was raft's Link).
- **Defect.** Too weak for the kit's `API.Status` (S5c): the post gave the future's `configurations` field but not
  the right to wait for its answer, so a caller could not call `Error()` (`waitFuture(f, …)`) on it; the lab's
  hr3 client never called it.
- **Evidence.** `examples/dsverify/hraft/examples/hraftnet/service/service.go`, `API.Status`: `waitFuture(f,
  a.wait)` then `f.Configuration()`.
- **Change.** The post gains `deferWait (f.[configurationsFuture, "deferError"]) (fun _ => True)` (the consumer side
  of `init`'s channel, the `err` and `ShutdownCh` fields still zero); a strengthening, proved
  (`Raft__GetConfiguration.lean`). `API.Status` waits on it with `snapFut.wp_cf_Error` (the sixth conjunct of
  `deferError.Error.spec`, unchanged). No top-level statement changes.
- **Decision.** Untrusted spec, proved here (task S5c, coordinator-E on #48).

## 2026-11-28: `walRecs`/`walFiles` carry raft's `committed ≤ lastIndex`; `Save`'s spec requires it (walcommitle, C1)

- **Spec.** `walRecs`, `walFiles` (`Proof/go_etcd_io/etcd/server/v3/storage/WalRecs.lean`), `Save`'s law of the server's
  WAL storage (`isWalStorage`'s `Save`, `walSaveSized_spec`, `walSaveRn_spec`: `WalApi.lean`; `rnNewStorageOk`:
  `RnNewStorage.lean`), and the restart premise `bootstrapRestartContract` (through `walFiles`).
- **Defect.** The etcd_safe lead's C1 (#50, 2026-11-28 05:02Z): with the eager-fold conjunct (walfiles-fold,
  `c4b79f5406`) `walFiles` still admits histories that Go's `ReadAll` reads back differently from the model:
  `Save(hs{Term 1, Commit 1}, entries 1..6)`, `SaveSnapshot(3)`, `Save(hs{Term 1, Commit 4}, [])`, `SaveSnapshot(4)`:
  the model's records have no entries, the real WAL's `ReadAll` returns `[5 6]`, no error. Every mismatch of 100k
  random histories had a prefix whose commit exceeds its last index (0 of 7,350 without). Not a soundness problem
  today (raft's node loop, the only writer, keeps `committed ≤ lastIndex`), but nothing stated it, and the restart
  premise had the same gap.
- **Evidence.** `examples/axiomcx/restartcommitle` (the four calls at the etcd pin; `ReadAll` returns `[5 6]`); the
  lead's random runs; raft's `ReadyRestFacts` (`(phsNext hs h).Commit ≤ (readyDurable …).last`).
- **Change.** `walRecs` and `walFiles` gain `walCommitLeFrom walFresh (walSrvHist d.H)` (every prefix of the history's
  eager fold has its commit within its last index; the crash line's `wal.restartOk` conjunct, same definition);
  `Save`'s atomic update requires `WalSaveCommitLe σ hs es` (`(walSave σ hs es).commit ≤ (walSave σ hs es).last`)
  beside `WalSaveOk`; `walRecs_saveAU`, `walRecs_saveSnapAU` (`walSaveSnap_commitLe`), `walRecs_releaseAU` and
  `walRecs_closeAU` keep it; the node driver supplies it from `ReadyRestFacts` (`WalSaveStep`). `walFiles` is
  stronger, so `bootstrapRestartContract` (a premise) assumes less of what a restart reads; `wal.Create.specSrv`'s
  post (`walOpened … walFresh`) claims the conjunct of the fresh WAL, where it holds.
- **Decision.** Approved (the lead's proposal, #50; WCL-1 owns it, coordinator etcd-grove-03). No axiom or `sorry`.
## 2026-11-28: `rpctransport.New.spec` takes `svcAt`; `CodecLaws` gains `enc_mono` (hraft S5d)

- **Spec.** `Dsverify/Spec/github_com/hashicorp/raft/examples/hraftnet/rpctransport/New.lean` (the kit's transport,
  S4b) and its vocabulary `rpctransport/Trans.lean` (`peerOk`), `rpctransport/CodecLaws.lean` (`CodecLaws`).
- **Defect.** Too strong a premise for the server machine (S5d): `New` asked each peer's rpc address to have the
  service spec `raftSvc γ snapP a` exactly (`W.SS na svcName = some (raftSvc γ snapP a)`), but the deployment's rpc
  world is fixed at its start, before the orchestrator draws the first configuration's size, so the world's spec
  is the wrap `svcK γc (fun n => raftSvc (γs n) …)` over the protocols of both sizes (coordinator-E, #48 7233410712).
- **Evidence.** `examples/dsverify/hraft/examples/hraftnet/kit.go`: `chooseN0` at run time, `configure`;
  `server.go`'s `bootConfiguration(n0)`, the genesis of `gprot.GNames`.
- **Change.** `peerOk`'s and `New.spec`'s per-peer fact is `svcAt γ snapP W a na`: the world's spec `S` at `na`
  accepts every `raftSvc γ snapP a` deposit (`svcAt_of_eq` gives it for the old form, so the old premise implies
  the new one); `Transport.send` converts the deposit with `CodecLaws.enc_mono`, a new law (the encoder's
  continuation can be weakened), proved of the generated codec (`hraftCodec_enc_mono`, emitted into
  `hraftCodecLaws` by `etc/dsv/tools/hraft-codec.py`). No caller outside the kit; no top-level statement changes.
- **Decision.** Untrusted specs, proved here (S5d, coordinator-E's approval of the draw's design on #48).

## 2026-11-28: `service.New.spec`'s post gives `a ≠ null` (hraft S5d)

- **Spec.** `Dsverify/Spec/github_com/hashicorp/raft/examples/hraftnet/service/New.lean` (the kit's API, S5b).
- **Defect.** Too weak for the server machine: `Server.Register` of the API (`apiRcv`) needs the receiver not
  `nil`, and `isAPI` holds only its fields' points-tos, from which `a ≠ null` does not follow.
- **Evidence.** `examples/dsverify/hraft/examples/hraftnet/server.go`: `srv.Register(api)` of `service.New`'s result.
- **Change.** The post gains `⌜a ≠ null⌝` (`typedPointsto_not_null` of the allocated `API`, before its fields are
  split); a strengthening, proved. Its only caller is `Server`. No top-level statement changes.
- **Decision.** Untrusted spec, proved here (S5d).

## 2026-11-28: `rpctransport.Conn.Call.spec`'s deposit given back on `CallNotSent` (hraft S5f)

- **Spec.** `Dsverify/Spec/github_com/hashicorp/raft/examples/hraftnet/rpctransport/Conn__Call.lean` (the kit's
  transport, S4; proved, no axiom).
- **Defect.** Too weak for the kit's clients: on `CallNotSent` the post gave back the encoder's premise `C.enc args
  Ψ`, a WP of the encoder, from which a caller cannot recover the deposit inside `Ψ`; a client retries its
  operation at the next server, with a fresh argument struct, after `CallNotSent`, and needs its operation's state
  back.
- **Evidence.** `examples/dsverify/hraft/examples/hraftnet/rpctransport/rpctransport.go`: `Conn.Call` returns
  `CallNotSent` when the dial fails, before it uses `args`; `kit.go`'s `Sys.op` retries `try` at the next server.
- **Change.** The premise is `R ∗ (R -∗ C.enc args Ψ)` for any `R`, and `CallNotSent` gives `R ∗ D` back (a
  strengthening: `R := C.enc args Ψ` gives the old spec). `Conn.Call.wp_proof` and `Transport.send` (its only
  caller) updated; no top-level statement changes.
- **Decision.** Untrusted spec, proved here (S5f, #48).

## 2026-11-28: the hraft kit's reads outside the log: `frInv`, `isStore`, `NewStore.spec`, `apiSvc`'s `Read`, `readCall.law` (hraft S6)

- **Specs.** `Dsverify/Proof/.../hraftnet/service/FsmDefs.lean` (`frInv`, `isStore`, `frontier_apply`),
  `Dsverify/Spec/.../hraftnet/service/NewStore.lean`, `ApiDefs.lean` (`apiMuInv`, `isAPI`), `ApiSvc.lean`
  (`apiSvc`'s `Read`), `ClientDeps.lean` (`readCall.law`); all untrusted, proved.
- **Defect.** Too weak for a read outside the log to linearize: (1) a read registered at the frontier must
  find the frontier within the gprot snapshot it gives `Barrier`/`VerifyLeader` (whose bounds speak of the
  servers' durable prefixes at the snapshot), and `frInv` kept only that the frontier is committed; (2)
  `apiSvc`'s `Read` carried no facts, so its answer said nothing; (3) `API.Read`'s `WayVerify` skips the barrier
  in a term whose barrier it saw complete (`barrierIn`), and `isAPI`'s mutex invariant kept only the term.
- **Evidence.** `examples/dsverify/hraft/examples/hraftnet/service/service.go`: `API.Read`; raft's
  `barrierOk`/`verifyOk` (`core/Defs.lean`); the lab's hr3 `readAt` (241f27e).
- **Change.** (1) `frInv` holds `frDur γ es` (a server's durable prefix covers the frontier, `durLb`);
  `frontier_apply` takes the moving server's `isSrv γ i ∗ durLb γ i |es'|` (`Store.Apply` has both: `isStore`
  now holds `isSrv γ i`, and `NewStore.spec`'s premise gains `isSrv γ i`, which `Server` has). (2) `apiSvc`'s
  `Read` deposit carries a snapshot `sc` covering the read's registration frontier and the claim `rdClaim`, its
  reply `Ok → Ψ Found V` (design: `notes/dsv-hraft.md`, "S6"). (3) `apiMuInv` keeps `barrierFact` of the term
  (`New` starts it at `0`). `readCall.law`'s premise gains `drawInv K ∗ £ 1 ∗ £ 1` (the server's registration of
  the read); the law is proved (`readCall_law_holds`), no longer a hypothesis of `Sys.try.wp_proof`. No
  top-level statement changes; no axiom.
- **Decision.** Untrusted specs, proved here (S6, #48).

## 2026-11-28: `HistoryRevs.spec` has no size bound for `slices.Sort` (k8s-dist K9-16)

- **Spec.** `Spec/github_com/mit_pdos/etcd_grove/examples/k8s/etcd3/HistoryRevs.lean`, `HistoryRevs.spec`.
- **Defect.** `HistoryRevs` sorts `r.anchors` (all of `all`'s keys) and each `r.byKey[k]`/`r.fastByKey[k]`
  with `slices.Sort`, whose spec (`Spec/slices/Sort.lean`, Perennial's `slices.Sort.spec`) takes
  `xs.length ≤ 2 ^ 62`. Those lengths are the sizes of maps the function builds (`GMap.size A` for
  `all`, the per-key maps' sizes), and nothing in the spec bounds them: Go never calls `len` on them
  (`wp_map_len_lt`, which K9-14 planned on, needs a `len` call, and gives only `< 2 ^ 63`), and
  Perennial's map model has no size bound of its own. The number of keys is at most the number of
  `num`/`obj` calls: 6 per operation plus each watch's decoded events plus each list's decoded items.
- **Evidence.** The ops loop is proved (K9-16, `HistoryRevs.wp_proof`); the tail's first `slices.Sort`
  needs `GMap.size A ≤ 2 ^ 62`, and the context has no fact about `A`'s size.
- **Proposed change.** Add a premise bounding that count, e.g. `histCost xs ≤ 2 ^ 62` with
  `histCost xs := Σ_{(x, y) ∈ xs} (6 + (decWEventsL y.WEvents').getD [] |>.length +
  (decItemRVsL y.Items').getD [] |>.length)`, and carry `GMap.size A ≤ n` (and the per-key maps' sizes
  `≤ n`) in `allSt`, `n` the calls so far (`Hnum'`/`Hobj'` take `n` to `n + 1`). Its caller (step 5's
  check) discharges it from the history's size (the run's step bound). Alternative: a premise
  bounding the length of every string of the history and `xs.length`.
- **Decision (coordinator etcd-grove-03, 2026-11-28).** Add the premise `histCost xs ≤ 2 ^ 62` (an internal
  spec, not a top-level one); track the map sizes in `allSt`. Done (K9-17): `opCost`/`histCost` in
  `HistRevsDefs.lean` (`opCost` counts 7, not the 6 proposed above: `MinRV`, `PreRV`, the cached object,
  `ErrRV`, `ListRV`, `RV`, the error message; plus the decoded events and items). The sizes are bounded
  not by a call count but by a fixed key set: `allSt S` keeps every key of `all` and of `byKey`'s maps in
  `S = xs.flatMap insL` (each `num`/`obj` call site shows its value is in `insL x y`), so
  `GMap.size ≤ (xs.flatMap insL).length = histCost xs` (`size_le_of_keys`, `histCost_eq`); this left the
  ops loop's 25 `allSt_mono` weakenings untouched. Discharge at step 5: see Handoff K9-17.
## 2026-11-28: `kvModel`/`kvLeases` (and so `kvRevLbZ`/`kvRevLb`) -- the fold of the auth-aware model from `srvAuthSt0` (nomode N1b-2)

- **Spec.** `kvModel`, `kvLeases` (`Proof/.../etcdserver/InvRequest.lean`), the vocabulary of `kvRevLbZ`/`kvRevLb`,
  which `kv.Put.spec`, `kv.Compact.spec`, `txn.Commit.spec`, `EtcdServer.Compact.spec` and the client `_dist`
  contracts name (their text unchanged).
- **Defect.** Two models of one log (auth-free `kvRaftOf`, auth-aware `kvRaftOfOn`), so a mode: `kvRevLb` spoke of
  the auth-free one, which an auth-on server does not follow (`notes/axiom-review/onrevlb-weakening.md`).
- **Evidence.** The no-mode packet (local `nomode-packet.md`, sections 1-2); the porting lemma `kvRaftOfOn_disabled`.
- **Change.** `kvFold γk L := kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L`; `kvModel := (kvFold ·).2.1`,
  `kvLeases := (kvFold ·).2.2`, `kvAuth := (kvFold ·).1`. Equal to the old values on every log with no `AuthEnable`
  (`kvFold_off`), which every `plainLogM` log is (`noAuthEnable_of_plainLogM`): under auth off `kvRevLbZ` holds of
  the same revisions. `notes/nomode-n1b.md`, "N1b-2".
- **Decision.** The user (no auth modes; one `kvModel`, one `kvRevLb`), relayed by the dsverify-net lead; the
  meaning change of `kvRevLb` is trusted-visible and goes in the statement review.
## 2026-11-28: the rewrite kinds' name bounds replaced by the stored names' (nomode D3, narrowed)

- **Spec.** `apply.adminKindOk` (UserGrantRole, RoleGrantPermission, UserChangePassword, UserRevokeRole,
  RoleRevokePermission); the store specs of those five (`spec`, `specT`, `specTB`, `specTSureB`);
  `auth.authSmall`; `isAuthSteps(X)`, `stepSpec(X)`, `fuelSpec(X)`, `AdminReq.nameOk`;
  `EtcdServer.{UserGrantRole,RoleGrantPermission}.specOn`.
- **Defect.** A premise bounding the request's name, which Go does not need: these kinds rewrite an
  existing record only, and a long name returns "not found" (review rev-d3, NEEDS-NARROWING).
- **Evidence.** `notes/axiom-review/d3-gotest/` (`TestLongNames`, fork `18ab647b02`).
- **Change.** The request's bound dropped; the store specs take `auth.userKeysOk`/`roleKeysOk` (every stored
  name a bbolt key), which `authSmall.names`/the new `authSmall.roleNames` give. `notes/nomode-n1.md`, "D3,
  narrowed".
- **Decision.** The lead (dsverify-net), relaying the review; strengthening, no new trust.
## 2026-11-28: hashicorp/raft's store contracts and term/vote specs made crash-aware (hraft_robust L0)

- **Spec.** `isLogStore`, `isStableStore`, `isSnapStore` (`Dsverify/Proof/github_com/hashicorp/raft/iface/Stores.lean`;
  `LogAbs` gains `staged`/`ci`); `raftState.{get,set}CurrentTerm`, `raftState.{get,set}CommitIndex`,
  `Raft.CurrentTerm`, `Raft.setCurrentTerm`, `Raft.persistVote`; `core/Defs`' `mainOwnAt`/`mainOwnAtSt`,
  `termCell`/`cidxCell`, `voteMatches`, `obsArg`, `filterOk`/`obsOk`/`observersP`; `logCell`/`snapCell` removed.
- **Defect.** With crashes (`hraft_robust`, #48) the specs pin no durable commit point: the stable store is
  owned, not atomic; the leader's appends enter the protocol before `StoreLogs`; `grantVote` fires after both
  vote writes, whose order (upstream: term first) lets a torn vote be granted again without the log check
  (`issues/hraft-persistvote-torn-vote.md`); the per-server protocol halves live in per-generation cells.
- **Evidence.** `/shared/tmp/ps2/hraft/robust/R1-DESIGN.md` §§1–5 (agreed by coordinator-E, #48 7237516368);
  the R0 fork fix `aaca6ccd8d` (candidate written first).
- **Change.** Every store atomic update is a crash-token update (`|NC={⊤,∅}=>`); writes lend a client window
  resource `W` until their commit point; the stable store is TaDa; commit tracking (`StageCommitIndex`,
  `GetCommitIndex`) is specified when the dynamic type implements it. gprot's per-server halves and the stores'
  authorities move into one crash invariant per server and generation, `srvDurInv` (`durBody`); the main
  goroutine holds views (`srvV`/`srvVP`, `stV`), the atomics `termV`/`cidxV`. `voteMatches` admits
  `vterm < term` (a torn vote's candidate). `setCurrentTerm` takes the term step `tp` (adopt or elect) and
  returns its results; `persistVote` takes `candIs` and the vote's premises and returns `voteIs` (it fires
  `grantVote`). `obsArg`'s leader case lends only `leaderIs` (no observer filter in scope uses the state).
  Statements only: the proofs are re-done by stages R2–R5 (integration branch `hraft-robust-int/2026-11-28`).
- **Decision.** coordinator-E (#48, R1 points 1–8); ported specs, internal to raft and its kit; no new trust.
## 2026-11-28: the cache's "prefix not all `0xff`" premise dropped (nomode N1b-3)

- **Spec.** `cache_end_to_end_client`, `cache_end_to_end_new` (`cache/v3/Results.lean`);
  `client.isEtcdClient_of_km`, `isEtcdWatcher_of_km`, `etcdWatchElem_of_km`, `watchRespOk_of_km`,
  `pfxRange`/`pfxRange_covers`; `isEtcdClient_of_dist`, `isEtcdWatcher_of_kmW`.
- **Defect.** A premise `prefixRangeEnd pfx ≠ [W8 0]` (prefix not all `0xff`) that only simplified the
  proof: the proof-internal range `pfxRange` registered the from-key end `[0]` as a literal key.
- **Evidence.** `client/v3/op.go` `getPrefix` (all-`0xff` → `"\x00"`); `v3rpc/watch.go` `recvLoop`
  (`"\x00"` → `[]byte{}`); `concurrency.inRange_prefix` (no such premise).
- **Change.** `pfxRange` registers `[]` for the from-key end, as `createRangeOk` does; the premise is
  dropped everywhere. `notes/nomode-n1b.md`, "N1b-3".
- **Decision.** The lead (dsverify-net); strengthening, pre-approved, no new trust.

## 2026-11-28: `UserChangePassword` exact: the password choice's outcome, the user's `NoPassword` (nomode D3 follow-up (a))

- **Spec.** `bcrypt.GenerateFromPassword.spec` (the trust-boundary axiom's); `encoding.base64.stdDecInit`
  (`Base.lean`) and `base64.Encoding.{decodeQuantum,Decode,DecodeString}.spec`;
  `auth.authStore.selectPassword.spec`; `auth.authStore.UserChangePassword.{spec,specT,specTB}` (was
  `specTSureB`), `UserAdd.{spec,specSure,specT,specTSure,specTSureB}`; the model (`auth.AuthState.noPwUsers`,
  `userAddF`, `userChangePasswordF`, `putUserRec`), `auth.userOut(X)`, `schema.authBucketsAre`/`usersAt`,
  the batch-transaction put contract (`authBatchTxLk`); `apply.adminKindOk`, `adminStateR`, `adminStepO`,
  `adminDetReq`; the apply layer's `isAuthSteps(X)`/`stepSpec(X)`/`fuelSpec(X)` and `AdminReq`.
- **Defect.** `UserChangePassword`'s outcome was not a function of the state and the request: the store spec
  allowed `ErrNoPasswordUser` on any request, so `adminKindOk` needed the proof-simplifying premise
  `ChangePasswordModel.pwSure` (`notes/nomode-n1.md`, "D3, narrowed"). The gaps: `selectPassword`'s spec gave
  only "an empty password with a base64 hash succeeds" (bcrypt's axiom allowed an error on any input,
  `stdDecInit` gave only "an encoding decodes"), and the model did not keep the user's `NoPassword` option,
  which decides whether `UserChangePassword` selects a password at all (store.go:516).
- **Evidence.** `notes/axiom-review/pw-gotest/` (bcrypt v0.57.0's exact error, base64's exact acceptance on
  1.36M texts, the real store's outcomes against the model).
- **Change.** bcrypt errs iff the password is over 72 bytes or `cost > 31` (narrowed axiom); `stdDecInit`
  and the decoder specs: no error iff the text without newlines is padded base64 (`stdDecOk`, proved);
  `selectPassword`: `err = nil ↔ selectPwOk pw hpw` at a cost ≤ 31 (`authInv` keeps the bound,
  `NewAuthStore` clamps); the model keeps `noPwUsers` (set by `UserAdd`, kept by every rewrite), the store's
  reads and the bucket relation give a record's `NoPassword` as the state's; `userChangePasswordF name ok`
  refuses with `ErrNoPasswordUser` iff the user has a password and `ok` fails, the specs take the request's
  passwords and have no extra error; `adminKindOk`'s `UserChangePassword` clause is `True`. `UserAdd` keeps
  its `pwSure` (a workload fact `EtcdServer.UserAdd` discharges) and only gains `nob` in its step.
- **Decision.** The lead (dsverify-net), follow-up (a) decided by the coordinator for Upamanyu
  (2026-11-28); the bcrypt narrowing is trusted text, for an independent axiom review before landing.

## 2026-11-28: `HistoryRevs` / `CheckShared`: `RevsLBelow` (k8s-dist K8-45)

- **Spec.** `k8s_etcd3.HistoryRevs.spec` (post) and `k8s_dist.CheckShared.spec` (premise `RevsLBelow R`,
  passed on to `Seeded.SharedModel.spec`).
- **Defect.** `RunStore` calls `CheckShared(seeded, HistoryRevs(lops), …)`, but `HistoryRevs.spec`'s post says
  nothing of `R.byKey`/`R.fastByKey` and only `AnchorsOk` (anchors ⊇ the revisions shown) of `R.anchors`, so
  `RevsLBelow R` (every revision of `R` below `2^62`) is unprovable at the call. Not a Go bug: Go's
  `HistoryRevs` records only revisions the operations name.
- **Evidence.** `RunStore.wp_proof` (K8-45 WIP, `sorry` right after the `HistoryRevs` call).
- **Proposed change.** (1) `HistoryRevs.spec`'s post adds "every revision of `R` is one `HistoryRevs` records
  for some operation" (an exact `recL x y` of what export.go:219-264 records, beside `insL`, the coarser
  "may record" list the proof's `allSt` already tracks for the map sizes); the proof adds the contents to the
  final map-to-slice loops. (2) `RunStore` bounds `recL` below `2^62` per operation: the inputs' from
  `inOkD`'s `∀ y, InRevsBelow` and `Gen`'s cached-object bound, the outputs' from `OutRevsBelow`, except
  `rvOfMsg(out.ErrMsg)` for an error message not of `preMsgL` form, which no spec bounds: either
  `storeDoOk` (undischarged) adds "`rvOfMsgL y.ErrMsg' < storeRevBound`" (`OutRevsBelow`), or `distS`'s
  `ioOk` carries it. Needs the coordinator's decision before Lean.
- **Decision.** Coordinator (etcd-grove-03), 2026-11-28: **strengthen `HistoryRevs.spec`'s post with `RevsLBelow R`**
  (on `lean` since K9, an internal spec: in place, re-proved), the vocab diff of `k8s_robust_single_process` and
  `k8s_authz_robust` against `/shared/tmp/k8-27/tcb-after/` to stay empty. **The `rvOfMsg(out.ErrMsg)` bound goes into
  `storeDoOk`'s `OutRevsBelow`** (a revision an error message names is an output revision like the others, same
  discharger: `Serve` + K10's store bound), not `distS`'s `ioOk`. As drafted (K8-46, not yet built): premise
  `∀ p ∈ xs, RecBelow (2^62) p.1 p.2` (`HistRevsDefs`: exactly what export.go records, under its conditions) and post
  `RevsLBelow R`; `OutRevsBelow` (Kind ≠ 5) gains `rvOfMsgL y.ErrMsg' < B` **and** the list's items as
  `decItemRVsL` decodes them (`HistoryRevs` records the decoded items; the existing clause is over `encItemsL os`
  and `decItemRVsL` is not injective, so it does not give them) — the latter is the same kind of change and the
  same discharger (the store's answer is `encItemsL` of its objects, `decItemRVsL_encItemsL`), **for coordinator
  confirmation**.
- **Decision (K8-47, coordinator etcd-grove-03, 2026-11-28).** **Confirmed:** `OutRevsBelow` bounds a list's items as
  `decItemRVsL` decodes them; discharger `Serve` + K10's store bound, as for the error message. **`HistoryRevs.spec`'s
  new premise `RecBelow` is accepted** (an internal spec; `RunStore` supplies it from `storeDoOk`'s outputs and `Gen`'s
  inputs). Done in K8-47: `RunStore` gets `RecBelow` from `recBelow_of` (`RunStoreDefs`: `OutRevsBelow` + `InRevsBelow`
  + the cached-object bound), carried by `inOkD` and `distS`'s `ioOk`/`DistOpOk`.

## 2026-11-28: `k8s_etcd3.Gen.spec`: the cached object's bound (k8s-dist K8-47)

- **Spec.** `k8s_etcd3.Gen.spec` (post).
- **Defect.** `RecBelow` (above) needs, for an input that uses its cached object, `x.Cached'.ResourceVersion' < 2^62`;
  `Gen.spec`'s post gives `InRevsBelow` (which bounds the input's `MinRV`/`PreRV` from the cached object's bound) but not
  the bound itself, so `RunStore` cannot state it.
- **Evidence.** `RunStore.wp_proof`'s `inOkD` (K8-47); `Gen.wp_proof` has the bound (`Hok`, from `get`'s cache bound `B`).
- **Change.** Post adds `x.UseCached' = true → uint.nat x.Cached'.ResourceVersion' < B` (a strengthening of an internal
  spec, proved in place; its other caller, `Check`, discards the conjunct). Per the decision above ("`Gen`'s inputs").

## 2026-11-28: `k8s_etcd3.Seeded.NoForeign.spec`: premise `RecBelow` (k8s-dist K8-47)

- **Spec.** `k8s_etcd3.Seeded.NoForeign.spec` (premises).
- **Defect.** Its premises are `HistoryRevs`' (it calls it); `HistoryRevs.spec` gained `∀ p ∈ xs, RecBelow (2^62) p.1 p.2`
  (entry "`HistoryRevs` / `CheckShared`: `RevsLBelow`"), so `NoForeign.wp_proof` no longer meets it.
- **Evidence.** The build of `Seeded__NoForeign.lean` (K8-47).
- **Change.** The same premise added (no caller yet; `RunStore` will pass `DistOpOk`'s `RecBelow`, as for `HistoryRevs`).

## 2026-11-28: `k8s_dist.CheckShared.spec`: the mode's range (k8s-dist K8-47)

- **Spec.** `k8s_dist.CheckShared.spec` (post).
- **Defect.** `RunStore` (store.go:57-58) indexes `[]string{"lazy", "eager", "full"}[mode]` with `CheckShared`'s `mode`
  before testing the result; the post bounds `mode` only when the result is `Illegal` (`mode = 2`), so the index's
  bounds check is unprovable at the call. Not a Go bug: `CheckShared`'s loop (store.go:206-210) returns at
  `mode == Full` at the latest, so `mode ∈ {0, 1, 2}`.
- **Evidence.** `RunStore.wp_proof` (K8-47, reading the call site; not yet in Lean).
- **Proposed change.** Post adds `0 ≤ sint.Z mode ∧ sint.Z mode ≤ 2` (the loop's invariant `mode ≤ Full`); for the
  coordinator's decision before Lean.
- **Decision** (coordinator etcd-grove-03, K8-48): **approved**; an internal spec (K9's), strengthened in place: the
  post gives `0 ≤ sint.Z mode ∧ sint.Z mode ≤ 2` in every case, the `Illegal` case under it. `CheckShared.wp_proof`
  re-proved (the loop invariant's `Hm`).

## 2026-11-28: `k8s_etcd3.realCheck.spec`, `Seeded.RealCheck.spec`: the history slice at any fraction (k8s-dist K8-48)

- **Spec.** `k8s_etcd3.realCheck.spec`, `k8s_etcd3.Seeded.RealCheck.spec` (pre).
- **Defect.** Both took `sl ↦* lops` (the whole slice), though `realCheck` only reads `ops` (realcheck.go:174, a
  `range`). `RunStore` (k8s/dist store.go) calls `seeded.RealCheck(lops, …)` after `HistoryRevs` and `CheckShared`,
  whose specs take the slice read-only (`CheckShared`: `sl ↦*□ ops`), so it holds only a discarded fraction there.
- **Evidence.** `RunStore.wp_proof` (K8-48), at the `RealCheck` call.
- **Change.** A new binder `(dq : DFrac)` after `dur`, pre `sl ↦*{dq} lops`; `realCheck.wp_proof`'s loop invariant
  keeps `sl ↦*{dq} lops`; `Check` passes `DFrac.own 1`. A weaker premise only: no caller loses anything.
- **Decision.** Made in K8-48 (an internal spec's read-only premise; routine).

**Decision (2026-11-28, coordinator etcd-grove-03)**: accepted: a weaker pre on an internal spec (recorded by K8-49).
## 2026-11-28: hashicorp/raft's specs re-stated over the crash state (hraft_robust R2–R5, L2)

- **Spec.** Beyond the L0 entry above: the store contracts (R3: atomic updates at `⊤ ∖ ↑storeN`; per-store window
  families `Wl : LogOp → IProp`, `Ws : StableOp → IProp`, the snapshot store's `Qc` and a per-sink `Qx`; deletes tagged
  `LogOp.del (main : Bool)`; `isLogStoreFirst` for an exact `FirstIndex`; `StoreLogs` takes `1 ≤ first`; `isNotFoundErr`
  is the error's field); `tryStageCommitIndex`, `setCurrentTerm`, `persistVote` (stVS, pw), `getLastLog`, `setLastLog`
  (R4a); `compactLogs` (`latLb`, `durLb`), iface/FSM `Persist` (the commit's result), `setLastApplied` (`|NC=`), `fsmCons`
  (R4b); `NewRaft` (from `raft_arm`'s armed, recovered state, `RecOk`, `⌜X.lat = none⌝ ∨ isLogStoreFirst`),
  `restoreSnapshot` (concrete, boot state), `BootstrapCluster`/`HasExistingState` (their windows) (R5, R5b).
- **Defect.** Each change was forced by a proof over the crash state; several earlier statements were false (listed
  with evidence in `/shared/tmp/ps2/hraft-robust/r{3,4a,4b,5}/REQUESTS.md`, `r5/NEWRAFT.md`, `r5b/LEDGER.md`): an atomic
  `FirstIndex` false of InmemStore; `lastLog` after an install-then-restart (fixed by fork fix 4); a window that could not
  identify its own step; `voteMatches_term` without the term bound; `fsmCons` at a restored position.
- **Evidence.** The proofs on `hraft-robust-int/2026-11-28`; the helpers' request files above.
- **Change.** As listed; every caller re-proved; `hraft_nocrash_robust` unchanged and proved (`#print axioms`: Lean's
  three plus Net's two interim initializer axioms).
- **Decision.** The lead (design changes inside raft and its kit), coordinator-E for fork fix 4 (#48 7238885945).

## 2026-11-28: hashicorp/raft's `RestoreCommittedLogs` on (hraft_robust rcl)
- **Spec.** `cfgOk`, `raftImm` (`Dsverify/Proof/github_com/hashicorp/raft/core/Defs.lean`); `NewRaft.spec`;
  `Raft.restoreFromCommittedLogs.spec`; `Raft.processLogs.spec`, `Raft.config.spec` (now over `isRaftCore`, new in
  core/Defs with laws in core/Laws); `hraftnet.raftConfig.spec`.
- **Defect.** `cfgOk` required `RestoreCommittedLogs = false`, but the robust kit (`rserver`) draws it at random, so
  `hraft_robust` needs NewRaft for both values. With it on, `restoreFromCommittedLogs` returns `ErrIncompatibleLogStore`
  unless the log store is a `CommitTrackingLogStore`. It also runs `processLogs` (spec: `isRaft`) while NewRaft still pins
  `lastLock`'s fields, and `isRaft` excludes that pin.
- **Evidence.** api.go:613-631, 722-753 (fork with fixes 1-4); raft.go:1349 (`tryStageCommitIndex` reads the field at run
  time).
- **Change.** `cfgOk` loses the clause. `raftImm`'s field becomes `∃ rcl, ↦□ rcl`. `NewRaft.spec` gains
  `⌜c.RestoreCommittedLogs' = false ∨ go.typeSetContains logsI.ty CommitTrackingLogStore.ty = true⌝`.
  `restoreFromCommittedLogs.spec`: over `isRaftCore`, `srvV s`, `fsmProd a`, applied ½ a, comp ½ c (c ≤ a, s.cidx ≤ a). Its post
  is `∃ k, (rcl off ∧ k = s.cidx) ∨ (rcl on ∧ k ≤ s.dur.1)`, `srvV {s with cidx := k}`, `fsmProd`/applied at `max a k`.
  `isRaft ⊣⊢ isRaftCore ∗ dghostVar llb discard none` (`isRaft_iff_core`; a `Frame` instance, so no call site changed).
  `processLogs.spec` and `config.spec` take `isRaftCore`. `hraftnet.raftConfig.spec`'s post adds `RestoreCommittedLogs = false`
  (that kit's `InmemStore` is not commit-tracking). `tryStageCommitIndex.spec` is unchanged, proved for both values.
- **Decision.** The lead (Q1, 2026-11-28: isRaftCore rather than a Go reorder). Applied on hraft-robust-rcl/2026-11-28
  (74509edca4, c4c5f5cdfa, 98a51a0041).

## 2026-11-28: raft's snapshot close obligation carries the crash's link; snapstore.New for every Qc (hraft_robust, sw)

- **Spec.** `snapWin` (core/Defs, the snapshot store's `Qc`); `examples/snapstore` `New.spec`.
- **Defect.** A crash in a snapshot `Close`'s window (rename done, directory sync not) may keep the new file:
  the durable store's crash lemma (`snapsCrash`) gives back `snapWin m b` and an image at `newerSnap X.lat m b`,
  but `snapWin` (the latest's facts and `durLb x ∨ snapFollow x st`, persistent only) did not determine the
  crash state at that latest: an install's Close needs the main goroutine's view (no term step, no discard),
  its pending-install record, its `lastApplied` half and the compaction frontier to record the discard and
  keep `latestDur`; the snapshot goroutine's needs `applLb x` to exclude a pending install (r6x R3). And
  `snapstore.New` fixed `Qc` at creation, before `raft_arm` allocates the crash-state names `snapWin` now names.
- **Evidence.** `core/SnapFire.lean`: `dead_snapfire` proved from the new `snapWin`; the commits
  (`takeSnapshot`, `installSnapshot` through `snapInst_commit` = `install_commit` unchanged) re-proved.
  (a) of r6x R3 is true: both snapshots are committed (`CIdx`), committed terms grow with the index
  (`CIdx_term_mono`), so `newerSnap` never lowers the latest's index (`newerSnap_cases`).
- **Change.** `snapWin m b := ⌜|b|<2^63⌝ -∗ latestOk (some (m,b)) ∗ (snapOwnW m ∨ snapInstW m)`:
  `snapOwnW` = `durLb x ∗ applLb x ∗ compLb x` (persistent, from `Persist`); `snapInstW` = `∃ s a c dp`,
  `srvVPq s none none`, `applied ½ a`, `comp ¼ c`, `pend ½ none`, `pw ½ none`, `snapFollow x st`,
  `dpRes s dp`, `⌜a < x ∧ c ≤ a ∧ install_prep's case for dp⌝` (the install keeps the other quarters in its
  `Qx`; the branches exclude each other by `compLb x` against `comp` at `c < x`). `snapstore.New`'s post:
  `∃ own, (∀ Qc, isSnapStore … own eof Qc) ∗ own none` (stronger: the in-memory store holds no `Qc`).
  Callers: `takeSnapshot`, `installSnapshot`, hraftnet `Server` (Qc chosen after the arm; BootstrapCluster at
  `True`). `hraft_nocrash_robust` unchanged.
- **Decision.** The hraft_robust lead (raft-internal design, statements outside the top-level unchanged).

## 2026-11-28: `raft.Step.spec` admits a forwarded network `MsgProp`; `SentMsgOk`/`SentMsgShape` exempt `MsgProp` from `From ≠ To` (#44, raft part)

- **Spec.** `Spec/go_etcd_io/raft/v3/raft__Step.lean` (`raft.Step.spec`'s `MsgProp` premise); the callees whose
  `MsgProp` premise or forward pinned `From`: `stepFollower.spec` (its premise; `propForward`), `raft.send.spec`
  (its `From` premise; `SendOk`'s clause (e)); the protocol's forward (`StepC.propForward`, `StepCF.propForward`,
  `StepR.propForward`, `ownRaftGhost_step_prop_forward`); and `SentMsgOk`/`SentMsgShape` (`ApiVocab.lean`).
- **Defect.** (1) `raft.Step.spec` took a `MsgProp` only with `From = 0` or `From = id` (a proposal not yet
  stamped, or `RawNode.Propose`'s), so a proposal a follower forwarded over the network (`From` the proposer,
  another node) was outside it, and the follower's forward was specified as stamping `From = id`; Go's `send`
  stamps only an unset `From` (raft.go:515-517) and keeps the proposer's. (2) `SentMsgOk`/`SentMsgShape` promised
  `From ≠ To` of every queued `MsgProp`, false once a forwarded proposal is forwarded on: `X` (a follower whose
  leader `F` is stale) forwards to `F` with `From = X`; `X` becomes leader and `F` its follower; `F`'s
  `stepFollower` forwards the proposal on to `lead = X` keeping `From`, so `From = To = X`.
- **Evidence.** raft.go:515-517 (`send`: `if m.From == None { m.From = r.id }`), raft.go `stepFollower`'s `MsgProp`
  arm (`m.To = r.lead; r.send(m)`). The clause at `MsgProp` has no reader: `sentMsgShape_fromTo`
  (`TracedNodeRecv`, read by `TracedRaftStep`) uses it only at `MsgVote`/`MsgApp`/`MsgHeartbeat`; etcdserver's
  `InvNet` goes through `NetMsgOk.of_shape`, which excludes `MsgProp` (`Hnp`); the antithesis harness's
  `netFacts_of_ready` only at the network types (no proposal, forwarding off). Re-checked 2026-11-28.
- **Change.** `raft.Step.spec`: `(m.Type' = MsgProp → m.Term' = W64 0)` (the proposal resources in `"Hm"`
  unchanged). `stepFollower.spec`: the `From` conjunct dropped; `propForward` from `if m.From' = 0 then id else
  m.From'` (as `readForward`). `raft.send.spec` (and its `untracedTriple`, `tracedSpec`): `m.Type' = MsgProp` a
  fifth disjunct of the `From` premise; `SendOk` (e)'s message from `if m.From' = 0 then id else m.From'`. The
  protocol's forward likewise from `if m.src = 0 then id else m.src` (for `From ∈ {0, id}` the message is
  unchanged). `SentMsgOk`/`SentMsgShape`: the `From ≠ To` clause takes `Type ≠ MsgProp` after `Type ≠
  MsgReadIndex`. The lifts to `ProposeEnd` (`ie_handle_prop`, `proposeEnd_of_stepEnd`,
  `recvEnd_of_stepEnd_prop`) take `From = 0 ∨ From = id` (`ProposeEnd`, unchanged, forwards from `id`;
  `RawNode.Propose` gives it). `RawNode.Step`'s specs, `InputEnd`'s `ProposeEnd` and the antithesis harness are
  unchanged (the joint step, later); the derived instances (`raft.Step.untraced`, the no-snapshot and traced
  ones, `stepFollower.untraced`) keep their narrower premise.
- **Decision.** coordinator-E 2026-11-25, #44 (the exemption: option (a), as `MsgReadIndex` is).

## 2026-11-28: the dist KV axioms' shape premises dropped (nomode N5 item 1)

- **Spec.** `KV_DeleteOn_dist.spec` (`Spec/.../examples/etcd/dist/KVDeleteOnDist.lean`), `Txn_CommitOn_dist.spec`
  (`Spec/.../examples/etcd/dist/TxnCommitOnDist.lean`); both interim trust-boundary axioms.
- **Defect.** Premises `auth.reqShape key rangeEnd ∧ kvShapeAll (irrDeleteRange …)` (Delete) and
  `∀ tw, … → kvShapeAll (irrTxn tw)` (Txn's write arm), added 2026-11-27 (`onpairs-deleteon.md`,
  `txnshape-narrowing.md`) because the auth model then granted empty/inverted ranges Go refuses. Since N1b-1 the
  model's verdict is `auth.coversX`, Go's exact one for every range, and the in-process twins
  (`client_delete_on`, `client_txn_on`) have no shape premise: the premises only narrowed the axioms.
- **Evidence.** `notes/axiom-review/n5-item1.md` (independent review, SOUND, no conditions; remark: inverted-range
  verdicts rely on the fork's (key, range end) permission sort); Go test `examples/axiomcx/n5item1/` (three-member
  auth-on cluster at fork `18ab647b0`, 16 Delete/Txn cases incl. nested, all as the model).
- **Change.** The premises dropped (a strengthening of the two axioms); callers (`authwork.work_deleteD`,
  `work_commitD`, `WorkDist`, `dist/client/RunAuthLease`) stop proving them; `etc/dist-axiom-diff-allow.txt`
  lines updated. Trust base unchanged in count (364 axioms).
- **Decision.** coordinator-E (Upamanyu's delegation), on #50; the etcd_safe owner's branch `etcd-safe-n5/2026-11-28`.
## 2026-11-28: the compaction's FirstIndex, "every stored key ≥ lo" under an exact-FirstIndex flag (hraft_robust lo, dsc)

- **Spec.** `NewRaft.spec` (hraft); `logOk` (takes `rc.fx`); `isRaft`/`raftIfaces`; `logWin`'s compaction and discard
  disjuncts; `stWin`'s `LastVoteCand` disjunct; `srvDead` (the `lo` authority); `dead_vacant` (`hfx`); `durNamesOwn`.
- **Defect.** The compaction's `FirstIndex` is "some index" in the generic log-store contract, so a compaction
  `DeleteRange(mn, mx)` with `mn` above the smallest key leaves stored keys below the new `lo` (`logCell_compact`), and
  `RecOk`'s prefix clause does not follow after a crash; a surviving discard window could not be fired (no range); a
  surviving `LastVoteCand` write lent nothing (r6x R6, R7).
- **Evidence.** `compactLogsWithTrailing` (snapshot.go:217-245, from takeSnapshot and installSnapshot) against `isLogStore`
  (iface/Stores.lean); the disk's exact `FirstIndex` (`disk_isLogStoreFirst`) keeps the clause; `deadCore_recPrefix`,
  `dead_discard_empty`, `dead_compact_lo`, `dead_voteCand(V)` proved.
- **Change.** `RCtx.fx : Bool` (default false; the crash kit true). `NewRaft`'s premise `⌜X.lat = none⌝ ∨ isLogStoreFirst`
  becomes `⌜X.lat = none ∧ rc.fx = false⌝ ∨ isLogStoreFirst`; `isRaft` keeps `⌜rc.fx = false⌝ ∨ ⌜rc.fx = true⌝ ∗
  isLogStoreFirst`; `logOk` gains, under `rc.fx`, "every stored key ≥ lo"; `DurNames.lo` with `loLb`; the compaction's
  window carries `⌜rc.fx = false⌝ ∨ ⌜mn ≤ 1⌝ ∨ loLb rc mn`, the discard's its range; `stWin`'s `LastVoteCand` disjunct lends
  `srvVq rc s` with `s.vterm < s.term`; the `.fstore` window op is `k = j` only. The nocrash kit runs at `fx = false`, unchanged.
- **Decision.** The hraft_robust lead 2 (options 1+2 of lo's analysis; no Go change).
- **dsc's part.** `logWin`'s main-write disjunct carries `discLo rc s p op` (a discard `mn..mx`: `⌜rc.fx = false⌝ ∨
  ⌜|s.log| ≤ mx⌝ ∗ (⌜mn ≤ 1⌝ ∨ loLb rc mn)`); `srvDead` gains the `lo` authority; `dead_snapfire`'s install case returns
  `deadCore X'` with the `pw`, `st`, `sv` halves and the `lo` authority; `bootDiscard_win` takes `discLo`.

## 2026-11-28: the kit disk's constructors over a caller-booted store; the sink's servers under the length bound (hraft_robust R6)

- **Spec.** `disk.Open`, `disk.Fresh`, `disk.FreshSnaps`, `disk.OpenSnaps`; `Sink.Close`'s `hQc`, `snaps_sink_isSink`,
  `snaps_isSnapStore`; new `disk_boot_img`, `diskCrash_nv`, `snapsCrash_nv` (`Dsverify/{Spec,Proof}/.../hraftnet/disk/`).
- **Defect.** Each constructor allocated its store's invariant inside the call, so a crash during the call left the
  restartable server's crash wand without the store's names (no `diskCrash`/`durInv_crash` for `dir/raft`, `dir/snap`);
  and raft's `snapWin` gives the snapshot's servers slice only under `|b| < 2^63`, which `hQc` did not assume.
- **Evidence.** `rserver`'s per-generation invariant `rgInv` and its crash wand `rg_crash` (r6), proved over the new specs.
- **Change.** The caller boots the store first (`disk_boot*`/`snap_boot*`), records its generation in its own invariant and
  passes `diskInv g` with the record half; `Open`/`Fresh`/`FreshSnaps` return `isDisk`/`isSnaps`; `OpenSnaps` takes two
  chained atomic updates on the caller's `durSt` (a read, then the boot, its private post the decoded generation) and needs a
  decodable file; `hQc` gains `b.length < 2^63 →`. `ServerR` is the only caller.
- **Decision.** The hraft_robust lead 2 (r6 Q2, Q3).

## 2026-11-28: rserver.ServerR, cmd/rserver1..6 (new specs, hraft_robust R6)

- **Spec.** `rserver.ServerR.spec`, `rserver.readN0.spec`, `rserver.awaitConfDurable.spec`; the commands' `wp_main`.
- **What they say.**
  - `ServerR` runs one generation from the server's persistent share, the generation's invariant `rgInv` (at phase
    `pre`) and the main goroutine's resources (`rgMain`).
  - `readN0` is a read atomic update on the marker's `durSt`, giving `n0Res (n0Of s.cur)`.
  - `awaitConfDurable` takes either `known ≠ 0` (a restart, needing only the address protocol), or `known = 0` with a
    future channel `Fulfill γf (confOk γc)` and the broadcast channel `persisted` (`.Unknown`).
- **Go change** (approved by coordinator-E, Q1). ServerR reads the marker and waits for n0 before creating the
  transport and registering its receiver (GOCHANGES.md). The transport's spec takes the drawn protocol.
- **Decision.** r6.

## 2026-11-28: hraft's porcupine model over a list of appends (#48, Upamanyu's requirement; approved by zeldovich)

- **Spec.** The kit's store and model (`Kit.lean`: `HInOk`, `HOut`, `outBound`, `regB`, `encOutB`; `ModelStep.lean`,
  `ModelSet.lean`: `goStep`, `GoInv`, `Sim`; `ModelDefs.lean`: `regRep`, `regS`, `wp_step`, `Gen.spec` → `newGen.spec`);
  the FSM (`service/FsmDefs.lean`: `Reg`, `applyEnt`, `regOf`, `resOf`, `encodeReg`, `storeInv`, `snapVal`;
  `service/Store.read.spec`, `service/encodeState.spec`, `ApiDefs.rdClaim`); the frontier (`KitQ.lean`: `KG.nc`, `idTok`,
  `idInv`, `kitPre`, `kit_start`, `putsElem`, `regShort`, `firedOut_respAt`, `kit_claim`; `KitRead.lean`: `readOut_eq`,
  `kit_rdClaim`); porcupine's `stepSpec`/`stepCtxSpec` (`Proof/github_com/anishathalye/porcupine/Defs.lean`).
- **Defect.** A register cannot show a committed command applied twice (two identical puts leave one put's state), so
  the check missed the class of bug a restart's replay after a snapshot restore produces.
- **Change.** The kit's Go (notes/dsv-hraft.md, "Appends", the six changes) and its specs: the store is the list's bytes,
  a put appends its 8-byte element, a read answers `(true, list)`; outputs at most `outBound = 2^63 - 16` bytes; the Go
  model's state `(L, P)` (pending appends with their `At`) is exactly the model's set (`Sim`, an equivalence).
  `newGen.spec` takes `0 < nc < 2^32` (`make` of the counters). Porcupine's `Step` premise is `k + 1 < 2^60` (was
  `k < 2^60`): A1 found `sim_step` false otherwise (after `2^59 + 1` known appends the longest configuration exceeds any
  encodable bound, so the model accepts a read answered not-found, which Go's step refuses); the checker steps the state
  at its stack's depth, below the history's length, so it proves the stronger premise (`checkSingle`'s `hfsl`); gryff,
  rabia and quepaxa's `Model` proofs pass `(by omega)`. The list's length at the frontier (R1) is bounded by counting the
  committed puts' distinct ids, for any client count `m ≤ 8` (`regOf_bound`).
- **Evidence.** A1's counterexample (`/shared/tmp/ps2/hraft/append/a1/REQUESTS.md`); `TestModelAppend`, `TestControlDup`,
  `TestControlHonest`; every proof re-proved, both top-level theorems' Lean text unchanged.
- **Decision.** The hraft append lead (zeldovich's approval for hraft; the porcupine premise is a strengthening for every
  instance and is proved by the checker).

## 2026-11-28: `ifcErrOut` gated on `noRefusalFor`; `kvWriteNR` carries `Range`; `kvGetFuture.law` at `dup = false` (k8s-dist K8-51)

- **Specs.** `client.ifcErrOut` (`InvKVConn.lean`, the retry interceptor's error outcome in `etcdInterceptorOk`,
  `retryKVClient.Range.spec`, `kVClient.Range.spec`, `kv.Do.specG`, `kv.Get.specG`); `client.kvWriteNR` (in `isKv`'s
  `kvDupNR`); the dist `etcd_dist.kvViewAt`; `kubernetes.kvGetFuture.law` (`KvDefs.lean`); `k8s.distEtcd_laws.law`.
- **Defect.** The dist client could not get the server's error description from a `Range` (GAP-1's future arm): the
  interceptor's error outcome was gated on refusal-free endpoints (`∀ a, noRefusalAt a`), which only in-process members
  give; across machines the client knows only the table's no-refusal flags (`isGrpcRpcsNR`), and `isKv` had none for
  `Range`. So `kvGetFuture.law` stayed a hypothesis of the dist client's laws.
- **Change.** `ifcErrOut`'s gate is `⌜kvMethod method⌝ -∗ noRefusalFor method addr` (refusal-free endpoints, or the
  method flagged never-refusing at every endpoint): weaker for its users, which supply the pure arm as before
  (`rangeErrΨ_of_ifc`); the interceptor's proof gets it from the invoker's `isGrpcRpcsNR` clause (`grpcInvokerOk`, no
  change). `kvWriteNR`'s flagged arm also flags `Range` (`kvWriteNR_range`); `kvViewAt` gives it (`etcdKvSvc`'s Range
  entry is flagged `nr = true`). `kvGetFuture.law` is over `isKv … false` (its only users, the `…Kv` specs, use
  `kvClientIs`, `false`), proved by `kvGetFuture.law_of_specG` (`KvGetFuture.lean`) and linked
  (`kvGetFuture_law_holds`); `distEtcd_laws.law` drops it as a premise; `Client.wp_GetKv`/`wp_ListKv` take no hypothesis.
- **Evidence.** The proofs (`Client__unaryClientInterceptor`, `KVService`, `KVClientDist`, `KvGetFuture`, `KvLinked`,
  `EtcdClientDistLinked`); no axiom, trusted text or Serve_dist table changed; vocab diff of `k8s_robust_single_process`
  and `k8s_authz_robust` against `/shared/tmp/k8-27/tcb-after/` (handoff K8-51).
- **Decision.** Internal specs (rule #8 allows; the brief, coordinator etcd-grove-03).
## 2026-11-29: the `RawNode` API without `md.forwarding = false`; `Ready.form` hands out the proposals' tickets; `stTks_persist` (#44 joint step, raft part 1)

- **Spec.** `Proof/go_etcd_io/raft/v3/RawNodeAbsSpecs.lean` (the seven absSpecs' scope premise: `Step`, `Tick`,
  `Campaign`, `Propose`, `HasReady`, `Ready`, `Advance`; `RawNode.Ready.form`'s post), `RawNodeApi.lean` (every
  apiSpec and law), `Spec/go_etcd_io/raft/v3/RawNode__readyWithoutAccept.lean`, `RawNode__acceptReady.lean`;
  `ApiVocab.lean` (the new law `stTks_persist`, and `entTks_persist`, moved there from `InvApiView.lean`'s
  `entTks_persist_impl`, which is now it).
- **Defect.** (1) Every `RawNode` spec and law took `md.forwarding = false`, so none applied to a run of the Antithesis
  harness with `Mode.Forward` on (its `md` has `forwarding = true`); only `RawNode.Step`'s proof read it
  (`stepTypes_sub`), and there `NetMsgOk`'s types already exclude `MsgProp`. (2) `RawNode.Ready.form` dropped the
  handed-out messages' tickets (`stTks`, `ownRawNodeReady_handout_at`'s post), which a forwarded `MsgProp` needs at its
  receiver's `Step`. (3) No API module let a client copy them in a `dup` cluster (`propTk_persist` is `Ghost.lean`'s).
- **Evidence.** `notes/antithesis-forwarding-design.md` §1.2b-d; `RawNode__ReadyAbs.lean` (the `-` the hand-out's
  tickets were bound to).
- **Change.** The scope premises without `md.forwarding = false` (strengthenings: the premises weaker);
  `stepTypes_sub` takes `t ≠ MsgProp` (from `NetMsgOk`, `netStepTypes_ne_prop`) for the flag. `RawNode.Ready.form`'s
  post gains `"Hmsgs_tks" ∷ ([∗list] q ∈ ms, stTks γ q.st)`. New law
  `stTks_persist (γ : RaftNames) (st : MsgSt) (h : γ.dup = true) : stTks γ st ⊢ □ stTks γ st`. Clients: the
  antithesis harness's calls drop the flag (the harness's own lemmas keep their `hfw` parameters), `node.drain`'s
  `Ready` pattern binds the tickets with `-`. Not yet: `RawNode.Step.form`'s forwarded `MsgProp` (`NetPropOk`) and
  `ProposeEnd`'s forward arm (`if m.src = 0 then id else m.src`), which make the Sim's `PendOk`/`MShape` (`src = id`
  of a forward) and then `ReadyMsgShape`/`MsgShape` false at a received proposal (the lead's decision pending, see the
  raft helper's report); `RawNode.Ready.asyncForm` keeps dropping the tickets (async is B2.5's).
- **Decision.** coordinator-E, 2026-11-29 (#44 7248665426; untrusted); implemented for the Antithesis lead
  (zeldovich-proving-3, track b2), 2026-11-29.

## 2026-11-29: `RawNode.Step` admits a forwarded `MsgProp` (`NetPropOk`); `ProposeEnd` forwards with the sender kept; the Sim's per-message `src = id` clauses exempt a proposal (#44 joint step, raft part 2)

- **Spec.** `Proof/go_etcd_io/raft/v3/Protocol/InputEnd.lean` (`ProposeEnd`'s forward arm), `InputEndLift.lean` (the three
  lifts), `NetMsgOk.lean` (new `NetPropOk`), `RawNodeAbsSpecs.lean` (`RawNode.Step.form`). The Sim's statements:
  `Sim/Rel.lean` (`PendOk`'s `.propose` arm, `MsgShape`), `Sim/MsgShape.lean` (`MShape`), `Sim/MsgShapeStmt.lean`
  (`ReadyMsgShape`), `Sim/ReadyKind.lean` (`InMsg`), `Sim/SendRel.lean` (`SendOk.src`/`fwd`), `Sim/SendD.lean`
  (`SendOkD.src`/`fwd`).
- **Defect.** `ProposeEnd` forwarded a proposal with `From = id`, but Go's `send` stamps only an unset `From`
  (raft.go:515-517), so a follower's forward of another node's proposal keeps the proposer's; the lifts took
  `From ∈ {0, id}` for it. `RawNode.Step.form` took no proposal from the network, so a harness run with `Mode.Forward`
  had no spec for its leader's `Step` of a forwarded `MsgProp`. With the forward fixed, the Sim's clauses saying every
  queued message but a read request is from the node (`PendOk`, `MShape`, `ReadyMsgShape`, `InMsg`, `SendOk`,
  `SendOkD`) and to another node (`MsgShape`) are false of a forwarded proposal (X→F→X: `From = To = X`, design §1.3).
- **Evidence.** `notes/antithesis-forwarding-design.md` §1.1-§1.3; Go runs there (§2).
- **Change.** `ProposeEnd`: `Msg.mkV .propose (if m.src = W64 0 then id else m.src) s.lead …`; `ie_handle_prop`,
  `proposeEnd_of_stepEnd`, `recvEnd_of_stepEnd_prop` without `From ∈ {0, id}`. `NetPropOk st := Type = MsgProp ∧ Term = 0 ∧
  ents ≠ [] ∧ length < 2^61 ∧ normal entries ∧ resps = []`. `RawNode.Step.form`: first premise
  `NetMsgOk id st ∨ (NetPropOk st ∧ ∃ md, S md ∧ md.forwarding = true)`; `"Hm"` at
  `if st.msg.Type' = MsgProp then DFrac.own 1 else DFrac.discard`; new `"Htks" ∷ stTks γ st` (its proof: a `MsgProp` branch
  in `RawNode__StepAbs`, `RawNode.Propose`'s step at the message). Sim: `PendOk .propose =>
  (∃ j : Fin N, q.src = nodeId j) ∧ q.term = W64 0` (the design's body clauses not added: they need a `NetOk` body clause,
  next round); `MShape`, `ReadyMsgShape`, `InMsg`: `q.ty ≠ .readIndex → q.ty ≠ .propose → q.src = id`; `MsgShape`:
  `m.ty ≠ .readIndex → m.ty ≠ .propose → m.src ≠ m.dst`; `SendOk`/`SendOkD`: `src : q.ty ≠ .readIndex → q.ty ≠ .propose → …`,
  `fwd : (q.ty = .readIndex ∨ q.ty = .propose) → q.term = W64 0 ∧ ∃ i, q.src = nodeId i` (new `SendOk.prop`, as
  `SendOk.readIdx`; `SendOk.plain`/`plainP` no longer take `.propose`). Lemma premises adapted alike (`outOk_propose`,
  `leadHint_reachP`, `selfPre_reachP`, `selfOut_reach`, `matchLe_reachP`, `selfMatchLe_ready`): a received proposal is
  excluded by `MsgShape`'s term `0` against `Reach`'s stamped receive. Clients: `RawNode.Step.spec_of_abs`, the harness's
  `node.step` (`.inl`, no tickets), `DrainB1Send`.
- **Decision.** coordinator-E, 2026-11-29 (#44 7248665426: raft); the Antithesis lead (zeldovich-proving-3, track b2),
  2026-11-29 (the Sim's `PendOk`/`MShape`/`MsgShape`/`ReadyMsgShape` cascade, then `SendOk`, and the same-kind exemptions
  `InMsg`, `SendOkD`). Untrusted; no axiom or sorry.

### 2026-11-29 · `k8s.casOk` (`Proof/k8s_io/apiserver/pkg/storage/etcd3/CompactorDefs.lean`)

- **Defect.** On the shared cluster (K12, revision bound R-a), every write's update must pay one time receipt into
  `KVPfxHist`'s shared invariant; `casOk`'s persistent body gets none, and the library fires it once per round, without
  limit, so the caller cannot build it.
- **Evidence.** K10-0 §5 (`/shared/tmp/k10/DESIGN-K10-0.md`), K11-0 §4.4, K10-1 (`notes/k8s-dist-k10.md`, §1-§2: time
  receipts are global, alternatives B-F).
- **Proposed change.** `casOk`'s body takes `⧗ 1 -∗` after `revOk γk rev` (before the `[∧list]`), its docstring says
  "and one time receipt"; `Compact`'s proof mints it (`wp_take_receipt`) before the `Txn` call; `casOk_of_cinv` (the
  in-process caller) drops it. No statement text of `Compact.spec` or its callers changes.
- **Decision.** Approved by the user, 2026-11-29, via etcd-grove-03 (option (A) of K10-1, exactly as drafted).
  Untrusted; no axiom or sorry; no `TopLevelRobustness` statement reaches `casOk`.

### 2026-11-29 · `distS` (`Proof/github_com/mit_pdos/etcd_grove/examples/k8s/dist/RunStore.lean`; C1 of K10)

- **Defect.** `distS g0`'s `ioOk` (the clients' model spec of `RunStore`) asks of every answer `k8setcd3S g0`'s `ioOk`,
  whose raw half (`rawOk`/`wrawOk`) holds of the client's decoded `Raw` only when the wire carried it (`RawOK = true`).
  For an answer with `RawOK = false` (`encRaw`'s lossy arms, or a decode not `DeepEqual` to the original) no deep view
  of the client's `Raw` matches the plain fields, so once `storeDoOk`'s post stops giving the raw half for those answers
  (K10 step 3), `RunStore`'s proof cannot build `distS`'s `ioOk`. `ioOk` sees only `(i, o)`, not `StoreOut.RawOK`, so it
  cannot be gated on it directly.
- **Evidence.** `examples/k8s/dist/store.go`: `RunStore` does not filter the history; it sets `rawLost` when any answer
  lacks `RawOK` and then skips `Seeded.RealCheck` entirely. `RunStore.lean` ignored `rawLost`'s value. K10-0 design §6
  (amended), K10-5 (`notes/k8s-dist-k10.md`, "C1 finding").
- **Proposed change.** A ghost tracker for `rawLost`: `distS g0 γr` takes a ghost name; its `ioOk` is the plain part of
  `k8setcd3S`'s (`∃ x y, ⌜i = boxIn x ∧ o = boxOut y ∧ (Kind 5 → …) ∧ GenInA x ∧ FloorOk …⌝`) ∗
  (`k8setcd3S.ioOk i o` ∨ `rawSet γr`) ∗ the existing facts; `rawSet γr` (`0 ↪[γr]□ 0`) is a persistent witness. The
  `rawLost` invariant is `∃ v M, ownBool v ∗ ghostMapAuth γr 1 M ∗ ⌜v = false → M = ∅⌝ ∗ (⌜M = ∅⌝ ∨ rawSet γr)` (the
  last conjunct lets a second `Store(true)` hand out a witness again). The three `RawOK = false` arms mint the witness
  at their `Store(true)`; at the `Load`, the `false` case refutes every witness held, giving `opsIoOk k8setcd3S` for
  `RealCheck` (`distS_opsIoOk_k8s` takes the auth at `∅`). Internal to `RunStore.lean`: `RunStore.spec`, `storeDoOk`
  and every exported or trusted text unchanged.
- **Decision.** Decided by etcd-grove-03, 2026-11-29 (K10-5's proposed tracker). Untrusted; no axiom or sorry.

### 2026-11-29 · T1: the store's wire carries every checked `Raw`; `RawOK` and `rawLost` deleted (`examples/k8s/dist/storecodec.go`, `store.go`; `Proof/github_com/mit_pdos/etcd_grove/examples/k8s/dist/RunStore.lean`; K10-8)

- **Defect.** Supersedes "2026-11-29 · `distS`" above (K10-6's `rawLost` tracker). The API server re-decoded its own
  encoding and flagged a `Raw` that did not survive it (`RawOK`); the orchestrator then skipped Kubernetes' checker.
  The flag was a self-check of our own codec, a branch the proof had to carry (a ghost tracker, a disjunctive `distS`)
  for a case K10-7 showed unreachable on the checked runs: every answer that reaches the checker (not `EOther`, not a
  failed watch) round-trips (`examples/k8s/dist/rawshapes_test.go`, log `/shared/tmp/k10/k10-7-rawshapes.log`).
  `EncStoreOut` also panicked on a typed-nil `*StorageError`, `*StatusError` or `*metav1.Status`.
- **Evidence.** K10-7 (`notes/k8s-dist-k10.md`, "K10-7"): the real store's answers of every kind, in plain and
  compacting modes and over a closed client, and 34 constructed shapes; the only real answers not carried are the
  client's own errors, whose driver output is `EOther`.
- **Proposed change.** Go: delete `StoreOut.RawOK`, `EncStoreOut`'s re-decode and `RunStore`'s `rawLost`/skip; the
  encoder carries typed-nil pointers of its types exactly (tags `rawNil*`; `compacted` guards them), and sends every
  error it does not carry (the client's own, `storage.InternalError`, a `NewCorruptObjError` with an inner error, any
  other) as "another error" (`rawOther`, decoded as `errOtherWire()`); each is the driver's `EOther` (`errOut`), whose
  `k8setcd3S.ioOk` raw half is `plainOut y = otherL` (no claim on `Raw`; `FailureFree` keeps it from the checker).
  Lean: K10-6's tracker removed (`rawSet`, `rawLostInv`, `distPlain`, `distS`'s `γr`); `distS`'s `ioOk` is again
  `k8setcd3S.ioOk ∗ …` unconditionally, `distS_opsIoOk_k8s` unconditional. No trusted clause, no premise on the
  store's posts; `RunStore.spec`, `storeDoOk` unchanged.
- **Decision.** Approved by Upamanyu via coordinator-E, 2026-11-29 (#50, 19:23Z). Untrusted; no axiom or sorry.
