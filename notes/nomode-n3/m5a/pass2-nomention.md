# m5a pass 2: `nomention` with polarity at the built head (h26)

Worktree `/shared/etcd-grove-wt/nomode-n3-5a-ex`, HEAD `9e7e42a815` (full build green). The run was
`TCB_CACHE= etc/tcb-report.py --collection <file>` on the VM, over all roots (10264 roots, 313 axioms of this
repository). The collection (`roots .` plus 45 `nomention` lines, one for each name in the brief) is
(not kept). Raw output: (not kept); the mention list:
(not kept) (168 axiom/name pairs). `scratchpad` is
`(a session scratchpad, not kept)`.

The tool reports only which names an axiom mentions, not the path. To get the paths I ran a Lean script
((not kept), output `paths.out`, run with `lake env lean` on the VM). It follows the same
edges as `tcb-report.lean`: types, definition bodies, constructors, local `Proof`/`Spec` modules only, and no
proofs. For each axiom and each name it prints the shortest chain. Every chain cited below comes from that
script.

**Base used for polarity.** The brief names `66235cbc23`. The branch has since merged `lean` up to `c9e4fd0bb1`
(the merge-base with `origin/lean`). I diffed the definitions against `c9e4fd0bb1`, so that lean's own changes
(kvscw and others) do not count as m5a's. For the definitions below, `66235cbc23` and `c9e4fd0bb1` agree.

## Coordinator-E's conditions: two of them FAIL

1. **"No axiom names curInv, authCur, authCurInv, authRdTotal, beCurM, authBkLife, authAbandonM, authOpenQ,
   authOpenM, authInv, authApplyResPre, srvAuthApplyResB": FAILS once definitions are unfolded.**
   - Five axioms' statements reach part of that list after unfolding:
     - `etcd_dist.Serve_dist.wp_proof`
     - `etcd_dist.NewPeerHandler_dist.wp_proof`
     - `EtcdServer.leaseTimeToLive.wp_proof`
     - `EtcdServer.rangeStream.wp_proof`
     - `auth.authStore.AuthInfoFromTLS.wp_proof`
   - The names they reach are `curInv`, `authCur`, `authCurInv`, `beCurM`, `authInv` and `authHistOff` (all
     five axioms), and `authBkLife` (the first four).
   - No axiom mentions `authRdTotal`, `authAbandonM`, `authOpenQ`, `authOpenM`, `authApplyResPre` or
     `srvAuthApplyResB`.
   - **Literal naming** in a statement's text (not unfolded): only `AuthInfoFromTLS.spec`, whose pre is
     `authInv st R M`. That text has not changed since the base.
2. **"Serve_dist unfolds to none of them": FAILS.** `Serve_dist.wp_proof` unfolds to `curInv`, `authCur`,
   `authCurInv`, `beCurM`, `authBkLife`, `authInv` and `authHistOff`.
   - `curInv`: `Serve_dist.spec → etcdstart.memberUpOnL → isServerReadM → srvReadFieldsAtM → srvKVInvsU →
     srvKVInvs → authHistTie → auth.authInv → auth.beP → auth.beCurM → auth.authCurInv → auth.curInv`
     (`→ auth.authHistOff` continues from there).
   - `authBkLife`/`authCur`: `… srvKVInvsU → srvUberOn → srvUberBase → authPublishM → auth.authPubRes →
     auth.authBkLife → auth.authCur`.
   - The shortest path goes through the auth-on row `memberUpOnL`. The auth-off row reaches the same names too:
     `memberUpL` now holds `isServerReadM ρ.kv.au` with `E.authMode = .on γa` (MemberLessor.lean). At the base
     it held `isServerRead`, the off view, which does not reach `authInv`.
3. **"etcd_noOtherRefusal unfolds to none of them": holds.** It unfolds to `kvInv`, `KVNames`, `noAdminAbove`
   and `isServerReqM` only. `isServerReqM` does not reach the auth store's invariant; only `isServerReadM` does.
   - `etcd_noOtherRefusal` is in **no root's trust base**: no exported result uses it. So tcb-report does not
     list it. I got its result from the path script, and it matches `etcd_noRefusal`'s, whose left side is the
     same.
4. **"bootstrap.wp_proofRestart unfolds to none of them": holds.** It unfolds to `KVNames`, `imageRestAt` and
   `authBucketsAt` only, all through `bootstrapRestartContract`.

**Are these mentions new?** Partly.
- **Already at the base, syntactically.** The chain existed at the base through the on-arm
  `srvKVInvsM true = srvKVInvsOn ∗ srvUberOn`, which reaches `authHistTie → authInv → … → curInv`. So by
  tcb-report's syntactic criterion, the base's axioms already mentioned these names through
  `isServerReadM E.authOn` or `memberUpOnL`.
- **New at HEAD: the mention is live in every instance.** `srvReadFieldsAtM` now ends with
  `∃ γa, E.authMode = .on γa`, so `authHistTie`'s `.on` arm applies. At the base:
  - in an auth-off instance, that branch was dead: `srvKVInvsM false`, or `authHistTie` at a mode other than
    `.on`, which is `True`;
  - Serve_dist's off row and every auth-off use of `leaseTimeToLive`/`rangeStream`/`NewPeerHandler` held none of
    it.
- **Changed content.** Of the cluster, only `curInv` changed (InvAuth.lean, design (c)), and it now contains
  the new `authHistOff`. The texts of `authCur`, `authCurInv`, `beCurM`, `beP`, `authInv`, `authBkLife`,
  `authPubRes`, `authPublishM` and `authHistTie` are unchanged (no diff in BkNames.lean or StoreLatest's
  `authPublishM`; InvAuth's diff touches only `curInv` and `authHistOff`).

## Axioms per name (HEAD)

Names that **no axiom** mentions: `srvFieldsAtM`, `lessorOk`, `srvRevokeCtx`, `srvCleanupOn`,
`srvStop.cleanupPart`, `authRdTotal`, `authBkLend`, `authAbandonM`, `authOpenQ`, `authOpenM`, `authInstallPre`,
`authApplyResPre`, `srvAuthApplyResB`, `auth.authStore.lockedReadTx.spec`, `lockedReadTx.specLb`, `memberUpLK`,
`leasesAns`, `lessorTTLOk`, `lessorLeasesOk`, `raftLeaseRead`, `srvGrantGuard`, `NewServer.specG_dist`,
`NewServer.specR`, `NewServer.specRAt`.

Abbreviations for the axiom lists:
- **"the 17 client axioms"**: `Watch_dist`, `RequestProgress_dist`, and `authd.{Auth_AuthEnable, Auth_RoleAdd,
  Auth_RoleGrantPermission, Auth_UserAdd, Auth_UserGrantRole, KV_DeleteOn, KV_GetOn, KV_PutOn, Lease_GrantOn,
  Lease_LeasesOn, Lease_RevokeOn, Lease_TimeToLiveOn, New_user, Txn_CommitOn, WatchOn}_dist`.
- **"the 4 server views"**: `Serve_dist`, `NewPeerHandler_dist`, `EtcdServer.leaseTimeToLive`,
  `EtcdServer.rangeStream`.

| name | axioms (24 distinct in all) |
|---|---|
| `kvInv`, `noAdminAbove` | the 4 server views; `monitorClusterVersions`, `monitorStorageVersion`; `etcd_noRefusal`; the 17 client axioms (24). Also `etcd_noOtherRefusal` (unreached) |
| `KVNames` | the 24 above, plus `bootstrap.wp_proofRestart` and `etcd_dist.etcdSvcRest` (26) |
| `isServerReqM` | the 4 server views, the 2 monitors, `etcd_noRefusal` (7); also `etcd_noOtherRefusal` (unreached) |
| `isServerReadM`, `srvReadFieldsAtM` | the 4 server views |
| `curInv`, `authCur`, `authCurInv`, `beCurM`, `authInv`, `authHistOff` | the 4 server views, plus `AuthInfoFromTLS` |
| `authBkLife` | the 4 server views |
| `imageRestAt` | `Serve_dist`, `bootstrap.wp_proofRestart` |
| `authBucketsAt` | `Serve_dist`, `NewPeerHandler_dist`, `bootstrap.wp_proofRestart` |
| `srvStop.scope`, `srvStopReq`, `srvStopRight`, `memberUpL` | `Serve_dist` |
| `watchUpV`, `watchSrvAtV` | `Serve_dist` and the 17 client axioms (18) |

Chains (shortest, from `paths.out`):
- **S, the server views:**
  - the 4 server views reach `kvInv` through `isServerReqM → srvReqFieldsAtM → kvInv` (Serve_dist through
    `memberUpOnL`; the monitors through `srvMonitorPermitM`);
  - they reach the auth cluster through `isServerReadM` (NewPeerHandler through `srvPeerServeOk`), as above.
- **A:** `AuthInfoFromTLS.spec → auth.authInv → auth.beP → {beCurM → authCurInv → curInv → authHistOff ;
  beOkM → authReadTxOk → authCur}`.
- **C, the clients:** `…ClientAt → isNewClient → isClientWatcherCore → watcherMu → wgsGuard → watchSrvFacts →
  watchConnFacts → watchMemberFacts → srvKVFacts → srvKVCore → kvInv → noAdminAbove`, the same lock-invariant
  chain as m4.
- **T, the service table:**
  - clients: `… → etcdAddrAt → etcdSvc → etcdWatchSvc → {watchUpV ; etcdWatchDnV → watchSrvAtV}`;
  - Serve_dist: through `etcdAddrAtW → etcdSvcW`.
- **I, the image:**
  - Serve_dist: `memberUpL → srvStopRight → srvDoneInv → srvDiskImage → srvDiskImageAt → imageRestAt →
    authBucketsAt`;
  - NewPeerHandler: `srvNetMember → srvProcOk → srvNet → srvImageM → srvImageOn → dbImageOn → imageRestAtOn →
    authBucketsAt`;
  - bootstrap: `bootstrapRestartContract → imageRestAt`.
- **KVNames:** a structure in binder types (`ReqNames`, `ReadNames`, `client.WEnv`, `DistView`). It gained the
  field `au : Bool := false`.

## Polarity table (HEAD vs base `c9e4fd0bb1`)

How to read the table:
- "Less" means the axiom claims less (weaker); "more" means it claims more (stronger).
- A predicate in a pre is negative for the axiom: strengthening it makes the axiom weaker.
- `inv N P` and a lock guard `isRWMutexGuard l P` are not monotone in `P` (mixed polarity). There I judge by
  content: does the change let a caller obtain more, or oblige the Go code to do more than it does?

| axiom | names / changed definition on the chain | position, layer by layer | polarity | Go check |
|---|---|---|---|---|
| `Serve_dist` | `curInv` (new conjunct `⌜n=0⌝ ∨ enabledVerdict (.on γa) true`; abandoned arm `ownToks K` becomes `ownToks K ∨ authHistOff`) | pre (`memberUpOnL`/`memberUpL`) → `isServerReadM` → `authHistTie` → `authInv` → `isRWMutexGuard beMu (beP)` → `beCurM` → `inv curN (curInv)`: inside an `inv` inside a lock guard, in a pre | **mixed** (the new conjunct is stronger, the abandoned arm weaker). **In the off row this is newly live**: at the base the off row held `isServerRead`, without `authInv` | The conjunct asks that a reader in `lockedReadTx` was let in by an enabled state. Go: `CheckPassword`, `isOpPermitted` and `IsAdminPermitted` each call `lockedReadTx` only after `IsAuthEnabled()` returns true (store.go:365-374, 868-888, 921-929; `enabledVerdict` is a persistent history fact, so the race with a later disable does not matter). `authHistOff` is reachable only with every recorded state disabled, which is the stop path; Serve never stops. No post of Serve_dist returns anything opened from `curInv`. Nothing to exploit. |
| `Serve_dist` | `kvInv` (former `kvInvOn`: `kvMainN`; drops `γ.raft.authOn = true`; adds `γk.au = false → noAdminAbove` and `□(lg ∧ ¬au → kvShareInv)`), `noAdminAbove`, `isServerReqM`/`srvReadFieldsAtM` (+`⌜ρ.kv.au = au⌝`, `srvAuthBound ∗ isOn`, `∃γa, E.authMode = .on γa`) | pre → `inv kvMainN …` | Re-keyed and mixed, through an `inv`. By content the pre assumes more (`noAdminAbove`, an on-mode store), so the axiom is **weaker or the same**. The off row moved from `kvInvOff` to the merged invariant at `au = false` | as pass2-review: Go is the same (auth store built but never enabled) |
| `Serve_dist` | `memberUpL` (`E.authOn = false` becomes `ρ.kv.au = false ∧ ∃γa, .on γa`; the views at `ρ.kv.au`; `+ srvAuthLb`) | pre | **less** (assumes more), re-keyed | |
| `Serve_dist` | `srvStopRight` → `srvStopReq` → `srvStop.scope` (`E.authOn = false` becomes `ρ.rd.kv.au = false`) | pre → `isChanBag stc (fun _ => SR)`: what the right's holder must send → so positive in the right, negative in the axiom | **same** in coverage (re-keyed); Serve never stops | |
| `Serve_dist` | `srvStopRight` → `srvDoneInv` → `srvDiskImageAt` → `imageRestAt` (+`authBucketsAt srvAuthSt0 D`; `bkRestAtL` becomes `bkRestAtNAL`) | pre → done broadcast chan → `inv (srvDiskImage ∨ token c)`: what the holder gets after the stop (positive in the right) → negative in the axiom | **less** for the auth part (assumes a stronger image); the rest-bucket part is re-keyed and was not compared in depth (pass2's open item) | |
| `Serve_dist` | `watchUpV` (+`create.bound = 0`) | post `etcdAddrAtW` table → upcall: what the server may assume of a request (negative in the table) → negative overall | **less** (the server assumes more; `bound` is a ghost field) | |
| `Serve_dist` | `watchSrvAtV` (`R.E.authMode = .off` and `modeTag .off` become `∃γa, .on γa ∗ modeTag (.on γa)`) | post table → downcall: what the server promises (positive) | **more**, re-keyed: the server promises its watch server runs at `.on γa`, and its create answers obey `classResFrom (.on γa)` | true: every recorded state is disabled under `au = false` / `noAdminAbove`, so `IsRangePermitted` returns early (store.go:868-872) |
| `NewPeerHandler_dist` | `curInv` cluster (`srvPeerServeOk → isServerReadM`); `kvInv`/`isServerReqM`; `authBucketsAt` through `srvImageM` (lost its mode index, now always `srvImageOn`, which carries `authBucketsAt (kvAuth γk A)`; `authBucketsAt` itself only moved file) | pre (all) | `curInv`: **mixed**, as in the Serve_dist row; at the base it was live only at `on = true` of the `∃ on`. Server views: re-keyed, **weaker or the same**. `srvImageM`: re-keyed (off image becomes on image) | the peer handler does no auth check and never enters `lockedReadTx` |
| `EtcdServer.leaseTimeToLive`, `EtcdServer.rangeStream` | spec text `E.authOn` becomes `ρ.kv.au` (2 lines); the `curInv` cluster, `kvInv`, the views | pre | `curInv`: **mixed**, live in every instance now (at the base only at `E.authOn = true`). Views: re-keyed, **weaker or the same** | neither enters `lockedReadTx`: `leaseTimeToLive` does no auth check (v3_server.go:636-696); `rangeStream`'s checks are in `doSerialize` (pass2-review) |
| `auth.authStore.AuthInfoFromTLS` | `curInv` only (its spec text and `authInv`'s are unchanged) | pre `authInv st R M` → lock guard `beMu` → `beCurM` → `inv curN curInv` | **mixed** | `AuthInfoFromTLS` (store.go:1031-1071) never takes `beMu` and never calls `lockedReadTx` (it reads `as.Revision()`), so `curInv`'s content does not bear on its truth |
| `monitorClusterVersions`, `monitorStorageVersion` | `isServerReqM` (+`⌜ρ.kv.au = on⌝`), `kvInv`, `noAdminAbove`; not the auth cluster | pre → `srvMonitorPermitM` → `isServerReqM` | **slightly less** (as pass2-review) | |
| `etcd_noRefusal` | `isServerReqM ρ.kv.au`, `kvInv` with `noAdminAbove`; premise `ρ.kv.au = false` | left of `⊢`, so negative | **re-keyed**: assumes `noAdminAbove` + an on-mode store with `au = false` in place of the `.off` mode | pass2-review checked the Go argument |
| `etcd_noOtherRefusal` (unreached) | as `etcd_noRefusal`, without the `au` premise | left of `⊢` | **same** in content (the conclusion does not depend on the mode) | |
| `bootstrap.wp_proofRestart` | `imageRestAt` (+`authBucketsAt srvAuthSt0`; rest buckets re-keyed) | `bootstrapRestartContract`: the image premise of the restart triple (left of `-∗`) → negative | **less** for the auth part; the rest part was not compared in depth | |
| the 17 client axioms (`New_user_dist` included) | `kvInv` (`srvKVCore → kvInv`, merged; + `noAdminAbove`) | pre (`New_user`: post) → `isNewClient` → the watcher lock invariant `R`: in the guard `□(watchSrvFacts V -∗ isWGS)`, negative in its premise and positive inside `isWGS` | **mixed inside a lock invariant**; nothing is exported. m4's argument holds unchanged: `V` is ∀-quantified, no pre provides `watchSrvFacts` outside the guard, and no post extracts it; `New_user`'s fresh lock holds an empty stream map | |
| same | `watchUpV` (+`bound = 0`) | pre table (`etcdAddrAt`) → upcall: what the client's sends must satisfy (negative in the table) → positive overall | **more**, but trivially realizable: `bound` is a ghost field the client chooses, `0` | |
| same | `watchSrvAtV` (`.off` becomes `∃γa, .on γa`) | pre table → downcall: what the client learns (positive in the table) → negative overall | **re-keyed**. The client learns "on-mode answers, permitted at some recorded state" in place of "off". It does not learn that the states are disabled, so it gets no stronger content (pass2-review agrees) | |
| `etcdSvcRest`, `bootstrap`, the others | `KVNames` (+ field `au`) | binder type | **same**, where nothing on the chain reads `.au` (`etcdSvcRest`: the table never reads `Γ.kv.au`, pass2-review's grep). Where `.au` is read, it is through the rows above | |

## Outside the tool's reach

- **Link-hypothesis premises.** `nomention` covers axioms only. Premises that are Link hypotheses (pass2-review:
  `bootClusterImageR.spec`, which mentions `imageRestAt`) are not checked by this run.
- **`etcd_noOtherRefusal` and `Serve_dist.kvNR.law`.** Neither is in any root's trust base. I checked
  `etcd_noOtherRefusal` by the script; `kvNR.law` is an open hypothesis, not checked.

## coordinator-E's condition (design (c), #84 7462969780) and its answer (#84 7466344114)

The condition asked that no axiom name `curInv`, `authCur`, … and that `Serve_dist`, `etcd_noOtherRefusal` and
`bootstrap.wp_proofRestart` unfold to none of them. After unfolding, five axioms reach the auth store's invariant:
`Serve_dist`, `NewPeerHandler_dist`, `EtcdServer.leaseTimeToLive`, `EtcdServer.rangeStream` and
`auth.authStore.AuthInfoFromTLS`. The lead stopped and showed it (#84 7466332085). Coordinator-E accepted this
polarity reading (7466344114):
- **Where the invariant sits.** In all five, `curInv` appears only in a precondition: persistent (`inv`), under
  `beMu`'s lock guard and inside `authInv`. None produces it in a postcondition. So these axioms assume more and promise
  no more.
- **The mixed part.** An axiom handed the invariant could open it, and must then restore the deposits' new
  `enabledVerdict … true`. That holds in Go: the only depositors are readers entering `lockedReadTx` after
  `IsAuthEnabled()` returned true, namely `CheckPassword`, `isOpPermitted` and `IsAdminPermitted`
  (server/auth/store.go:366, 870, 922).
- **None of the five enters `lockedReadTx`:**
  - `AuthInfoFromTLS` reads the TLS state only. Its precondition `authInv` is unchanged text with newly richer content,
    and its Go body never touches the backend's auth buckets.
  - `leaseTimeToLive` and `rangeStream` do no auth checks.
  - `NewPeerHandler` serves the peer API.
  - `Serve` runs the handlers, and those reach the auth store only through the verdict-carrying readers above.
- **`authHistOff`.** It is reachable only on the stop path, and `Serve` never stops.
- **What changed.** The chain existed syntactically at the base, through the auth-on branch. m5a makes it live in every
  instance, and only `curInv`'s content changed.
