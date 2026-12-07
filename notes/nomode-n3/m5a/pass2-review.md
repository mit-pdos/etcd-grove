# m5a pass 2: soundness review of the axioms the no-mode change reaches

Branch `nomode-n3-5a-ex/2026-12-06` @ `0cb0ef524b`. Base `66235cbc23`. The latest `lean` merged into the branch is `b3f0cb3374`; I diffed against it (two-dot) so that lean's own changes stay out. That diff covers 441 files, and none of them is a `*TopLevel*` file. The three-dot diff from `66235cbc23` also changes no `*TopLevel*` file. Go: fork `upamanyus/etcd` at the pin `a86c6b48653c` (etc/goose.py), fetched read-only into `scratchpad/pass2-go`. I did not build anything, so I could not confirm that the branch compiles (several commits are labelled WIP). The branch adds no `sorry` and does not change `etc/tcb-*`.

## Verdict

No axiom is false at `HEAD`. Of the axioms this change reaches, only two have new statement text (`etcd_noRefusal`, `etcd_noOtherRefusal`), and two specs of axioms changed (`EtcdServer.leaseTimeToLive`, `EtcdServer.rangeStream`). The other axioms reach the change only through definitions that changed: `isServerReqM`, `isServerReadM`, `memberUpL`, `watchUpV`, `watchSrvAtV`, `imageRestAt`, `srvImageM` and `curInv`. Each of them is either re-keyed with the same scope in Go, or claims less. Findings, all about text: three stale Spec drafts and docstrings, and one latent hazard (`kvCongr` does not cover `au`).

## Per axiom

| axiom | changed | true at pin | polarity | evidence |
|---|---|---|---|---|
| `etcd_noRefusal` (v3rpc/NoRefusal.lean:73) | text: premise `E.authOn = false` and `isServerReq` replaced by `ρ.kv.au = false` and `isServerReqM ρ.kv.au` | yes | Re-keyed. The hypothesis (left of ⊢) drops the `.off` mode and gains `srvAuthBound`, `E.authMode.isOn`, and `kvInv` with `au = false → noAdminAbove` (KVAuthModel.lean:880-895). Both forms apply to the same Go servers: those whose auth store is never enabled. | below |
| `etcd_noOtherRefusal` (:105) | text: `isServerReqM E.authOn` replaced by `isServerReqM ρ.kv.au` | yes | Neutral: the conclusion (learner refusal, balancer strings) does not depend on the mode. | interceptor.go:54, unchanged argument |
| `EtcdServer.leaseTimeToLive.wp_proof` | spec: pre re-keyed to `ρ.kv.au` (Spec/.../EtcdServer__leaseTimeToLive.lean:144) | yes | Neutral: the post does not depend on the mode, and `leaseTimeToLive` does no auth check. | v3_server.go:636-696 (as cited) |
| `EtcdServer.rangeStream.wp_proof` | spec: pre re-keyed (Spec/.../EtcdServer__rangeStream.lean:75) | yes | Neutral: the post does not depend on the mode, and the auth checks are in `doSerialize`, not here. | v3_server.go:199-275 |
| `EtcdServer.monitorClusterVersions` / `monitorStorageVersion` | text unchanged; they reach `isServerReqM on`, which now carries `⌜ρ.kv.au = on⌝`, and `srvMonitorPermitM on` (MonitorsOn.lean:67) | yes | Slightly less: the pre gains `ρ.kv.au = on`. The permit's `reqPropOkM on` matches `kv_prop_au_M`'s `hau` (ReqOn.lean:810). They propose only `ClusterVersionSet` (not admin). | |
| `etcd_dist.Serve_dist.wp_proof` | text and docstring: docstring only | yes | Less or re-keyed. (a) `memberUpL` (MemberLessor.lean:98) now has `ρ.kv.au = false ∧ ∃γa, E.authMode = .on γa`, the views at `ρ.kv.au`, and `srvAuthLb` (pre). (b) Table upcall `watchUpV` (S2Interim.lean:266) adds `create.bound = 0`, an extra server assumption, so it claims less; `bound` is a ghost field (WatchMsgModel.lean:45-48, WatchReqCodec.lean:57). (c) Downcall `etcdWatchDnV`/`watchSrvAtV` (:282) is now at `.on γa`. The server must give `watchDnT` at `.on γa`, whose create clause `classResFrom (.on γa)` (AuthClass.lean:709) asks for a recorded state `permitted`. Every recorded state is disabled (`auth.permitted`, Model.lean:307: `enabled = false ∨ …`), so the clause holds. The TLS fact `True` only weakens `infoBoundT`. (d) The stop scope inside `srvStopRight` is now `ρ.rd.kv.au = false`; Serve never stops (docstring, fork `a86c6b486`). | store.go:868-872, 1078-1081; watch create via `isWatchPermitted` → `IsRangePermitted` |
| client `*_dist` axioms (`Watch_dist`, `KV_*On_dist`, `Lease_*`, `Auth_*`, `RequestProgress_dist`, …) | text unchanged; they reach `etcdSvc`'s auth-off Watch entry | yes | Client obligation `watchUpV` is stronger but always satisfiable (ghost `bound := 0`). The downcall the client learns is re-keyed and no stronger in content. `Γ.kv.au` is never read by the table (grep of dist/: no use). | |
| `etcdSvcRest` | no | — | — | |
| `NewPeerHandler_dist.wp_proof`, `etcdhttp.peerMemberPromoteHandler.ServeHTTP.wp_proofRaft` | reach `isServerReqM on` | yes | Re-keyed. The peer, lease-internal and promote handlers do no auth check and propose no admin request. | |
| `bootstrap.wp_proofRestart` | reaches `bootstrapRestartContract` (InvRestart.lean:1103) | yes | Claims less on the auth buckets. `imageRestAt` (InvImage.lean:216) is in the wand's antecedent and now also requires `authBucketsAt srvAuthSt0 D`. Its rest-bucket part, `bkRestAtL` replaced by `bkRestAtNAL` with the lease table `kvLeases γk L`, is re-keyed to the merged model; I could not compare the two (uncertain, low risk: the post `bootOkR` is unchanged). `srvImageM γ.authOn γ` became `srvImageM γ` (`= srvImageOn`), the same on both sides of the triple (`snapDirPre ∨ snapDirInvH` in the pre, `snapDirInvH` in the post). The docstring says `bootstrap` creates no snapshot file. | |
| Link hypothesis `bootClusterImageR.spec` | reaches `imageRestAt` (premise) | yes | Same or less. The conclusion concerns only the membership buckets, and `bkRestAtNAL` constrains those exactly as `bkRestAtL` did: `restModel c0 boot L` (RestLeased.lean:28 compared with InvImage.lean:195). The docstring still says "`bkRestAtL`" (stale). | |
| `auth.NewAuthStore`, `auth.authStore.AuthInfoFromTLS` | reach `authInv` → `curInv` (InvAuth.lean, body gains `⌜n=0⌝ ∨ enabledVerdict`, abandoned arm `∨ authHistOff`) | yes | The invariant is stronger, but it starts at `n = 0` and is maintained by proofs. `AuthInfoFromTLS` never enters `lockedReadTx`: it uses `as.Revision()` (store.go:1031-1048). I did not check `NewAuthStore`'s `authRecoverOk`/`authCloseOk` in depth. | |

### `etcd_noRefusal`'s Go argument, checked

The docstring claims that at `au = false` no admin entry commits, so the store, disabled at the boot index (`srvAuthSt0`), stays disabled. The claim is correct:

- **Where `as.enabled` is set.** Only in four places:
  - `AuthEnable` (store.go:270/294). Its only caller is the apply of an `AuthEnable` entry (uber_applier.go:163 → backend.go:139).
  - `Recover` (store.go:399-413). It reads the leader's backend, which was built from the same log.
  - `NewAuthStore` (store.go:962; it reads `enabled` at about line 983). At a restart, `imageRestAt`'s `authBucketsAt srvAuthSt0` rules out an enabled backend.
  - `AuthDisable` (store.go:321).
- **Every refusal is gated on `IsAuthEnabled`.**
  - `isOpPermitted` (868-872) and `IsAdminPermitted` (921-924) return early when auth is disabled.
  - `AuthInfoFromCtx` (1078-1081) returns `nil` when auth is disabled.
  - `doSerialize`'s `ErrAuthOldRevision` (v3_server.go:1086) can fire only if the revision moves. That needs an admin entry (`commitRevision`), or a TLS `AuthInfo` under `ClientCertAuthEnabled` with a moving revision; that case was already outside the old statement in the same way.
- **The invariant is preserved, not assumed** (claim 1, below).

Two gaps in the docstring, neither of which makes the axiom false: it does not name the `Recover`/`NewAuthStore` paths, and it relies on restarts being kept out by "Only the first server at `addr`".

## Claims

**(1) `γk.au = false → noAdminAbove` is preserved by every proposer: holds, and the proof is not circular.**

- `kvInvOn_facts_snoc` (KVReadOn.lean:40-61) demands, for the appended entry, `hae`: at `au = false` the entry is not admin.
- At `au = false`, the obligation is discharged from the permit's shape, not from the invariant:
  - KVPropOff.lean:118-123: `putgetKind_noAdmin`;
  - `plainReq_noAdminP`;
  - :359 `writePropOk_noAdmin`.
- The invariant at the old log `L` is used only for `noAuthEnable` and the grants (KVPropOff.lean:219, 298).
- The permit at `on` is tied to the setting: `kv_prop_au_M` takes `hau : γk.au = on` (ReqOn.lean:810).
- The on-path proofs take `hau : γk.au = true` (ProposeOn.lean:741), so `hae` is vacuous there (:818, :874, :1036, :1105).
- `raftRequest.spec` passes `reqPropOkM ρ.kv.au` with `isServerReqM ρ.kv.au`.
- Auth handlers reach raft only through `authRaftOk` → `raftRequest` (AuthEntry.lean:105). At `au = false`, an admin request has no off permit.
- One `kvInv` per cluster: `srvRLog` is half of `γ.raft.log` (SrvRaftLog.lean:389-390; raft holds the other half, :819). `kvInvOn_congr` requires `au` to be equal (NewServerAlloc.lean:600-614). So mixed `au` in one cluster cannot be built, which replaces the dropped `γ.raft.authOn` tie.
- Not checked: whether the entries raft creates itself (empty entries, conf changes) satisfy `hae`. Lean checks this, if the branch builds.

**(2) No `*TopLevel*` file changed: holds** for both diff ranges.

**(3) The new restart premises and the stop scope hide no unproved case.**

- `srvModeOk` (MemberDir.lean:102-105) is an explicit premise of `NewServer.specCase`. Before, it was `on = false`.
- The restart's caller, `newServerMode.wp_proofRestart`, derives `lm ≠ .revocable` from `lease.bootCfg` at the restart's lessor mode `.none` (`hlmr`), and `au = false` from `memberRestartBoot`. No restart covered revocable or auth-on before this change.
- The stop scope `ρ.rd.kv.au = false` (InvRestart.lean:537) replaces `E.authOn = false`, with the same coverage.
- No axiom consumes these premises. The two axioms around them do not depend on them:
  - `bootstrap.wp_proofRestart` does not mention `au`.
  - `Serve_dist` never stops the server.

## Findings (text, not soundness)

1. **Stale Spec drafts.** `Spec/.../etcd/dist/ServeK.lean:79` (`serve_dist.spec` post `⌜E.authOn = false⌝`) and `GracefulStopDist.lean:60` (pre `⌜E.authOn = false⌝`). Every server is now `.on γa`, so the first cannot be proved and the second is vacuous. Neither is an axiom yet. Restate both at `ρ.rd.kv.au = false`.
2. **Botched rename** in `ServeDistCanonical.lean:55`: "AR-6 believes `kvInv` and `kvInv` cannot both hold". Restate as "no two `kvInv` of different `au` over one raft log: `srvRLog` is a half and `kvInvOn_congr` needs `au` equal".
3. **`kvCongr` (InvRequest.lean:1249) omits `au`, and its docstring now describes `kvInvOff`.** `Serve_dist`'s `kvCongr ρ.rd.kv Γ.kv` leaves `Γ.kv.au` free. This is harmless today because the table never reads `Γ.kv.au`. A future entry keyed on `Γ.kv.au` would need `ρ.rd.kv.au = Γ.kv.au` added. The mechanical `kvInv` → `kvInvOff` rename in KVNames field docstrings now points at the dead invariant.
4. **Small docstring imprecisions.**
   - `ServeDist.lean:64` says "keeps `noAuthEnable`"; the invariant keeps `noAdminAbove`, which implies it.
   - `bootClusterImageR.lean` still says "`bkRestAtL`".

## Could not check

- Build status of `HEAD`.
- An exhaustive transitive reach of the 357 axioms: my script was crude, so I went over the named axioms and every axiom or Link hypothesis whose spec text names the changed definitions.
- How the merged-model lease table in `bkRestAtNAL` compares with `bkRestAtL`'s `kvTableOf` (in `bootstrap.wp_proofRestart`'s antecedent).
- `NewAuthStore`'s `authRecoverOk`/`authCloseOk` against the new `curInv`.
- `Serve_dist.kvNR.law` is still an open hypothesis (it is not a Link hypothesis of any exported result). It is plausibly true by `etcd_noRefusal`'s argument (`ClientCertAuthEnabled ↦□ false` is in its pre).

No Go bug found.
