# Stage B′ (the `cmp` field drop): the 24 axioms, a fresh non-author check (2026-12-06)

Asked by coordinator-E (#84 7457786261): before any Lean, a short fresh non-author check that dropping
`KVNames.cmp`, `apply.AEnv.cmp` and every `cmp` argument is projection-free for each of the 24 axioms that reach
the KV vocabulary. Read at lean `6bab3b55d2`, code only (no build). Reviewer: a fresh agent given the code and the
planned change, not the author's conclusion. Ledger: `notes/specs-only/ledger.md`, 2026-12-06, Stage B′.

## Reach (fresh `nomention`, `etc/tcb-report.py`, all 10268 roots)

The same 24 axioms as m4/3a-ii: `EtcdServer.{leaseTimeToLive,rangeStream,monitorClusterVersions,
monitorStorageVersion}.wp_proof`, `etcd_dist.{NewPeerHandler,RequestProgress,Serve,Watch}_dist.wp_proof`, the 14
`etcd_dist.authd.*_dist.wp_proof`, `etcd_noRefusal`. They reach `KVNames.cmp`, `apply.AEnv.cmp`,
`cmpLogOk`/`cmpEntryOk`, `plainLogOn`/`plainEntryOn`, `plainLogM`/`plainEntryM`, `kvInv`/`kvInvOn` (12 each), plus
`kvTieM`/`srvReqFieldsAtM` (8 of them), `kvSame` (the watch/authd/RequestProgress ones), `srvKVInvs`, and for
`Serve_dist` `kvCongr`, `srvReqFieldsAt`, `envAgree`. **None reaches** `v3compactor.bootCfg`, `imageAt`,
`MemberDir.{srvModeOk,cfgOk,bootContract,kvMember}`, `memberBoot`, `memberPre`, `clusterUp`, `ClusterOk`,
`srvKVInvsC`, `srvKVInvsA`, `kvNameTiesM`.

## Verdict: all 24 SOUND

- Every occurrence is an ignored parameter (`_cmp` of `cmpEntryOk`, `plainEntryOn`, `plainEntryM`, `bootCfg`;
  `acModesOk`, constant `True`) or an equality tie between two `cmp` values (`kvSame`, `kvCongr`, `srvReqFieldsAt`'s
  `ρ.kv.cmp = E.cmp`, `kvTieM`, `srvKVInvs`, `envAgree`, `kvNameTiesM`, `srvKVInvsA`). `kvModel`, `kvFold`,
  `crevOf`, `kvCpOk`, `kvCmpPermit`, `reqPropOk(On)` read other fields only. So `kvInv`/`kvInvOn` mean the same at
  every `cmp`.
- Polarity: in all 24 the ties are in the precondition (`etcd_noRefusal`: the hypothesis `isServerReq`), positive,
  under `∃` where bound (`memberUpL`'s `E`, `srvKVFacts`' `γr`, the watch messages' parts); universal occurrences are
  only on a wand's left. Dropping them claims more.
- Why the stronger claims hold: map each new instance to the old one with every `cmp := false` (the default). Every
  tie then holds, every other conjunct is unchanged (nothing reads `cmp`), record equalities are preserved. Inside
  invariants and protocols (`kvInv`, the watcher invariants, the watch message predicate) both directions hold (drop
  the positive ties; set the inner `cmp`s to `false`). No ghost state stores a `KVNames`/`AEnv`/`DistView`, so no
  hidden agreement pins a `cmp` value.
- The axiom constant `etcdSvcRest : DistView → w64 → GrpcSvc` (`examples/etcd/dist/S2Interim.lean:53`, no law) takes
  a `DistView` whose `kv` carries `cmp`; read as "the old constant at `cmp = false`", every axiom is preserved.
- Per axiom: `leaseTimeToLive`, `rangeStream` (pre `isServerReqM`/`isServerReadM`, posts name no `cmp`);
  `monitorClusterVersions`, `monitorStorageVersion` (`srvMonitorPermitM`/`isServerReqM`); `NewPeerHandler_dist`
  (`isServerReqM` + `srvPeerServeOk`'s `∃ on, isServerReadM`); `Serve_dist` (post `True`; `kvCongr`, and in
  `memberUpL`/`memberUpOnL` `envAgree` and the request/read ties); `Watch_dist`, `RequestProgress_dist` and the 14
  `authd.*` (through the client facts' `srvKVFacts`, `∃ on γr, … kvSame γr.kv V.kv`; posts name no `cmp`);
  `etcd_noRefusal` (conclusion mentions neither `E` nor `ρ`).

## Reads outside the 24 (theorems only; B′ handles them)

`imageAt` (`mvcc.keyImageM γk.cmp`, which branches; users only in its file and `stop_imageAt`) → `keyImageM true`.
`srvModeOk` (stopped ⇒ `cmp = false`) with `cfgOk`'s `retention ≠ 0 → cmp = true` → `bootContract`'s `.stopped`
case gains `retention = 0`. `cfgOk`'s `cmp = true → on = false`: consumed by nothing, dropped. `NewServer`'s
`cmp = true → …` callee hypotheses → unconditional. The examples' literal `cmp = true`/`false` facts (dist `Start`,
`CompactWorkDefs`, k8s `CompactorShares`/`ClusterN`, `ClusterStart`, `ClusterStartD`, restartN, the allocators,
`Results`) are proof-internal and go with the field. `ServeK`'s post tie `E.cmp = E₀.cmp` (claims less) goes.
No bug in the verified Go code.
