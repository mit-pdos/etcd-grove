# Scope assumption S-DG: `clusterVerLogOk` (raftcrash, 2026-12-11)

Named beside kveq's S-R0, S-CH and S-C0 (`notes/crash-dev/kveq.md`, "scope assumptions"), for the coordinator to carry
to E. Coordinator's ruling, 2026-12-11; ledger "K1's `Data` drops what the restart reads back from the backend",
finding (2) (iv).

## Statement

**S-DG: every committed entry's cluster request is one `Recover` accepts** (`clusterVerLogOk L`,
`Proof/go_etcd_io/etcd/server/v3/etcdserver/InvRest.lean:393`, of `clusterVerEntryOk`, `:384-388`):
- no committed `DowngradeInfoSet` request (`dispatchKind rq ≠ .downgradeInfoSet`);
- every committed `ClusterVersionSet` sets a version that parses and is not above the server's (`semverValid`,
  `semverAtMostServer`).

## Where K1 relies on it

`skel/MemConf.lean`'s `memConfAt boot A` (K1's `confAt`, the membership `cl.Recover` reads back after `A`) is the
`members`/`members_removed`/`cluster` buckets of the server's log-derived `restModel`. `restModel` writes nothing for a
`DowngradeInfoSet` (`apply/RestModel.lean`'s `ClusterReq.eff`, `.dg _ => r`: the writer goes through `AEnv.RW`), but Go
stores the downgrade record in `cluster` (`schema/membership.go` `MustSaveDowngradeToBackend`, read back by
`DowngradeInfoFromBackend`, `:210-...`). So `memConfAt` is the buckets Go leaves only on a log with no
`DowngradeInfoSet`. The version half matters to `cl.Recover` itself: `MustDetectDowngrade` panics on a stored version
above the server's (`cluster.go:278`).

## Where the existing proof discharges it

From the KV invariant's workload fact (`logShape`/`logShapeOn`: every committed request is `rqShape`, whose admin
requests are `adminKindOk`, `apply/Chain.lean:473`, which admits no `DowngradeInfoSet` and only accepted versions; the
proposers that reach the log, the client API and the monitors' `monitorReq`, `InvMonitors.lean:64`, meet it):
- `clusterVer_of_rqShape` (`SnapRecvFacts.lean:353`): one request;
- `kv_log_verOk` (`SnapRecvFacts.lean:379`, mode off) and `kv_log_verOkOn` (`SnapRecvOn.lean:450`, mode on): a
  committed prefix;
- `restart_clusterVerLogOk` (`NewServerRFacts.lean:177`): the restart image's log, as the restart contract takes it
  (`bootstrapRestartContract`, "The cluster version").

So S-DG is a workload restriction (no downgrade requests, no cluster version above the binary's), not a new premise:
the dist theorems already take it through `logShape`. A crash proof that uses `memConfAt` must get it the same way
(`kv_log_verOkOn` at the committed bound `Clb C`).
