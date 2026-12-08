# Review: C2, `writeGrantG` gains the requested log's lower bound at the grant's prefix (#84 part 2)

**Fresh non-author review, 2026-12-07.** Branch `p2-c2/2026-12-07`, the two commits `8b30448bf6` and `22d3fef915`
(`git diff 9ceeefeb83 22d3fef915`; the later merge of `lean` is not reviewed). The ledger entry is the last
"2026-12-07: `etcdserver.writeGrantG` gives no lower bound ..." of `notes/specs-only/ledger.md`.

**Sources.** Go: etcd at the pin `a86c6b486` (the fork `upamanyus/etcd`, module cache copy
`github.com/upamanyus/etcd/server/v3@v3.0.0-20261205215301-a86c6b48653c`). Lean: read only, no Lake or Lean run, so
this review does not check that the branch builds.
**Go check:** none. The new conjunct is a ghost fact that the proved commit step reads off the requested log's
authority. The only Go fact behind it is raft's log matching: members apply the same committed entries in index
order. A cluster test would observe only that, and this repository's raft proof and etcd's own robustness tests
already cover it (§2).

**Verdict.**
- `Serve_dist.wp_proof` (its auth-on half) claims more and **survives**. The table's five auth-on write entries
  now promise the caller's update a lower bound `monoListLbOwn Γ.kv.rlog L` at the grant's prefix. The axiom does
  not have to supply this from outside: it is proved below the axiom. The commit step's granted arm proves it
  (`kv_prop_au_on`, `ProposeOn.lean:884-921`). `kvWriteC2_law_holds` and `leaseWriteC2_law_holds` then carry it to
  the member's handlers, and the `…_M` lemmas carry it to the entries.
- The five client axioms whose premise is `writeAuD` claim more and **survive**: `KV_PutOn_dist`,
  `KV_DeleteOn_dist`, `Txn_CommitOn_dist`, `Lease_GrantOn_dist` and `Lease_RevokeOn_dist`. When the write commits,
  the update is told that `L` (the entries committed before the write's entry) is a prefix of the cluster's
  requested log. In the real code this holds by raft's commit and etcd's in-order apply. The axioms' replies
  already claimed the same facts at one `L` through `writeCheckedD` (`srvReqLogLb γR L ∗ authHistLb … L ∗
  grantedAt … L`). The new claim only says them earlier, at the commit, and ties them to the `L` that `σ` folds.
- `EtcdServer.monitorClusterVersions.wp_proof` reaches `writeGrantG` through its precondition's permit
  (`srvMonitorPermitM` → `reqPropOkM` → `reqPropOkOn`'s write arm). This review's first version missed it; the
  coordinator's `nomention` run found it (§6). In form it claims more. In fact the precondition means the same as
  before: for a monitor's request the write arm's pure conjunct `reqKVOp … = some op` is false, so that arm is empty
  whatever grant it names. It **survives** and is unaffected.
- Every other axiom that reaches `writeGrantG` does so through the table (`etcdSvcOn`, via `etcdAddrAt`,
  `membersAt`, `etcdAddrAtW`). For those axioms the change is premise-only or re-exports a premise fact (table
  below).
- No counterexample, and no false fact can be derived from the axioms together (§3).
- The renaming is exact (§4).
- No Go bug, and no bug in this repository's specs.

## 1. What changed

- `writeGrantG γk Gb rq₀ L₀ σ` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/ProposeOn.lean:357`) gains
  `monoListLbOwn γk.rlog L`, after `authHistLb γk (admStates γk L)`. This is the grant a write's update is told when it
  fires: `kvAu1G γk f G Q`, `InvRequest.lean:1324`, whose atomic postcondition carries `G σ`, so the committer
  supplies it.
- It is produced in `kv_prop_au_on`'s granted arm:
  - The KV invariant holds `HL : srvRLog γ (L ++ [e])`, the requested log's half-authority just after the commit
    appended `e` (`srvPropAu1`, `SrvRaftLog.lean:722`).
  - `monoListLbOwn_get` gives the lower bound at `L ++ [e]`.
  - `monoListLbOwn_le` narrows it to `L`.
  - The invariant's tie `γk.rlog = γ.raft.log` (`Hok.2.2.2.2.2.2.1`) moves it to `γk.rlog`.
- The consumers drop the new conjunct with `-` in their intro patterns (`writeGrantG_granted`, `writeGrantG_grant_fresh`,
  `akGranted_of_writeGrantG`) or carry it along (`writeGrantG_mono`, `_mono_with`). `writeGrantG_kvCongr` uses
  `kvCongr`'s `rlog` field.
- The dist copies are deleted:
  - `authon.writeGrantGL` and `txnGrantGL` (the latter renamed `txnGrantG`);
  - `opGrantTL`, `kvOpAuOnL`;
  - `etcd{Put,Delete,Txn}SpecOn{W,}L`;
  - `etcdLease{Grant,Revoke}SpecOn{W,}L`;
  - `lease{Grant,Revoke}PermitML`.

  The table entries in `SvcOnDefs.lean` now read `writeGrantG`/`txnGrantG`. No stale reference to a deleted name is
  left in `Proof/`, `Spec/` or `notes/STATUS.md`.
- `Serve_dist.kvWriteC2.law` and `leaseWriteC2.law` (`dist/AuthOnKVLaws.lean`) are restated at the member's own
  specs and proved (`dist/AuthOnKVLawsLinked.lean`):
  - from `client.etcd_kvRunOksM` at `wl := none`;
  - from `client.etcd_leaseRunOks_on`, the part of `etcd_lease_auth_served_on` before `grpc.serve`, now a theorem
    of its own.

  Both are theorems. No linked result uses them yet.

## 2. The Go argument: at the commit, `L` is a prefix of the requested log

The update fires at the commit, inside `srvPropAu1`: the requested log grows from `L` to `L ++ [e]`, where `e`
holds the proposal's bytes at the next index. The requested log `γ.raft.log` is raft's committed log less fillers
and empty entries (`SrvRaftLog.lean:386-392`, `srvReqLogLb` `:438`). There is one for the cluster
(`KVNames.rlog`, `InvRequest.lean:202-206`). So `L` is, by construction, the requested log just before `e`. The
claim fails only if there is no single committed sequence, or if the write is applied after some state other than
the fold of the entries before it. In the Go, neither happens:

- **One committed sequence.** Raft's commit index only grows over a log that all members agree on below it (log
  matching and state machine safety). These are the raft results this repository proves (`isCommittedLogLb_agree`,
  used by `srvRLogLb_prefix`, `SrvRaftLog.lean:415-425`).
- **Applied in index order, with no gap.**
  - `raftNode` hands each `Ready`'s `CommittedEntries` to the apply loop as one `toApply`
    (`etcdserver/raft.go:229-247`).
  - `applyEntries` panics if the batch starts past `appliedi+1` and drops the entries already applied
    (`server.go:1227-1242`).
  - `apply` walks the batch in order, setting the applying consistent index before each entry
    (`server.go:1936-1979`).
  - `applyEntryNormal` applies each normal entry and then moves the consistent index to it
    (`server.go:1983-2021`).

  So the write at index `i` is applied on the state left by the entries at indices `< i`, which is the fold of
  `L`.
- **Granted at `L`.** The auth check runs at apply time, on the state after `L`:
  - `authApplierV3.Apply` sets the header's user and auth revision, and checks admin permission (`apply/auth.go:43-63`);
  - `Put` checks `checkPutAuth`, then `IsPutPermitted` (`auth.go:65-75`), and similarly for the other operations.

  A refused write changes nothing. The model mirrors this: the update fires only in the `grantedAt … L` arm
  (`by_cases hg`, `ProposeOn.lean:878`).

So at the moment the update fires, `L` is a prefix of the cluster's requested log, and `monoListLbOwn γk.rlog L`
holds. It also holds at a member that is behind, or that learns the entries by snapshot: the fact is about the
cluster's log at the commit, not about any member's applied index.

## 3. Reach, per axiom (polarity read by hand)

`writeGrantG`/`txnGrantG` appear in an axiom's unfolded statement in three ways. The third is
`reqPropOkOn`'s write arm, under `srvMonitorPermitM`, in `EtcdServer.monitorClusterVersions.wp_proof` (§6). It
was missed below at first; the claim below that no other axiom reaches them is corrected by §6. The other two:
- in `opGrantD`, under `writeAuD` (`dist/AuthViewDist.lean:133-151`): the five client axioms;
- in `etcdSvcOn`'s auth-on write entries (`S2Interim.lean:392`, entries in `SvcOnDefs.lean`), through `etcdSvcW`,
  `etcdAddrAtW`, `etcdAddrAt`, `membersAt`, `servedBy`, `kvClientAt`, `userClientAt`, `authClientAt`,
  `leaseClientAt` and `watchClientAt`.

Besides `monitorClusterVersions` (§6), no other axiom of `etc/tcb-baseline.txt` reaches them. The first version
of this review said "no other axiom" outright, and that was wrong. The `nomention` run (§6) confirms the rest.
The candidates checked by reading:
- `etcd_noRefusal`, whose `isServerReqM` holds no `writeGrantG`: the stored grant is the proved apply's;
- the other `EtcdServer.*` axioms;
- the `grpc.*` and `pb*T_reg` axioms;
- `bootstrap.*`.

`ServeDistR`, `ServeK` and `ServeDistCanonical` are definitions only (their docstrings say so, and no axiom states
them).

| Axiom | Where it meets `writeGrantG` | Polarity | Verdict |
|---|---|---|---|
| `etcd_dist.Serve_dist.wp_proof` (`dist/ServeDist.lean:120`) | premise `etcdAddrAtW a Γ wl mid`, at `Γ.auth = true` `etcdSvcOn`: the axiom must serve the table, so each write entry's update must be told the stronger grant | claims more | survives: proved below the axiom (handler → `client.etcd*SpecOn` via `kvWriteC2_law_holds`/`leaseWriteC2_law_holds` → entry via `etcdPutSpecVOn_M`, `etcdDeleteSpecVOn_M`, `etcdTxnSpecVOn_M`, `etcdLease{Grant,Revoke}SpecVOn_M`); §2 for the Go |
| `authd.KV_PutOn_dist.wp_proof` (`KVPutOnDist.lean:58`) | precondition `writeAuD … (.put …)`: the update the call fires is told `opGrantD` = `writeGrantG` | claims more | survives (§2; `writeCheckedD` already claimed the same facts at one `L`) |
| `authd.KV_DeleteOn_dist.wp_proof` (`KVDeleteOnDist.lean:56`) | `writeAuD … (.deleteRange …)` | claims more | survives |
| `authd.Txn_CommitOn_dist.wp_proof` (`TxnCommitOnDist.lean:64`) | `writeAuD … (.txn t)`: `∃ tw, writeGrantG … (irrTxn tw)` | claims more | survives |
| `authd.Lease_GrantOn_dist.wp_proof` (`LeaseGrantOnDist.lean:56`) | `writeAuD … (.leaseGrant id ttl)` | claims more | survives |
| `authd.Lease_RevokeOn_dist.wp_proof` (`LeaseRevokeOnDist.lean:56`) | `writeAuD … (.leaseRevoke id)` | claims more | survives |
| the same five, second route | premise `userClientAt`/`leaseUserAt` → `membersAt`/`etcdAddrAt` (the table); posts' `servedBy` inside `writeCheckedD` | premise-only; `servedBy` re-exports the premise's address fact | unaffected |
| `authd.KV_GetOn_dist`, `Lease_LeasesOn_dist`, `Lease_TimeToLiveOn_dist`, `Auth_{AuthEnable,RoleAdd,RoleGrantPermission,UserAdd,UserGrantRole}_dist`, `WatchOn_dist`, `Watch_dist`, `RequestProgress_dist` | premise `userClientAt`/`authClientAt`/`leaseUserAt`/`watchClientAt` → the table | premise-only (and posts' `servedBy` re-exports, where present) | unaffected |
| `authd.New_user_dist.wp_proof` (`NewUserDist.lean:51`) | premise `membersAt eps Γ`; post `servedBy eps Γ mid` | premise, plus the same fact re-exported | unaffected |
| `EtcdServer.monitorClusterVersions.wp_proof` (`EtcdServer__monitorClusterVersions.lean:24`) | precondition `srvMonitorPermitM on s E ρ` → `reqPropOkM` → at `on = true` `reqPropOkOn`'s write arm `kvAu1G … (writeGrantG …) Q` | in form, claims more (a weaker precondition); in fact unchanged: the arm is empty for monitor requests | survives (§6) |
| `grpc.ClientConn.Invoke.wp_proof`, `grpc.Server.Serve.wp_proof`, `grpcSrvAtLis` | generic in the spec/table: no text change | the relay: a caller holding the address may now call a write entry with an update told more, true exactly when `Serve_dist` meets the table (row 1) | unaffected text |

Why no false fact follows from the axioms together:
- The new conjunct is a lower bound of one monotone list, `γk.rlog`, whose authority only the KV invariant holds
  (`srvRLog`, two halves).
- Every lower bound handed out, in proofs or in these axioms' claims, is of the log as it really grew. Lower bounds
  of one list are always comparable and below the authority, so no combination contradicts.
- At one `L`, the update now holds:
  - `L₀ <+: L`;
  - `grantedAt … L`;
  - `authHistLb … L`;
  - `kvStateOf (kvModel γk L) … = σ`;
  - and now `monoListLbOwn γk.rlog L`.

  Each holds of the real run (§2). The first three with the log bound are exactly `writeCheckedD`'s, which the five
  axioms already claimed. The new link is between `σ`, the state at which the update fires, and a log prefix. In
  the Go that is the in-order apply, and the KV invariant already ties `etcdKV σ` to the requested log's authority.

Polarity per the ledger is confirmed. The ledger's reach names only `Serve_dist` and the five client axioms. The
premise-only rows above complete it and change nothing.

## 4. The renaming is exact

- **`writeGrantGL` vs `writeGrantG`.** The deleted `SvcOnDefs.lean` body of `writeGrantGL` is:

  ```
  ∃ hm L, Gb hm ∗ authHistLb γk (admStates γk L) ∗ monoListLbOwn γk.rlog L ∗
    ⌜L₀ <+: L ∧ grantedAt γk (apply.withHeader rq₀ hm) L ∧ kvStateOf (kvModel γk L) (kvLeases γk L) = σ ∧
      ∀ g, rqRevGrantId γk.lm rq₀ = some g → ∀ r ≤ σ.rev, ∀ kv ∈ (σ.at r).kvs, kv.lease ≠ W64 0 → kv.lease ≠ g⌝
  ```

  The new `writeGrantG` (`ProposeOn.lean:357-364`) has the same body, token for token, with the same parameters.
  The table entries `etcdPutSpecVOn`, `etcdDeleteSpecVOn`, `etcdLeaseGrantSpecVOn` and `etcdLeaseRevokeSpecVOn`
  change only the constant's name.
- **`txnGrantGL` vs `txnGrantG`.** `txnGrantGL` (deleted) is `∃ tw, ⌜tw.toModel = t⌝ ∗ writeGrantGL γk Gb (irrTxn tw) L₀ σ`.
  `txnGrantG` (`SvcOnDefs.lean:233`, new, same namespace `authon`) is the same with `writeGrantG`. There is no other
  `txnGrantG` in the tree. `etcdTxnSpecVOn` changes only the name.
- **Lease specs at auth on.** `client.etcdLeaseGrantSpecOnW` (`LeaseSpecs.lean:162`) is the deleted
  `etcdLeaseGrantSpecOnWL` text with `leaseGrantPermitM E.authOn` in place of `leaseGrantPermitML`. At
  `E.authOn = true`, `leaseGrantPermitM true` (`LeaseReqOn.lean:77-83`) is `∀ id, ∃ L₀, srvReqLogLb γ L₀ ∗ kvAu1G γk
  (kvOpStep (.leaseGrant id ttl)) (writeGrantG γk Gb (irrLeaseGrant id ttl) L₀) (Q id)`, the deleted `…PermitML`
  body. The same holds for `LeaseRevoke` (`:208`, `leaseRevokePermitM`, `:85-90`). The `_M` proofs in
  `AuthOnLeaseW.lean` do `rw [hon]; simp only [leaseGrantPermitM]`, which relies on exactly this.
- **Put, Delete and Txn.** `client.etcdPutSpecOnW`, `etcdDeleteSpecOnW` and `etcdTxnSpecOnW` (`KVServiceOn.lean:62`,
  `:338`) are the deleted `…WL` texts, with `v3rpc.kvOpAuOn` in place of `kvOpAuOnL`. `v3rpc.opGrantT` and
  `kvOpAuOn` (`ServerKVOn.lean:239-258`) are the deleted `opGrantTL` and `kvOpAuOnL` with `writeGrantG`.

## 5. Notes

- `etcd_leaseRunOks_on` (`AuthnServedOn.lean`) is a pure extraction: `etcd_lease_auth_served_on` now calls it, with
  the same premises less `grpcServerAt`, and then `grpc.serve`. There is no trust change.
- The ledger's decision line asks for `nomention writeGrantG` with polarity. The worktree holds an uncommitted
  collection input `nom-c2.txt` (`nomention writeGrantG`, `txnGrantG`, `etcdSvcOn`) but no committed collection.
  This review is the by-hand polarity reading. The coordinator has since run that `nomention` check; its result is
  in §6.

## 6. Addendum (2026-12-07): `EtcdServer.monitorClusterVersions.wp_proof`, and the `nomention` run

**The `nomention` run.** The coordinator ran `etc/tcb-report.py` with `nomention writeGrantG`, `txnGrantG` and
`etcdSvcOn` over all roots, on a full build at `p2-c2` `4e33ca9ff1`. It found 55 (axiom, name) pairs:
- `EtcdServer.monitorClusterVersions.wp_proof`, for `writeGrantG` only;
- for both `writeGrantG` and `txnGrantG`: `Serve_dist`, `Watch_dist`, `RequestProgress_dist`, and the 15 `authd`
  client axioms (`Auth_AuthEnable`, `Auth_RoleAdd`, `Auth_RoleGrantPermission`, `Auth_UserAdd`, `Auth_UserGrantRole`,
  `KV_DeleteOn`, `KV_GetOn`, `KV_PutOn`, `Lease_GrantOn`, `Lease_LeasesOn`, `Lease_RevokeOn`, `Lease_TimeToLiveOn`,
  `New_user`, `Txn_CommitOn`, `WatchOn`);
- the remaining pairs, for `etcdSvcOn`.

All of these are in §3's table except `monitorClusterVersions`. The by-hand reading had missed it, and its "no
other axiom" claim is corrected above.

**The path.**
- The axiom (`Proof/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__monitorClusterVersions.lean:24`, spec in
  `Spec/…/EtcdServer__monitorClusterVersions.lean`) takes `srvMonitorPermitM on s E ρ` in its precondition.
- `srvMonitorPermitM` (`MonitorsOn.lean:67`) holds `□ ∀ rq Gb, ⌜monitorReq lid rq⌝ -∗ reqPropOkM on ρ.raft ρ.kv Gb rq
  (fun _ _ => True)`.
- At `on = true`, `reqPropOkM` (`ReqOn.lean:792`) is `∀ hm, reqPropOkOn γ γk Gb rq hm _`.
- The second disjunct of `reqPropOkOn` (`ProposeOn.lean:549`), its write arm, holds
  `kvAu1G γk (kvOpStep op) (writeGrantG γk Gb rq₀ L₀) Q`.

**Polarity.** The permit is a resource the caller hands in, and the axiom may spend it to propose. Inside the
permit, `writeGrantG` is the `G` of a `kvAu1G`: the committer supplies it, and the update's builder receives it
(`InvRequest.lean:1324`). A stronger `writeGrantG` makes the write arm easier to build, so the precondition is
weaker and, in form, the axiom claims more. This is the coordinator's reading, and it is right as far as the text
goes.

**The write arm is empty for every request the permit covers.** The arm's pure conjunct includes
`reqKVOp (apply.withHeader rq₀ hm) = some op`. `monitorReq lid rq` (`InvMonitors.lean:64`) forces
`apply.dispatchKind rq` to be `.clusterMemberAttrSet` or `.clusterVersionSet`, and `dispatchKind` ignores the
header (`dispatchKind_withHeader`, `KVLemmas.lean:1077`). `reqKVOp` (`KVModelDefs.lean:119-127`) is `none` for
every kind but the six KV ones. So for each `rq` the permit quantifies over, the write arm is equivalent to
`False`, whatever grant it names.

The disjunction, the permit and the axiom's precondition are therefore the same set of resources before and after
the change. The only constructor of the permit, `srvMonitorPermitM_of` (`MonitorsOn.lean:76-104`), takes the first
arm (`ileft`) in both modes. The change is a no-op in meaning for this axiom: it claims more in form, nothing in
fact.

**Of the Go code.** Nothing new to check:
- `(*EtcdServer).monitorClusterVersions` (`server.go:2249`) calls `Monitor.UpdateClusterVersionIfNeeded`
  (`version/monitor.go:56-60`).
- That calls `serverVersionAdapter.UpdateClusterVersion` (`adapters.go:43-45`), which calls `updateClusterVersionV3`.
- `updateClusterVersionV3` proposes only `InternalRaftRequest{ClusterVersionSet: …}` (`server.go:2354-2357`), a
  `.clusterVersionSet` request, never a KV write.

The axiom's other content is unchanged by C2. **Survives** (unaffected).
