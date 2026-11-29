# nomode N2: `kvModelM` merged into `kvModel`

The no-mode plan's N2 ("model twins", `~/coordinator-notes/plans/nomode-packet.md`, staging plan v2: "N2 (model
twins; mode ≈−72) after N1b-2: A server ∥ B examples/k8s/client") was scoped down by coordinator-E (2026-11-29,
#24) to its one equivalence: the auth mode's KV model `kvModelM` is gone, every use names `kvModel`. Ledger:
`notes/specs-only/ledger.md`, 2026-11-29, "`kvModelM`".

## Why the rest of N2 is deferred

A survey of what each twin merge touches (a Lean script over the main tree's root group: which of this
repository's axioms, and which `Link`/`Results` theorems, reach each definition through definitions' bodies)
found that the packet's "mostly mechanical" N2 is not:

- **Dropping `st₀` from the auth-on stack** (the 193 renames `kvModelOn γk srvAuthSt0` → `kvModel γk`, (a)-2):
  equivalent (the stack is only ever at `srvAuthSt0`), but `kvModelOn`, `kvLeasesOn` and `kvInvOn` are reached by
  the six axioms below, `etcd_dist.Serve_dist.wp_proof` (the etcd_safe lead's) among them. Deferred to N3.
- **One lease table over the fold** (`appliedTableM`, `srvRestM`, `srvRestRM`, `srvRestRpM`, `imageLeasesAtM`
  → `appliedTable` at `kvLeases`, item 5): no axiom reaches them, but the auth-off table (`kvTableOf`) is the
  fold's only on logs with no `AuthEnable`; eleven statements of `etcdserver/Results.lean` reach it
  (`request_delivered`, `applyAll_model`, `applyEntries_model`, `applied_log_at`, `server_run`, `server_start`,
  `server_Start`, `start_gives_views`, `server_new_auth_on`, `server_built_gap_on`, `server_apply_all_snap_m`), and
  the auth-off grant/revoke arms it re-proves are the ones N3 deletes. Deferred to N3.
- **`kvStM`** (item 3): not an equivalence (auth off, `kvStOff` has no lease table); it changes `isServerReadM false`,
  in the precondition of `rangeStream.wp_proof`, `leaseTimeToLive.wp_proof` and `Serve_dist`, and would weaken
  the client's `readQ_of_ansM` (`on = false ∨ lm = .none → lt = []`). Deferred to N3/N4.
- **`logShapeM`** (item 4): not an equivalence (auth off excludes admin entries); merging it weakens the premise
  of `apply.specAt`, `applyEntries.specBatchAt`, `applyAll.specBatch`, so the auth-off apply proof would have to
  take admin entries: N3's survivor change. Deferred to N3.

## Trusted-visible definitions: before / after

`kvModelM` and `kvLogsOkM` are reached by six axioms: `EtcdServer.monitorClusterVersions.wp_proof`,
`EtcdServer.monitorStorageVersion.wp_proof`, `EtcdServer.rangeStream.wp_proof`,
`EtcdServer.leaseTimeToLive.wp_proof`, `etcd_noOtherRefusal` (through `isServerReqM`/`isServerReadM`, the
applied index's invariant) and `etcd_dist.Serve_dist.wp_proof`. Each claims the same as before.

`kvModelM` (`KVModelM.lean`). Before:

```lean
def kvModelM (on : Bool) (γk : KVNames) (L : List EntryModel) : mvcc.Log :=
  match on with
  | false => kvModel γk L
  | true => kvModelOn γk srvAuthSt0 L
```

After: deleted. Evidence, kept in the file (both cases `rfl`; `kvModel` is the fold from `srvAuthSt0` since N1b-2):

```lean
theorem kvModelM_merged (on : Bool) (γk : KVNames) (L : List EntryModel) :
    (match on with
      | false => kvModel γk L
      | true => kvModelOn γk srvAuthSt0 L) = kvModel γk L := by
  cases on <;> rfl
theorem kvModelM_merged_false … : (match false with …) = kvModel γk L := rfl
theorem kvModelM_merged_true … : (match true with …) = kvModel γk L := rfl
```

`kvLogsOkM` (`ServerOnDefs.lean`). Before:

```lean
def kvLogsOkM (on : Bool) (γr : ReadNames) (M : GMap w64 mvcc.Log) : IProp GF :=
  iprop(∃ Lb : List EntryModel, srvRLogLb γr.raft Lb ∗
    ⌜∀ k L, M.lookup k = some L → ∃ A, A <+: Lb ∧
      uint.Z k = uint.Z γr.raft.ai0 + A.length ∧ L = kvModelM on γr.kv A⌝)
```

After: the last conjunct `L = kvModel γr.kv A`. The other definitions that named `kvModelM` (no axiom reaches them)
changed the same way: `kvLogAtM`, `kvNx`, `kvModel_reachable.law`, `restoreArgs.law`, `histLb_model.law`,
`bootStore.law`, `rangeReadOkA`, `srvRevLbA`, `rangeReadOkM`, `txnReadOkM`, `rangeErrAt`, `snapWalkPost`,
`srvSnapAppliedG`, `rangeAnsOkM`, `txnReadAnsM`, `SnapImageFactsOn`, and the specs `EtcdServer.applySnapshot.specSnapM`
(`kvModelM E.authOn`, `kvModelM true`, `kvModelM false` → `kvModel`).

## Statements

- No `Results`/`*Linked`/`TopLevel*` statement changed except where `kvModelM` appeared literally: the client's
  `readQ_of_ansM` (`client/v3/Results.lean`), whose premise `⌜kvModelM on γr.kv L = log⌝` is now
  `⌜kvModel γr.kv L = log⌝` (definitionally equal at each `on`).
- Deleted: `kvModelM`, `kvModelM_false`, `kvModelM_true`, `srvApi.kvModelM_prefix` (`KVStoreLaws.lean`),
  `v3rpc.kvModelM_prefix` (`ClientModel.lean`); their callers use `kvModel_prefix`.
- Mode check: 459 → 445 (`kvModelM`'s `match`, its literal-mode uses).
