# Axiom review: the four axioms reaching `srvKVInvsOn`, at auth on with compaction (the `cmp` removal's Stage B)

2026-12-06. Asked by coordinator-E (#84 7452828035) before Stage B's edits land. Four fresh non-author reviews
(the `axiom` skill, one per axiom), at `lean` `48fde23594` + the draft (`685bbf7729`), Go read at the etcd fork's
pin `a86c6b486` (`etc/goose.py`).

## The change reviewed

Stage B (`notes/nocmp-b-draft.md`, ledger "the `cmp` removal's Stage B"): `srvKVInvsOn`
(`Proof/.../etcdserver/KVApplyOn.lean`) loses `γr.kv.cmp = false`; `kvCpOk` loses `γk.cmp = false → c = -1`; the
admission gates (`plainEntryM`, `plainEntryOn`, `cmpEntryOk`) admit a compaction at any mode. `srvKVInvsOn` is the
auth-on half of the server's persistent invariants (`srvKVInvsM true`, `ServerOnDefs.lean:278`), in the
preconditions of four axioms through `isServerReqM E.authOn`/`isServerReadM E.authOn`. The precondition weakens:
the axioms claim more (auth on over a store that compacts). Before B the auth-on branch was unsatisfiable whenever
the cluster could compact, so the ax32 review at `cmp = true` (the no-mode plan's) was vacuous there. In Go, auth
composes with compaction: the auto-compactor's `srv.Compact` (`server.go:381`, `v3_server.go:383`) proposes with no
token (`AuthInfoFromCtx` at `:1106` finds none: an empty principal), and `Compaction` is in neither
`needAdminPermission` (`auth.go:244`) nor `authApplierV3`'s overrides (`apply/auth.go`).

## Verdicts: all four SOUND

**`EtcdServer.leaseTimeToLive.wp_proof`.** Its post names only the lessor's state (`leaseTTLAt`, `leaseAbsentFrom`,
`lessorLb`, `leaseTTLRow`: `InvLessor.lean`, `LeaseRead.lean`), never `γr.kv`, `cmp` or a revision. The lowercase
`leaseTimeToLive` (`v3_server.go:636-696`) does no auth check and reads no KV revision: the header is the literal
`&pb.ResponseHeader{}`; `le.Keys()` reads the lease's item set; mvcc compaction never calls the lessor (`server/lease`
names no `Compact`). The forwarded path's leader handler (`leasehttp/http.go:122-139`) is the same. Compaction adds
no error.

**`EtcdServer.rangeStream.wp_proof`.** `rangeChunkIs` states no revision; `rangeReadErr` allows `ErrCompacted` and
`ErrFutureRev` in both modes. Compaction reaches `rangeStream` (`v3_server.go:197`) below the floor on the first page
(`ErrCompacted` before any `Send`) or between pages past the pinned `headerRev` (`ErrCompacted` from the next
`txn.Range`/`txn.Count`, chunks already sent having met `rangeChunkIs`), never within a page (`store.Read` holds
`s.mu.RLock`, `Compact` takes `s.mu.Lock`). `More` still implies a non-empty page. The earlier evidence
(`notes/axiom-review/rangestream.md`, `TestCompactMidStream`, auth off) carries over: auth's wrapper does not touch
this path.

**`etcd_dist.NewPeerHandler_dist.wp_proof`.** Its statement is the unlinked theorem `NewPeerHandler_dist.wp_proofG`'s
(`NewPeerHandlerDistProof.lean:145`), proved from the routes' specs, none of which names `crev`, `cmp` or
`dbImageOn`. The post's claims on answers are `raftRespOk` (`Stream.lean:599`): not 403/410 on `/raft` and snapshot,
`/members` well formed, `/leases/internal` 200 decodes; no compaction outcome gives 403 or 410. hashkv answers a
compacted or future revision with 400 (`corrupt.go:557`), its spec on mvcc's API only. The snapshot route forwards
`N.img i D` without reading it; compaction writes only the `key` bucket and the meta records, outside
`restBuckets`. Lease, downgrade and version routes read no KV state.

**`etcd_dist.Serve_dist.wp_proof`.** The auth-on table `etcdSvcOn` (`S2Interim.lean:392`, `SvcOnDefs.lean`): every
unary entry's error arm is unconstrained (`□ ∀ d, Ψe d`); no Compact entry (only the auto-compactor compacts under
auth). Range success (`rangeStOkV`, `client/v3/KVService.lean:2433`) is a full-history read, which etcd delivers
between the floor and the head (`kvstore_txn.go:74-83`; `s.mu` excludes `Compact` for the read). Txn gets are at
revision 0 only (`txnModelIn`, `txnPlain`/`txnPlainL`), never compacted (`updateCompactRev` refuses a future
revision). A compaction entry is `kvEntry`'s model under auth too (`KVAuthModelDefs.lean:441-453`), neither an admin
nor an auth-checked kind; the empty-principal header is `hdrBindV`'s first disjunct. Watch (`watchSrvAtVOn`,
`SvcOnDefs.lean:429`): the permit clause `W.crevOk c -∗ c = -1 ∨ kvCmpPermit Γ.kv c` already covered compaction;
Go's compaction handling is the auth-off one (auth checked at create only, `v3rpc/watch.go:289`).

## Left to the proofs (not these axioms)

- That the auto-compactor's proposals meet `kvCmpPermit`/`compactPropOk` under auth: B's compactor contract and
  3a-ii's claim (off mode has the same obligation).
- `dbImageOn`'s docstring (`ImageOn.lean:108`, "`-1`: an auth-on log compacts nothing") is false after B: 3a-ii.

## Go observations

No etcd bug found on these paths. A design note, not a crash: with auth on, the peer `/members/hashkv` route serves
`HashByRev` at any revision without authentication (only the cluster-ID header is checked).

## Round 2: the addendum's definitions (#84 7453031176, OK 7453045847)

Three more fresh non-author `axiom` passes, Go at the pin `a86c6b486`, against the addendum's edits: `srvApi.crevOk`
loses `⌜cmp = false → c = -1⌝`; `etcdCompactSpecV/W` lose `cmp = true`; `reqPropOk`'s compaction form loses
`cmp = true ∧`.

- **`monitorClusterVersions`** (`reqPropOk`, premise side): SOUND. It proposes cluster-version updates only, never
  a compaction, so the compaction form of its admission is never used.
- **`Serve_dist`** (`etcdCompactSpecV` a promise; `srvApi.crevOk` in its premise through the KV invariants):
  SOUND. The auth-off table's Compact entry is the only one (`S2Interim.lean:358`; `etcdSvcOn` has none). The Go
  path `kvServer.Compact` (`v3rpc/key.go:139`) → `EtcdServer.Compact` (`v3_server.go:383-432`) →
  `applierV3backend.Compaction` (`apply/backend.go:66-80`) → `store.Compact` (`mvcc/kvstore.go:197-222`) reads
  nothing corresponding to the mode. `ErrCompacted`/`ErrFutureRev` are allowed errors, never refusals, and
  `physical = false` keeps `<-Physc` unreached. The success header carries the ids (`header.go:40-61`). The watch
  binding law `W.crevOk c -∗ c = -1 ∨ kvCmpPermit` (`S2Interim.lean:283`) keeps its conclusion.
- **The 17 dist client axioms** (`RequestProgress_dist`, `Watch_dist`, the 15 `authd.*_dist`; both changed
  definitions on the premise side): SOUND. `srvApi.crevOk` reaches them only inside the per-stream guard
  `□ (watchSrvFacts V -∗ isWGS V G)` (`InvWatch.lean:1485`). The posts' compaction clause is `cmpOkOf` (`0 ∨
  kvCmpPermit`, `WatchStateDefs.lean:160,322`), mode-free. A compacted watch start comes back as the error case
  (`watcher_group.go:255`, `v3rpc/watch.go:457`, `client/v3/watch.go:740,127`). Progress goes to synced watchers
  only (`watchable_store.go:528`). A compacted PrevKV is nil, which `prevKvOk` admits. The `authd.*` axioms assume
  auth on, whose table has no Compact entry.

No etcd bug found. (The tombstone-at-the-compaction-revision bug is fixed at the pin.)

**The final `srvKVInvsOn` text** (coordinator-E #84 7453827298) also has `γr.kv.cret = E.cret` in its pure part
(`⌜γr.kv.lm = E.lm ∧ γr.raft.pre = [] ∧ γr.kv.cret = E.cret⌝`, the mirror of `srvKVInvs`'s tie, added for the
compactor with auth on). The verdicts above cover it: the conjunct only strengthens the four axioms'
preconditions, and none of their arguments uses the retention.

In-process, the deleted conjunct's only user was `client.srvOnce_noCmp`. Stage D replaces it by the workloads'
plans (`etcdstart.srvOnce_of_plan`; authkv's history invariant and authlease's cell now carry `changesOnce`).
