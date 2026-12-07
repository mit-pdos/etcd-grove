# P5: keep-lease puts in a transaction, Go evidence (kvscw P5, #84)

Author's evidence (kvscw-p5b, 2026-12-06), for coordinator-E's ruling #84 7460644670 (ledger
`notes/specs-only/ledger.md`, "`txn.opPlain` (kvscw P5, #84)"). Not the non-author review condition 2 asks for:
it is the material for it. Fork `upamanyus/etcd` at `a86c6b48653c` (the pin of project `etcd`, `etc/goose.py`).
No Go test written: every claim below is read off the code.

## The question (condition 2)

Does every txn operation applied with `IgnoreLease` carry wire lease `0`, including entries that arrive
through raft from peers and through restart replay?

**Answer: yes, for every member running this code.** Only one code path builds a raft entry with a `Txn`,
it runs `checkPutRequest` on every put of the request, nested ones included, before the proposal, and that
check refuses `IgnoreLease && Lease != 0`. The other ways an entry reaches the apply only carry entries
proposed that way: a peer's entries come from its own proposals, and a restart replays entries this
member or a peer proposed. Not covered: a peer running other code, and a WAL written by something else.
Both are outside what the model assumes of the cluster anyway (every member runs the verified server).

## Paths to a proposal

1. **The only `Txn` proposal**: `server/etcdserver/v3_server.go:376`
   `s.raftRequest(ctx, &pb.InternalRaftRequest{Txn: r})`, in `(*EtcdServer).Txn`, on its writing path (a
   read-only txn returns at `:345-372` without proposing). `git grep 'InternalRaftRequest{Txn'` over
   `server/` (tests excluded) finds no other. `raftRequest` (`:1046`) → `processInternalRaftRequestOnce`
   (`:1092`) only stamps the header (`ID`, `Username`, `AuthRevision`), marshals (`proto.Marshal(r)`) and
   proposes (`s.r.Propose(cctx, data)`, `:1147`): no field of the txn changes.
2. **The only callers of `(*EtcdServer).Txn`** (`RaftKV.Txn`): `api/v3rpc/key.go:130` (`kvServer.Txn`),
   reached through `quota.go:70` (`quotaKVServer.Txn`, the server registered with grpc). `kvServer.Txn`
   runs `checkTxnRequest(r, maxTxnOps)` first (`key.go:119`), returning on any error.
   - `checkTxnRequest` (`key.go:202-231`) runs `checkRequestOp` on every op of `Success` and of
     `Failure`. `checkRequestOp` (`:351-365`) sends a put to `checkPutRequest` (`:357`) and a nested txn
     back to `checkTxnRequest` (`:361`): every put at every depth is checked.
   - `checkPutRequest` (`key.go:182-193`): `if r.IgnoreLease && r.Lease != 0 { return
     rpctypes.ErrGRPCLeaseProvided }` (`:189-190`).
   - The in-process clients go through the same handler: `api/v3client/v3client.go`'s `New` wraps
     `v3rpc.NewQuotaKVServer(s)` with `adapter.KvServerToKvClient` (`v3lock`, `v3election` and the embedded
     gateway use it); the grpc gateway proxies to the grpc endpoint. `grpcproxy` is a separate process
     that calls a member over grpc.
3. **Auth on**: the same path. The auth interceptors check no request field (they check only for learners),
   and `processInternalRaftRequestOnce` adds only the header.

## Entries from peers (raft)

A peer's message reaches raft through `rafthttp` (`http.go:148`, `:307`; `peer.go:178`, `:196`) →
`(*EtcdServer).Process` (`server.go:701`) → `s.r.Step` (`:722`). A `MsgProp` a follower forwards carries
the `data` its own `processInternalRaftRequestOnce` marshalled (path 1). Committed entries come out of
`raftNode.start`'s `rd.CommittedEntries` (`raft.go:229`) → `applyEntries` (`server.go:1223`) → `apply`
(`:1930`) → `applyEntryNormal` (`:1983`) → `apply.Apply` (`apply/apply.go:27`), which decodes `e.Data`
(`pbutil.MustUnmarshalMessage`, `:29`) and hands the decoded request to the uber-applier unchanged
(`:46`). Every committed normal entry with data was therefore proposed by some member's path 1.

## Restart replay

`bootstrap.go:824` `openWALFromSnapshot` → `w.ReadAll()` (`:838`) gives the entries after the snapshot;
raft hands the committed ones back as `CommittedEntries`, and `apply` (`server.go:1945-1951`) re-applies
those above the backend's consistent index (`ApplyBoth`) and passes the others as `ApplyV2storeOnly`, through
the same `applyEntryNormal` → `apply.Apply` as above. The WAL holds only entries raft appended, which are
proposals (path 1, here or at a peer) or raft's own empty and conf-change entries. A snapshot restore installs
a backend that is already applied: it re-applies no txn.

## The model's step for these operations (unchanged from the P5 ledger entry)

`txn/put.go`: `put` (`:48-69`) writes the previous key-value's lease under `IgnoreLease`
(`leaseID = prevKV.KVs[0].Lease`, `:57-59`) and its value under `IgnoreValue`; `checkAndGetPrevKV`
(`:90-102`) refuses a missing key under either flag (`ErrKeyNotFound`). `checkLease` (`:80-88`) looks up
`p.Lease` **whatever `IgnoreLease` says**, skipping only `NoLease` (`0`). So `checkTxn` depends only on the
state for such a put **exactly when the wire `Lease` is `0`**. Paths 1-2 guarantee that.

## Auth on (condition 2's second part: `Txn_CommitOn_dist`, T4)

Go's auth-on path accepts a keep-lease put exactly when it accepts the plain put at lease `0` with the same key
and `PrevKv`:

- `apply/auth.go:117-121` `authApplierV3.Txn` → `CheckTxnAuth` → `checkTxnPermission` (`:128-138`) →
  `checkTxnReqsPermission` (`:140-189`), which for a put calls `checkPutAuth` (`:153-158`), and recurses into
  nested txns (`:176-184`).
- `checkPutAuth` (`auth.go:73-93`) reads `r.Key` (`IsPutPermitted`), `r.Lease` (`checkLeasePuts`) and
  `r.PrevKv` (`IsRangePermitted`) **only**. It never reads `IgnoreLease` or `IgnoreValue`.
- `checkLeasePuts(…, 0)` (`auth.go:198-205`): `lessor.Lookup(0)` (`lease/lessor.go:458-462`, a map lookup)
  is `nil`, because `Grant` refuses `NoLease` (`lessor.go:282-283`), so it returns `nil`.
- Then `aa.applierV3.Txn`, the same applier as with auth off.

So keying the admission to `au = false` is not needed for truth: with auth on, Go treats the keep-lease
put as the auth-off path does, and the auth model's lease verdict (`leaseGrantedM`, from `txnPutsW_plain`'s
wire lease `0`) agrees with it. Admitting keep-lease puts at auth on would still move T4 ("auth-on
unchanged"), which the ruling reserves to coordinator-E, and `KVNames.au` is not on `lean` (only in m5a's WIP
commits, `ad3ac458e2` and after). **Returned to coordinator-E** (`kvscw/srv-status.md`, "## p5b").

## Where the changed names reach the axioms, and polarity (condition 3; all 24 that mention them)

Paths computed in Lean (2026-12-06, on `7a6befb375`): a breadth-first walk over the constants of each
axiom's statement and of the definitions it unfolds to, printing the shortest chain to each changed name
(`txn.txnPlain`, `txn.txnLeased`, `txnPlainL`, `plainCover`, `apply.rqOk`, `apply.backendStep`,
`apply.leaseExactL`, `apply.txnPre`, `txn.txnRequestIs`). Polarity is read off the drafted P5 (`opPlain`/`opLeased`
widened; a wire fact `IgnoreLease → Lease = 0` added to `requestOpIs`, `rqOk`'s txn arm and `plainCover`'s).
The axioms reach the names through five carriers:

- **(A) The auth-on Txn service entry** `etcd_dist.etcdSvcOn → authon.etcdTxnSpecVOn`
  (`dist/SvcOnDefs.lean:257`): its write arm admits `txn.txnPlain t ∨ (Γ.kv.lm = .revocable ∧ txnPlainL t)`, over
  a `TxnModel` that has no wire lease. Every `etcd_dist` axiom reaches it through `etcdAddrAt`
  (in `servedBy`, `membersAt`, `view.leaseClientAt`, `watchFloorsD`, `adminRepliedD`, `readCheckedD`,
  `writeCheckedD`), and `Serve_dist` through `etcdAddrAtW`. **Widening `txnPlain` widens what an auth-on member is
  said to serve.** The axiom that establishes the fact (`Serve_dist`) and the posts that hand it on
  (`servedBy` in `readCheckedD`, `writeCheckedD`, `adminRepliedD`) **claim more**. A pre that only assumes it
  (inside a client handle) claims less. This is T4 moving in **all 19 `etcd_dist` axioms**, not only
  `Txn_CommitOn_dist`. It is true of Go only if keep-lease puts reach the member at wire lease `0`, and the
  entry's `TxnModel` cannot say that, so (A) would also need the wire fact, a statement choice in
  `etcdSvcOn`.
- **(B) The cluster's KV invariants inside a client handle**: `isNewClient → client.srvKVFacts → srvKVCoreM →
  kvInvOn → logShapeOn → rqShape → apply.rqOk` and `→ srvKVInvs → kvInv → plainLogM → plainReq → plainCover →
  txn.txnPlain`. Inside an invariant the polarity is mixed. The admitted log widens (keep-lease txns), so
  an axiom that reads the state claims its reply is the model's fold over more logs: **claims more**. That is
  true of Go by `put.go` when the wire lease is `0`, and the new `rqOk`/`plainCover` conjunct says it is. The
  invariant's wire fact narrows what is admitted: claims less. All 19 `etcd_dist` axioms.
- **(C) The server's uber-applier contract** (the R1/(a′) path): `isServerReadM → srvReadFieldsAtM → srvKVInvsM →
  srvUberOn → apply.uberKVC → apply.rqOk/leaseExactL(→ txn.txnLeased)`, `… → applierSpec → applierTriples →
  apply.txnPre → txn.txnRequestIs`, `… → kvOutL → authOutL → apply.backendStep`. This is a nested triple in the
  pre, so a stronger `txnRequestIs`/`rqOk` in its pre and a `backendStep` that now ties keep-lease puts in its
  post mean **claims more**, as already found: `EtcdServer.leaseTimeToLive`, `EtcdServer.rangeStream`,
  `NewPeerHandler_dist` (through `srvPeerServeOk`), `Serve_dist` (through `etcdstart.memberUpOnL`). The first
  three never call the applier (a′'s review). `Serve_dist` runs the member whose apply job calls it only with
  entries from the paths above.
- **(D) The server's own invariants and waiters**: `isServerReq(M) → srvReqFieldsAt(M) → kvInv(M/On)` (as in (B))
  and `→ waitInv(M) → reqWaitR(M) → resultΨ(M/On) → resultIsW(On) → applyStep → dispatchStep → backendStep`
  (`→ authTie → leaseExactL` with auth on). Mixed, as in (B), for what a waiter is told of an applied entry.
  `etcd_noRefusal` has `isServerReq` left of `⊢` (a premise), and `monitorStorageVersion` and `leaseTimeToLive`
  have it in the pre. Neither axiom's claim depends on a txn's contents: learner and balancer refusals; a
  storage-version write that proposes no txn; a lease read.
- **(E) The monitor's permission to propose**: `srvMonitorPermitM → reqPropOkM → reqPropOk → rqShape → rqOk` and
  `→ reqPropOkOn → plainReq(L) → plainCover/txnPlainL`. It is an obligation on what the monitor proposes, which is
  only `ClusterVersionSet`. The txn arms do not apply to that kind, so the change is vacuous for
  `monitorClusterVersions`. It also has (D) through `isServerReqM`.

Per axiom (carriers):
- `authd.{Auth_AuthEnable, Auth_RoleAdd, Auth_RoleGrantPermission, Auth_UserAdd, Auth_UserGrantRole}_dist`:
  (A) through `adminRepliedD → servedBy` (post: claims more) and (B) through `authClientAt`.
- `authd.{KV_DeleteOn, KV_PutOn}_dist`: (A) through `writeCheckedD → servedBy` (post: claims more), (B) through
  `userClientAt → kvClientAt`.
- `authd.KV_GetOn_dist`: (A) through `readCheckedD → servedBy` (post: claims more), (B).
- `authd.{Lease_GrantOn, Lease_LeasesOn, Lease_RevokeOn, Lease_TimeToLiveOn}_dist`: (A) and (B), both through
  `leaseUserAt → view.leaseClientAt` (pre: mixed, as (B); (A) as an assumption).
- `authd.New_user_dist`: (A) through `servedBy`, (B) through `isNewClient`.
- `authd.WatchOn_dist`: (A) through `watchFloorsD`, (B) through `watchClientAt`.
- `authd.Txn_CommitOn_dist`: its own caller premise `txn.txnPlain … ∨ (… ∧ txnPlainL …)` (claims more: T4), and
  (B).
- `Watch_dist`, `RequestProgress_dist`: (A) through `watchClientAt → membersAt` (pre), (B) through `watchClientAt`.
- `NewPeerHandler_dist`: (C) and (D).
- `Serve_dist`: (A) through `etcdAddrAtW` (it establishes the address facts: claims more), (C) and (D)
  through `memberUpOnL`/`memberUpL`.
- `EtcdServer.leaseTimeToLive`, `EtcdServer.rangeStream`: (C) and (D).
- `EtcdServer.monitorStorageVersion`, `etcd_noRefusal`: (D).
- `EtcdServer.monitorClusterVersions`: (E) and (D).
- `NewLoggableTxnRequest` (pre `txnRequestIs`: claims less), `storage.NewBackendQuota` (nested `Cost` triple in
  the post: claims less), `pbTxnRequestT_reg` (the registry's `TxnRequest` model: `recv` gains the wire fact,
  backed by the client's proved send at lease `0`): as in the P5 ledger entry.

**What this changes for the ruling.** The admission at auth on is not confined to `Txn_CommitOn_dist`: it sits
in the shared service entry `etcdTxnSpecVOn`, so every `etcd_dist` axiom (and `Serve_dist`, which establishes
it) moves with it. Keying the new admission to `au = false` (m5a's `KVNames.au`) would keep (A) unchanged, and
leave (B)-(E) moving as the ruling already allows. Admitting it at auth on is true of Go (the section above),
but moves T4 in 19 axioms, and `etcdTxnSpecVOn` would need the wire fact on its `TxnModel` (another statement
choice).

## The implementation's reach (rule #8; kvscw-p5d, 2026-12-06, branch `kvscw-p5d/2026-12-06`)

What P5 changed is in the ledger entry ("Implementation"). Ruling (ii) is met: **no name the auth-on texts use moved
in meaning** (`txn.txnPlain`, `txnPermitOn`, `txnUpdAtOn`, `kvDepPreOn`, `etcdTxnSpecVOn`'s names unchanged;
`txnPlainL`'s body is now `txnLeased ∧ txnNoKeep`, which is what `txnLeased` meant before P5). The new admission is
keyed on `on = false`/`au = false` (`txnPermitM`, `kvDepPreML`, `kvDepPreM`, `etcdTxnSpecM`) or sits in the
auth-off views (`txnPermit`, `kvDepPre`, `client.txnUpdKV`/`etcdTxnSpecV`, which only an `au = false` server serves
(client `Results`, `hon`) and the dist service map reaches only at `Γ.auth = false`).

**A false claim avoided.** Putting the wire fact into `requestOpIs` would have strengthened the codec registry's
`pbTxnRequest.recv` (`txn.txnRequestIs r t ∗ txnWireOk r t`), so `pbTxnRequestT_reg` would claim that every received
`TxnRequest` has lease `0` under `IgnoreLease`: false, since its `send` (`txnReqFrozenAt`, `txnReqOkM`) lets a sender set
both (the client can: `OpPut(k, v, WithLease(l), WithIgnoreLease())`; the server's check then refuses it,
`txnCheckRel`'s `leaseProvided`). `recv` keeps the pre-P5 predicate (`txn.txnRequestIs0`, the old body under a new
name), and the handler gets the wire fact from its own check (`v3rpc.txnCheck_wireOk`).

**The walk** (a breadth-first walk in Lean over each axiom's statement and the definitions it unfolds to, stopping at
a changed name; script run on the VM over every axiom module that builds; changed names: `txn.opLeased`/`opsLeased`/
`txnLeased`, `txnPlainL`, `txn.requestOpIs`/`requestOpsIs`/`txnFieldsIs`/`txnRequestIs`, `apply.rqOk`, `apply.backendStep`,
`apply.leaseExactL`, `plainCover`, `txnPermit`, `txnPermitM`, `txnRefusedRes`, `v3rpc.kvDepPre`/`kvDepPreL`/`kvDepPreM`/
`kvDepPreML`/`kvDepPreOn`/`txnErrDesc`, `client.txnUpdKV`/`etcdTxnSpecW`/`etcdTxnSpecEW`/`txnUpdAt`/`txnUpdK`/
`etcdTxnSpecM`). See the table below; the results are in the kvscw track's `p5d-walk*.log`.

The walk covers the 248 axiom modules that build at this base; **the 25 it could not import are behind m5a's
red modules** (`NewServer`, `StopImage`, `NewServerRFacts`, ...; unchanged from m5a's branch): every `etcd_dist`
axiom module (`*Dist`, `ServeDist`, `PeerServeDist`, `NewPeerHandlerDist`, `TxnCommitOnDist`, `BootDist`, `S2Interim`,
`server.AdequacyMember`, `putgetk.Defs`), `bootstrapDist` and `k8s tracing.Start`. Their walk is to be rerun once m5a
builds; their expected polarity is in the second table (from the carriers above).

| Axiom (walked) | Carrier (first changed name reached) | Polarity | Why |
|---|---|---|---|
| `EtcdServer.leaseTimeToLive.wp_proof` | (C) `isServerReadM → srvUberOn → uberKVC → rqOk`, `leaseExactL`, `certPreW → backendStep`, `applierTriples → txnPre → txnRequestIs`; (B)/(D) `kvInv → plainCover`, `rqOk` | **claims more** | nested applier triple in the pre: its pre (`txnRequestIs`, `rqOk`) stronger, its post (`backendStep`, `leaseExactL`) ties keep-lease puts. True of Go when every applied txn passed `checkPutRequest` (Go evidence above; the obligation is `rqOk`'s). Never calls the applier. Non-author review pending (condition 2). |
| `EtcdServer.rangeStream.wp_proof` | same as `leaseTimeToLive` | **claims more** | same; never calls the applier. |
| `etcd_noRefusal`, `etcd_noOtherRefusal` | (B)/(D) `isServerReqM → kvInv → plainCover`/`rqOk`; `waitInvM → … → leaseExactL`/`backendStep` | mixed (left of `⊢`) | `isServerReqM` is a premise: a wider log in `kvInv` and its wire conjunct; the claims (no learner/balancer refusal; no other refusal) do not depend on a txn's contents. |
| `EtcdServer.monitorStorageVersion.wp_proof` | (D), as above, in the pre | mixed | proposes no txn; the claim does not depend on a txn's contents. |
| `EtcdServer.monitorClusterVersions.wp_proof` | (E) `srvMonitorPermitM → reqPropOkM → rqShape → rqOk`, `plainCover`; (D) | vacuous / mixed | proposes only `ClusterVersionSet`; the txn arms do not apply to it. |
| `etcdhttp.peerMemberPromoteHandler.ServeHTTP.wp_proofRaft` | (D) `isServerReqM → kvInv …` (pre) | mixed | not in the pre-P5 list (m5a's merged `isServerReqM`); promotes a learner, no txn. |
| `storage.NewBackendQuota.wp_proof` | `isQuota → quotaReqOk → txnRequestIs` | claims less | nested `Cost` triple in the post takes a stronger `txnRequestIs`. |
| `NewLoggableTxnRequest.wp_proof` | pre `txnRequestIs` | claims less | stronger pre. |
| `pbTxnRequestT_reg` | — (no longer reached) | same | `recv` keeps the pre-P5 body (`txnRequestIs0`); see "A false claim avoided". |

| Axiom (not walked: behind m5a's red) | Expected carrier | Expected polarity |
|---|---|---|
| `Serve_dist` (`ServeDist`) | (A′) the auth-off service entry `etcdSvc` at `Γ.auth = false` → `client.etcdTxnSpecVW → etcdTxnSpecV → txnUpdKV` (now `txnPlainK`); (C), (D) through `memberUpOnL`/`memberUpL` | **claims more**: an auth-off member serves keep-lease txns (true of Go: the handler's `checkPutRequest`, the apply's `put.go`); the auth-on entry `etcdTxnSpecVOn` reaches no changed name (its `txnPlain`/`txnPlainL` mean what they meant). |
| `NewPeerHandler_dist` | (C), (D) | **claims more**, as `leaseTimeToLive` (never calls the applier). |
| `authd.Txn_CommitOn_dist` | its caller premise `txn.txnPlain … ∨ (… ∧ txnPlainL …)`: unchanged in meaning; (B) through its client handle | mixed (B) only: **T4 does not move** (ruling (ii)). |
| the other `authd.*_dist`, `Watch_dist`, `RequestProgress_dist` | (A) unchanged in meaning; (A′) where a handle reaches the off entry; (B) | mixed, as in the pre-P5 read; (A′) claims more where established/handed on in a post. |
| `bootstrapDist`, `BootDist`, `S2Interim`, `server.AdequacyMember`, `putgetk.Defs`, `tracing.Start` | unknown until walked | to be read when m5a builds. |

## The final walk, on `lean` after m5a landed (rule #8; kvscw-p5land, 2026-12-06)

The same walk and the same changed names, on `kvscw-p5d/2026-12-06` merged with `lean` (m5a landed, `f954b923aa`) and
built in full: **273 axiom modules, none skipped**; **27 axioms reach a changed name** (log: the kvscw track's
`p5land-walk.log`). Two facts read the table:

- `txnPlainL` is on the changed list because its body changed (`txnLeased` → `txnLeased ∧ txnNoKeep`), but its meaning
  did not (`txnLeased` widened only by keep-lease puts and `putIgnVal _ none`, which `txnNoKeep` excludes). So the
  auth-on entry `etcdTxnSpecVOn` reaching `txnPlainL` is carrier (A) **unchanged in meaning**.
- (A′) is the auth-off entry `etcdSvc`/`etcdSvcW` at `Γ.auth = false` (`etcdKvSvc(W) → client.etcdTxnSpecVW →
  etcdTxnSpecV → client.txnUpdKV`, now at `txnPlainK`). Each `authd.*` axiom takes `Γ.auth = true` as a premise, so its
  (A′) branch never applies: **vacuous**.

`etc/tcb-report.py`'s `nomention` of the same names over all roots (`p5land-nomention.log`) finds 25 of the 27: the
two others (`etcd_noOtherRefusal`, `etcdhttp.peerMemberPromoteHandler.ServeHTTP.wp_proofRaft`) are in no root's trust
base. `storage.NewBackendQuota` and `pbTxnRequestT_reg` mention none of them.

**Rows that differ from the expected table above:**

1. `storage.NewBackendQuota.wp_proof`: expected "claims less"; **no longer reached** (same as before P5). The quota's
   `apply.quotaReqOk` now takes `txn.txnRequestIs0` (the pre-P5 body): `quotaKVServer.Txn` runs `BackendQuota.Cost` on the
   received request before `kvServer.Txn`'s `checkTxnRequest`, so a quota pre with the wire fact could not be given by
   any handler (found when client `Results` built; ledger P5 entry, "On `lean` after m5a landed").
2. `pbTxnRequestT_reg`: still not reached; `recv` is now `txn.txnRequestIs0U ∗ txnWireOk` (`lean`'s F1 form without the
   wire fact).
3. `authd.Txn_CommitOn_dist`: expected "(B) only". The walk also finds its own caller premise reaching `txnPlainL`
   directly (unchanged in meaning: **T4 does not move**), and (A′) through `txnReadCheckedD → servedBy → etcdAddrAt →
   etcdSvc` (vacuous at its `Γ.auth = true`).
4. `Serve_dist`: expected "the auth-on entry reaches no changed name". It reaches `txnPlainL` through
   `etcdAddrAtW → etcdSvcW → etcdSvcOn → authon.etcdTxnSpecVOn` (unchanged in meaning). Otherwise as expected: (A′)
   claims more at `Γ.auth = false`; (C), (D) through `memberUpOnL`.
5. `bootstrapDist`, `BootDist`, `S2Interim`, `server.AdequacyMember`, `putgetk.Defs`, `tracing.Start` (expected:
   "unknown until walked"): **none of their axioms reaches a changed name** (same).

| Axiom | Carriers found (first changed name) | Polarity |
|---|---|---|
| `authd.{Auth_AuthEnable, Auth_RoleAdd, Auth_RoleGrantPermission, Auth_UserAdd, Auth_UserGrantRole}_dist` | (A) `authClientAt → membersAt → etcdAddrAt → etcdSvcOn → etcdTxnSpecVOn → txnPlainL`; (A′) `… → etcdKvSvc → txnUpdKV`; (B) `… → srvKVFacts → kvInv → plainCover`, `rqOk` | (A) same; (A′) vacuous (`Γ.auth = true`); (B) mixed, as expected |
| `authd.{KV_PutOn, KV_DeleteOn}_dist` | (A)/(A′) `writeCheckedD → servedBy → etcdAddrAt`; (B) `userClientAt` | as expected; (A′) vacuous |
| `authd.KV_GetOn_dist` | (A)/(A′) `readCheckedD → servedBy`; (B) `userClientAt` | as expected; (A′) vacuous |
| `authd.{Lease_GrantOn, Lease_LeasesOn, Lease_RevokeOn, Lease_TimeToLiveOn}_dist` | (A)/(A′) and (B) through `leaseUserAt → view.leaseClientAt` | as expected; (A′) vacuous |
| `authd.New_user_dist` | (A)/(A′) `membersAt`; (B) `isNewClient` | as expected; (A′) vacuous |
| `authd.WatchOn_dist` | (A)/(A′) `watchFloorsD`; (B) `watchClientAt` | as expected; (A′) vacuous |
| `authd.Txn_CommitOn_dist` | its premise `→ txnPlainL`; (A′) `txnReadCheckedD → servedBy`; (B) `userClientAt` | **differs (row 3)**: T4 unchanged; (A′) vacuous; (B) mixed |
| `Watch_dist`, `RequestProgress_dist` | (A)/(A′) `watchClientAt → membersAt → etcdAddrAt`; (B) `watchClientAt` | as expected: (A) same; (A′) in the pre (an assumption: claims less); (B) mixed |
| `NewPeerHandler_dist` | (C) `srvPeerServeOk → … → rqOk`, `leaseExactL`, `backendStep`, `txnRequestIs`; (D) `isServerReqM → plainCover`, `txnPlainL` | as expected: **claims more** (never calls the applier; reviewed, condition 2) |
| `Serve_dist` | (A) `etcdAddrAtW → etcdSvcOn → txnPlainL`; (A′) `etcdAddrAtW → etcdKvSvcW → txnUpdKV`; (C)/(D) `memberUpOnL` | **differs (row 4)** only by (A) reaching `txnPlainL` (same meaning); (A′) **claims more** at `Γ.auth = false`, as expected |
| `EtcdServer.leaseTimeToLive`, `EtcdServer.rangeStream` | (C), (D), as in the first walk | **claims more**, as before |
| `etcd_noRefusal`, `etcd_noOtherRefusal`, `EtcdServer.monitorStorageVersion`, `etcdhttp.peerMemberPromoteHandler.ServeHTTP.wp_proofRaft` | (D), as in the first walk | mixed, as before |
| `EtcdServer.monitorClusterVersions` | (E), (D) | vacuous / mixed, as before |
| `NewLoggableTxnRequest` | pre `txnRequestIs` | claims less, as before |
| `storage.NewBackendQuota` | not reached | **differs (row 1)**: same as before P5 |
