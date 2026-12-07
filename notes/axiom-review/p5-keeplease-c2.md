# P5 condition 2: non-author Go review of the axioms that claim more (kvscw-c2rev, 2026-12-06)

Reviewer: kvscw-c2rev (not an author of P5). Subject: branch `kvscw-p5d/2026-12-06` @ `cb49cca2db` (read-only),
the author's evidence `notes/axiom-review/p5-keeplease.md`, coordinator-E #84 7460644670 condition 2.
Go: fork `upamanyus/etcd` at `a86c6b48653c1cf564f9a9fd4d58735bbbc34494` (project `etcd`'s pin), go1.27.3.
Fork checkout: `/shared/tmp/zeldovich-coordinator/kvscw/c2rev/etcd`. Tests: `/shared/tmp/zeldovich-coordinator/kvscw/c2rev/wirecheck/`
(`wire_test.go`, output `test-output.txt`; also `nullprobe/`).

## Verdicts

| Axiom | What it newly claims (P5) | Verdict |
|---|---|---|
| `EtcdServer.leaseTimeToLive.wp_proof` | Its pre's server facts changed (`isServerReqM`/`isServerReadM`: `srvUberOn → uberKVC` with `rqOk`'s new wire conjunct, `backendStep`/`leaseExactL` tying keep-lease puts; `kvInv → plainCover` admitting `txnPlainK` txns with `wireOk`). Its post names none of them. So it claims its result under a server whose logged and applied txns may hold keep-lease puts, each at wire lease 0. | **SURVIVES** |
| `EtcdServer.rangeStream.wp_proof` | Same pre change. Its post's chunks (`rangeChunkIs`) are the model's state over a log that may now hold keep-lease txns. This is true only if Go's apply of those txns is the model's step, which holds when the wire lease is 0 (`put.go`). | **SURVIVES** |
| `etcd_dist.NewPeerHandler_dist.wp_proof` | Same server facts (C)/(D). Its post says that serving every `raftProto` request keeps the member's invariants, now including the wire conjunct on every logged txn. That covers entries from peers. | **SURVIVES** (under the standing `raftProto` assumption that only members POST `/raft`; not specific to P5, see below) |
| `etcd_dist.Serve_dist.wp_proof` | An auth-off member serves `etcdTxnSpecV` at `txnPlainK`, so a client's keep-lease txn (lease 0) gets the model's step. It establishes the member's facts (C)/(D) with the wire conjunct. | **SURVIVES**. Its Lean walk is still pending behind m5a's red modules, so the carriers listed are the author's expected ones, not mechanically confirmed. |
| `etcd_noRefusal`, `etcd_noOtherRefusal` | Mixed: `isServerReqM` is a premise. Their claims (no learner, balancer or other refusal) do not depend on a txn's contents. | **SURVIVES** |
| `EtcdServer.monitorStorageVersion.wp_proof` | Mixed (D) in the pre. It proposes no txn. | **SURVIVES** |
| `EtcdServer.monitorClusterVersions.wp_proof` | (E) is vacuous: it proposes only `ClusterVersionSet`. (D) is mixed. | **SURVIVES** |
| `etcdhttp.peerMemberPromoteHandler.ServeHTTP.wp_proofRaft` | Mixed (D) in the pre. It promotes a learner and proposes no txn. | **SURVIVES** (its separate known gap, the promote conf-change id, is unrelated) |
| `authd.*_dist` (other than `Txn_CommitOn_dist`), `Watch_dist`, `RequestProgress_dist` | Under ruling (ii), (A) is unchanged in meaning. (B) is mixed, through the client handle's KV invariants. (A′) claims more where a handle reaches the auth-off entry. | **SURVIVES** for the P5 question. Polarity is the author's expectation (not walked: m5a red). |
| `authd.Txn_CommitOn_dist` | T4 does not move: its premise `txnPlain ∨ (… ∧ txnPlainL …)` keeps its meaning (`txnPlainL = txnLeased ∧ txnNoKeep`). | **SURVIVES**, (B) only. The author's auth-on Go argument (for the later candidate (i)) also checks out, below. |

No FALSE verdict and no UNCLEAR one. None of the axioms is refuted.

## The Go question: does every applied txn op with `IgnoreLease` carry wire lease 0?

**Yes, for every member running this code.** I read every path myself and ran each one (tests below).

### Code paths (all checked at the pin)

1. **The check.** `server/etcdserver/api/v3rpc/key.go`:
   - `kvServer.Txn` (`:118-135`) runs `checkTxnRequest` (`:119`), then `checkIntervals`, and only then `s.kv.Txn`.
   - `checkTxnRequest` (`:202-231`) calls `checkRequestOp` on every op of `Success` and of `Failure`.
   - `checkRequestOp` (`:351-365`) sends a put to `checkPutRequest` and recurses into a nested txn.
   - `checkPutRequest` (`:182-193`) refuses `IgnoreLease && Lease != 0` (`ErrGRPCLeaseProvided`).
   - The Lean model `v3rpc.putCheck`/`opCheck` (`api/v3rpc/Defs.lean:150-198`) is this code clause for clause.
   - `txnCheck_wireOk` (`CheckLemmas.lean:275`) is applied in `ServerKVOn.lean:2939`, in the proved `kvServer.Txn`. So condition 1 (an obligation discharged from code, not assumed at the apply) is met.
2. **The only `Txn` proposal.** `grep 'InternalRaftRequest{'` over `server/` (non-test) finds exactly one `Txn:`: `v3_server.go:376`, in `(*EtcdServer).Txn`.
   - `processInternalRaftRequestOnce` (`:1092-1147`) sets only `r.Header`, then `proto.Marshal(r)` and `s.r.Propose`.
   - The read-only branch (`:345-372`) proposes nothing. `IsTxnReadonly` (`txn/txn.go:357`) is false for any put or nested txn.
   - The only other raft proposal call is `ProposeConfChange` (`server.go:1798`).
3. **Callers of `(*EtcdServer).Txn`.** The only non-test caller is `kvServer.Txn` (`key.go:130`), reached through `quotaKVServer.Txn` (`quota.go:70`).
   - **gRPC:** `grpc.go:80` registers `NewQuotaKVServer(s)`.
   - **In-process v3client:** `v3client.go:33` wraps the same `NewQuotaKVServer(s)` (`adapter.KvServerToKvClient` passes the pointer through). It is used by v3lock, v3election and the concurrency recipes.
   - **gRPC gateway:** `embed/serve.go:357` `RegisterKVHandler(ctx, gwmux, conn)`, over a grpc `ClientConn` to the member's own endpoint (not `RegisterKVHandlerServer`).
   - **grpcproxy:** a separate process that reaches a member over gRPC.
4. **Peers.** `rafthttp` → `(*EtcdServer).Process` (`server.go:701`) → `s.r.Step` (`:722`).
   - A forwarded `MsgProp` carries bytes some member's `processInternalRaftRequestOnce` marshalled, and `MsgApp` carries the leader's log of such entries.
   - At apply: `apply` (`server.go:1930`) → `applyEntryNormal` → `apply.Apply` (`apply/apply.go:27-46`). It does `MustUnmarshalMessage` into a fresh local and passes the request to `uberApply.Apply` unchanged.
   - The apply chain (quota, capped, auth, backend; `apply/*.go`) does not rewrite `Lease`/`IgnoreLease`.
5. **Restart replay.** `bootstrap.go` `openWALFromSnapshot` → `w.ReadAll()` reads the WAL back, and raft returns its committed entries.
   - `apply` re-runs them through the same `applyEntryNormal` → `apply.Apply`: `ApplyBoth` above the consistent index, `ApplyV2storeOnly` below it.
   - The WAL holds only entries raft appended, which are the proposals of path 2 (here or at a peer), empty entries and conf changes.
6. **Snapshot.** `applySnapshot` (`server.go:1033`) → `OpenSnapshotBackend` (`:1080`) installs an already-applied backend and re-applies no txn. Not run as a test; read from the code only.
7. **Codec round trip.**
   - `Lease` (varint) and `IgnoreLease` (bool) round-trip exactly.
   - A `lease` field sent with the wrong wire type stays an unknown field at both decodes, so `Lease` stays 0 (`nullprobe`: `Lease=0` after decode and after re-marshal and decode).
   - protojson's `{"request_put": null}` gives an unset oneof, which `checkRequestOp` refuses (`ErrGRPCKeyNotFound`). It never yields a nil put.

### Tests (all PASS; 3 repetitions of the main set plus a final run; output in `test-output.txt`)

- **`TestClientPathsRefuseBeforeProposal`** (3-member integration cluster, at the leader and at both followers).
  - **Setup:** each request names lease `L` (granted, and attached to the key, so the put would apply if it reached the apply) or a lease that does not exist.
  - **Paths:** (1) clientv3 over gRPC; (2) the in-process `v3client.New(s)`; (3) the raw `pb.KVClient` over gRPC; (4) `v3rpc.NewQuotaKVServer(s).Txn` called directly.
  - **Shapes:** the bad put at the top of Success; at the top of Failure (compare false); nested 1 and 3 deep; in a nested txn's Failure branch; after a good op. Also a plain `Put`.
  - **Result:** all **144 requests were refused with `etcdserver: lease is provided`**.
  - **Admitted op:** a keep-lease put at lease 0, nested and proposed at a follower, commits. The key keeps lease `L`, and the revision moves by exactly 1.
  - **Replay:** after a follower stops and restarts (WAL replay), it serves the same value and lease.
  - **WAL scan:** I decoded every member's WAL (`wal.OpenForRead`/`ReadAll`, then every `InternalRaftRequest`, recursing into txns). Each holds `txns:1 keepPuts:1 keepPutsLease0:1 badPuts:0`. None of the 144 was ever proposed.
- **`TestGatewayRefuses`** (embedded member, HTTP/JSON `POST /v3/kv/txn`).
  - Top-level and nested bad puts get `HTTP 400 {"code":3,"message":"etcdserver: lease is provided"}`.
  - Control: the keep-lease put at lease 0 through the gateway commits (revision +1).
- **`TestBypassControl`** (positive control: shows what the check prevents, and that the scanner detects a bad entry).
  - It calls the exported `(*EtcdServer).Txn` directly; etcd itself never does this outside `kvServer.Txn`.
  - With another existing lease on the wire: applied. The key keeps its own lease.
  - With a missing lease on the wire: Go's apply refuses with `lease not found` (`checkLease` looks up `p.Lease` whatever `IgnoreLease` says). The same put at lease 0 succeeds.
  - So without the check, the outcome is not a function of the state (the model's divergence).
  - The WAL scan finds `badPuts:2`. The scanner works.
- **`TestAdmittedStep`** (Go's step for what `txnPlainK` admits).
  - `IgnoreValue+IgnoreLease` keeps the value and lease (new revision).
  - `IgnoreValue` at lease 0 detaches the lease.
  - A keep-lease put on a missing key after a good put: the whole txn is refused with `key not found`, and the revision is unchanged.

### The auth-on argument (for the later candidate (i); T4 not moved by P5)

Checked at the pin:
- `checkPutAuth` (`apply/auth.go:73-93`) reads only `Key`, `Lease` (`checkLeasePuts`) and `PrevKv`. It never reads `IgnoreLease`/`IgnoreValue`.
- `checkLeasePuts(…, 0)` (`:198-205`) gets `Lookup(0) == nil`, because `Grant` refuses `NoLease` (`lease/lessor.go:280-282`). So it returns nil.

The author's claim is correct.

## Caveats (none makes an axiom false; none is new with P5)

- **Members only.** The answer holds when every member runs this code.
  - Two cases are outside the model, as for every other conjunct of the KV invariant: a peer running other code (a mixed-version rolling upgrade), and a WAL written by something else.
  - In Go, any process that can reach a member's peer URL (insecure peers, a correct `X-Etcd-Cluster-ID`) can POST a `MsgProp` to `/raft`. The leader appends it unchecked.
  - The model excludes this: `raftProto` (`rafthttp/Stream.lean:645`) requires `pipeReq` of every `/raft` POST carrying the cluster header, which only members can supply.
  - This trust in the peer network predates P5. `rqOk`/`plainCover` already rested on it, for example for key sizes.
- **TOCTOU through the in-process adapter.** The adapter hands the caller's `*pb.TxnRequest` to the handler. A caller that mutated it concurrently, between `checkTxnRequest` and `proto.Marshal`, would bypass the check.
  - That caller has a data race in its own program. etcd's in-process users (v3lock, v3election, through clientv3) build a fresh request per call.
  - The Lean side requires the request read-only (`↦□`), which such a caller cannot give.
  - Not reachable from etcd's users.
- **Exported `(*EtcdServer).Txn`.** An embedder can call it directly and skip the check (`TestBypassControl`).
  - The Lean spec of `EtcdServer.Txn` takes `txn.txnRequestIs` (now with `putWireOk`) in its pre, so such a caller must discharge the fact. This matches Go.
  - Not a Go bug: the precondition is the handler's, and etcd's only caller meets it. No issue filed.
- **Lean walk not mechanically confirmed.** The walk of the 25 axiom modules behind m5a's red (`Serve_dist`, `NewPeerHandler_dist`, the `authd`/watch dist axioms, …) has not been rerun. Their polarity rows above are the author's expected ones, which I agree with from the definitions I read (`srvUberOn`, `uberKVC`, `rqOk`, `plainCover`, `raftProto`). They should be re-walked once m5a builds.

Not done: no Lean counterexample was attempted, since nothing failed in Go. No commit, no post.
