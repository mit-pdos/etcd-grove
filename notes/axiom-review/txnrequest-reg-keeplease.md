# Review (kvscw-regrev, 2026-12-06): does the TxnRequest codec registry claim lease 0 for a received keep-lease put?

Reviewed: worktree `/shared/etcd-grove-wt/kvscw-p5d`, branch `kvscw-p5d/2026-12-06` @ `cb49cca2db`; compared with
`origin/lean` @ `cb70c5064a`. Read-only; no build, no Lean run, no Go program needed (no attack found).

## Verdict: SURVIVES. The claim is false as stated.

No trusted text the results rest on says that a received keep-lease put (`IgnoreLease = true`) has lease 0. A sender
*can* put `IgnoreLease = true, Lease = 5` in a `TxnRequest` (send allows it), but `pbTxnRequest.recv` only claims what
Go's decoder really leaves. The normalization to lease 0 is only in `pbTxnRequest.tree` (`txnReqTree` via `putOfOp`),
and no trusted statement gives a program a heap fact from `tree`. The same holds on `origin/lean`: nothing there was
already false.

## 1. What each piece claims

- **send** (`pbTxnRequest.send`, `InvKVConn.lean:1693`): `inp ↦ req ∗ txnReqFrozenAt req t ∗ ⌜uf nil ∧ depth ≤ limit⌝`.
  `txnReqFrozenAt` (`TxnReqModelBase.lean:92`) holds a frozen content `c` with `txnReqToM c = t`, `txnReqUfNil c`,
  `txnReqOkM c`. `txnReqOkM`'s put clause is only `ignoreValue → value = []`. **Nothing constrains the lease.**
  `reqOpToM` maps a put through `txn.putTxnOp (putReqToM r)`, which forgets the lease under `IgnoreLease`
  (`.putKeep k v`, or `.putIgnVal k none`). So a sender holding `PutRequest{IgnoreLease: true, Lease: 5}` meets `send`
  at `t ∋ .putKeep k v`. Such a request is reachable in Go: `clientv3.OpPut(k, v, WithLease(5), WithIgnoreLease())`
  inside a `Txn`, or a raw `proto.Marshal`.
- **recv** at HEAD: `txn.txnRequestIs0 r t ∗ txnWireOk r t`. `requestOpIs0`'s put arm (`Requests.lean:387`) says
  `∃ o, op = putTxnOp o ∗ putRequestIs r o`, and `putRequestIs` pins the `Lease` field to an existential `lease`. For
  Go's decoded message (lease 5) take `o = putOpOf k v 5 pk false true`. Then `putTxnOp o = .putKeep k v`. So recv is
  true of what Go delivers, and the only lease fact a receiver can get is the real one, read through `Lease ↦□ 5`.
  `txnWireOk` speaks only of deletes' `RangeEnd` and their count.
- **tree** (`txnReqTree`/`reqOpTree`/`putOfOp`, `InvKVConn.lean:1434-1477`): it does store lease 0 (and `PrevKv = false`)
  for `.putKeep`. It is read in only these places:
  1. `ProtoMsgT.ReqSat` (`InvGrpcBase.lean:1069`): a proof obligation, proved (`pbTxnRequestT_reqSat`,
     `PerTypeTxn.lean:1254`), that storing `tree m` into a blank gives `recv`. It is a satisfiability check, not a
     claim about Go's heap. Every receive-side trusted spec gives the receiver only `Req.recv l m ∗ Req.recvOwn l m`:
     `grpcDecOk` (`InvGrpcBase.lean:731`), the handler contract (`:426`, `:497`), and `grpcInvokerOk`'s reply (`InvGrpc.lean:871`).
     None gives a `WP storeInto … (tree m) {{Φ}}` for an arbitrary `Φ`.
  2. `protoEncodes ty (tree m) bs` in the call library's protocols `grpcCliP`/`grpcSrvP` (`InvGrpcCallLib`,
     `InvGrpcSrvRead`, `InvGrpcCliConn`). `protoEncodes` is opaque **with no law** (`Store.lean:653`; `notes/audit.md:399`),
     so no fact about bytes or heap follows from it.
  3. `WireOnly` in `InvGrpcCodec.lean`: the S6 contract, not yet trusted ("Nothing here is trusted yet").
  4. The service table's wire part `txnReqWire` (`KVServiceV.lean:67`): data only, read by the same places as above.
- The other `txnReqTree` in the brief's file list (`etcdserverpb.txnReqTree` over the content `TxnReqC`,
  `PbTxnRequestOwn.lean:703`, used by `PbInternalRaftRequest*`) is a different definition. It is a content-level
  `PbModelC.tree` (its `RequestOp`s are stored blank), and no trusted text reads it.
- `client.txnRefusal`/`txnReqOp` (`TxnRefusal.lean:105`) also use `putOfOp`. They are definitions in proved specs
  (`txn.Commit`, txnwork's `callTxn`), not trusted text. `putCheck_rel` already relates them to the real check up to
  `leaseProvided`/`valueProvided`.

## 2. Why no counterexample program exists

Suppose a program receives a request through the registry (a server handler, or the client's `Invoke` reply path) and
panics if `Lease != 0` on a keep-lease put. To prove it panic-free, the proof would need the receiver's `Lease` cell to
hold 0. From `recv` it only has `Lease ↦□ lease` for an existential `lease`, and `putTxnOp` does not fix it. Nothing
else trusted relates the decoded heap to `tree m`: `ReqSat` is consumed by no axiom as a WP for an arbitrary
postcondition, and `protoEncodes` has no law. The proof gets stuck at the `if`. The same goes for a WAL entry: the
apply side reads `putWireOk` from the KV invariant (`apply.rqOk`, proved), not from a decoder axiom.

**Exposure:** none, since nothing is false. For reference, `pbTxnRequestT_reg` is in these collections: cache-client,
client, grpc, etcd-dist, k8s-all-single-process, k8s-dist, k8s, lease-served, recipes, slice.

## 3. History (pre-existing or not)

- `origin/lean`: recv is `txn.txnRequestIs r t ∗ txnWireOk r t`, and lean's `requestOpIs` has **no** `putWireOk`
  (`putWireOk` does not exist on lean). Sound, for the same reason as above.
- On this branch, WIP commit `b4a6060b1f` added `⌜putWireOk o⌝` to `requestOpIs`'s put arm while recv still used
  `txnRequestIs`. **That intermediate state was false**: recv would have claimed `IgnoreLease → Lease = 0` of any
  sender's request. `7fdf2ba755` repaired it before HEAD (`txnRequestIs0`, the ledger entry at `cb49cca2db`), so HEAD is
  sound. The lead should check that no later merge restores `recv r t := … txn.txnRequestIs r t …`.

## 4. Latent hazards (not false today; for S2/O7 and the S6 switch)

- `protoEncodes`'s docstring says "`Unmarshal(bs)` into a zero `*ty` writes what `storeInto ty l t` writes". With
  `t = txnReqTree m` this is false for Go's bytes of a keep-lease put with a lease, and for a put with `PrevKv = true`
  (`putOfOp` stores `PrevKv = false`; that one is on lean too). It is also false in general, because `TxnModel` forgets
  these fields. If O7 gives `protoEncodes` that law, or `grpcCliP` makes the client prove `protoEncodes (tree m) bs` of
  its real bytes, the decoded-heap claim becomes false at Txn. In O7, state the law over the instance's content
  (`CodecAtW`: `decC` of the content `c`), not over the model's normalizing `tree`, or make `WireOnly` hold with a
  faithful wire part. `ProtoMsg.tree`'s docstring ("the tree that `storeInto ty l` writes for a `*T` holding `m`")
  overstates faithfulness at Txn and could note this.
- `ReqSat` at Txn shows that `recv` is satisfiable, but it is not evidence that `recv` holds of Go's decoded message
  for these inputs. That rests on the argument in §1, which the S6 contract (`CodecAtW`'s receive clause from `decC`)
  would check mechanically.

Not reviewed: `Txn_CommitOn_dist.wp_proof` (a separate trusted axiom over the builder's model). Its keep-lease-with-lease
case is refused by etcd (`ErrGRPCLeaseProvided`), and its error arm claims nothing, so it does not look affected, but I
did not check its success arm's statement.
