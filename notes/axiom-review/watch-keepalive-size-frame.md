# The old trusted Watch reply model and `leaseKeepAlive` hold reply size caches that grpc's `Send` writes (grpc lead 9 s9w, 2026-12-05)

Found by the read-only Watch/KeepAlive survey of #81 (switch step S-B for Watch, helper s9w, in the grpc track's
scratch notes `s9w/WATCH-SB.md` §6), checked by the lead against the Lean text on `lean` `4ff46ee5f9` and the pinned
protobuf-go (v1.36.12). Same class as F1 (`warn-request-size-frame.md`) and the ledger's 2026-11-17 auth A3 entry ("a
nested message's whole struct `↦□`, its `sizeCache` and `state` included: false of Go"). No Lean counterexample: no
axiom or Go code outside protobuf's runtime reads these unexported cells, so no panic or wrong result follows; the
claims are nonetheless false of the semantics.

## F3: the old trusted Watch reply model (`pbWatchResponse`, registered by `v3rpc.pbWatchResponseT_reg`): **false as stated; fixed 2026-12-05 by D-W** (branch `grpc-dw/2026-12-05`: `mvcc.evIs := EtcdPb.eventRoC e (evCOf ev)`, `mvcc.kvPtrFixed := EtcdPb.kvRoC p (kvCOf kv)`, and C2b pins the reply's and header's unknown fields; in-depth review `dw-watch-model-review.md`: survives)

**The text.** The old model's `send` and `recv` (`watchRespMsg`, `watchRespRecv`,
`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/InvWatchStream.lean:196,224`) hold every event as `mvcc.evIs`
(`Proof/go_etcd_io/etcd/server/v3/storage/mvcc/InvWatchBatch.lean:357-366`): `e ↦□ {state', …, unknownFields',
sizeCache'}`, and its key-values as `kvPtrFixed` (`:315-322`), `p ↦□` of the whole `KeyValue` struct, runtime cells
included. These models are trusted until the switch (S-F) through the registration axioms (`v3rpc/PerTypeWatch.lean`).

**What Go does.** grpc's codec marshals the reply on `Send` (`proto.Marshal`): protobuf-go stores every sub-message's
size cache (`internal/impl/encode.go`, `sizecacheOffset`, an atomic store) and, through the generated `ProtoReflect`,
a fresh message's `MessageState`. After `Send` the persistent `↦□` facts describe values Go has overwritten.

**The proofs lean on it further**: they persist the whole reply struct (`ipersist Hwr`,
`v3rpc/serverWatchStream__recvLoop.lean:122,578,748`; `serverWatchStream__sendLoop.lean:1144`), keeping
`wr.sizeCache ↦□ 0` across `Send`.

**Fix.** Watch's S-B producer law consumes the owned literal (no whole-struct persist); route D-W (mvcc freezes its
events and key-values at allocation: `pbMsg`/`kvRoC` in place of the `↦□` cells, after R-W stage 1's T1-nil and
`kvPtrIs`) removes the false cells from `evIs`/`evRd`/`kvPtrFixed`; the switch's restated model owns them through
`pbMsg`. D-W changes the meaning of the trusted old model through `evIs`, so it goes to coordinator-E first.

## F4: `LeaseServer.leaseKeepAlive`'s proof frames the reply's owned runtime cells across `Send` (consequence of the old trusted `keepAliveRespMsg`): **fixed 2026-12-05 (step A', grpc lead 11 s11k), by the KeepAlive producer law K2; for good by the switch**

`v3rpc/LeaseServer__leaseKeepAlive.lean` splits the reply literal (`iStructNamed «$r0»`, `:252`) and `ka_send`
(`:123-136`) sends it with only `Header`/`ID`/`TTL` persisted: the owned `state`, `sizeCache` (= 0) and
`unknownFields` of `resp` stay in the frame across `stream.Send(resp)`, which writes `sizeCache` and `state`. The
trusted text at fault is the old model's `send` (`keepAliveRespMsg`, fields only), which takes nothing of the cells
`Send` writes. The cells are dropped at the loop's end, so nothing is derived from them.

**Fix (2026-12-05, step A' of WATCH-SB §5, proof only).** The handler is rebased onto the KeepAlive laws of
`etcdserverpb/LeaseKeepAliveIface.lean`:
- the received request is read through K1 `pbLeaseKeepAliveRequest_recv_view` (the positional destructuring of the
  old model's `recv` is gone);
- the header's hidden cells (`state`, `sizeCache`, `unknownFields`, nil) are frozen at allocation by `pbMsg_alloc`
  (they were `iclear`ed before), and after `fill` its five fields are persisted and the header made `hdrRoC` by
  `hdrRoC_of_frozen` (`PbRespHeaderIntro.lean`);
- `ka_send` reassembles the reply's six cells (`state`, `Header`, `ID`, `TTL`, `unknownFields`, `sizeCache`; split
  only for the `resp.TTL = ttl` store) into `resp ↦ v` (`typedPointsto_combine`) and gives it, with the frozen header,
  to K2 `pbLeaseKeepAliveResponse_send_intro`, which consumes it and yields the model's `send` that `Send` takes. No
  cell of the reply is in the proof's frame across `Send` any more. What K2 keeps of it (the old model's
  `Header`/`ID`/`TTL` `↦□`) is inside the trusted old model's `send` until the switch replaces it by a `pbMsg`-owning
  model (F1/F2).

No spec text, definition, axiom or `sorry` changed.

## Not affected
The client's watch proofs read decoded events through mvcc's `evIs`/`evRd`/`kvPtrFixed` (`client/v3/WatchContent.lean`,
`WatchFire`, `WatchCompl`, `WatchStateDefs`): a client using the server store's predicate, an abstraction defect
(spec PRINCIPLES), fixed by S-B's `watchEvRd`/`watchKvRd`; not a further false claim.
