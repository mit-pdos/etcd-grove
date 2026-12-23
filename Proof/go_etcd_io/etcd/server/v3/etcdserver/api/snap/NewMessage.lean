/-
Trust boundary: `snap.NewMessage` (an axiom; see
`Spec/go_etcd_io/etcd/server/v3/etcdserver/api/snap/NewMessage.lean`). D22 S-h, 2026-10-20;
`notes/decisions.md`, "D22 S-h carried out".
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.NewMessage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.ImplOkWitness

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/- **Trust boundary** (D22 S-h): `NewMessage(rs, rc, rcSize)` (`snap/message.go`) allocates a
`Message{Message: rs, ReadCloser: ioutil.NewExactReadCloser(rc, rcSize), TotalSize:
int64(proto.Size(rs)) + rcSize, closeC: make(chan bool, 1)}`: `proto.Size` only reads `rs`
(read-only for good), the exact-size wrapper only records `rc` and the size, and the fields are
written once here; `rc`'s `Close` returns (`io.rcCloseOk`, the premise; sweep repairs 1, S1), so the
wrapper's `Close` and `CloseWithError` return; (S2) `TotalSize = int64(proto.Size(rs)) + rcSize`
does not overflow, so it is not negative (what `fields` states): `rcSize < 2^62` (the premise) and
`proto.Size(rs) < 2^47` (the premise `msgSzC False` since 2026-12-22, #102 item 12; until then an
unstated assumption of this axiom, false of a message that repeats one large entry,
`notes/axiom-review/proto-size-wrap.md`; etcd's merged message is a `MsgSnap` with an empty snapshot
`Data`, 16-67 bytes measured, `notes/axiom-review/snap-stream.md`); `closeC` is fresh, sent on only by the message's `CloseWithError` (the
transport's, once a send ends) and received from by `CloseNotify`'s callers, the values carrying
nothing the proof reads. `msgIs` records that `m` is this message of `rs` and `rc` (the transport
streams `rc` through the wrapper); since 2026-11-19 it is defined (`msgRO`, `Proof/.../snap/Defs.lean`):
the fields read-only, `TotalSize` not negative, the wrapper's streams `rc`'s and its `Close`
returning, and `closeC`'s `isChanBag` at `True` (what the `fields` axiom stated until then; this
one is now the one place those facts are assumed); since 2026-11-20 (prove-grpcsmall, to prove the
promoted `GetTo`) also `rs`'s read-only content, the precondition's persistent `msgOwn rs □ st`
handed back. What would discharge it: translating `snap/message.go` (with
`snap.Message` a translated struct: its imports, `io` and raftpb, in `snap.toml`) and
`ioutil.NewExactReadCloser`, over a spec of `proto.Size` of a raft message. -/
/-- `snap.NewMessage.spec` from its trust-boundary axiom `snap.NewMessage.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N4, 2026-12-15; until then this was the axiom, documented
above). -/
theorem snap.NewMessage.wp_proof [_root_.Perennial.errors.Assumptions] [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions] :
    snap.NewMessage.spec (GF := GF) (hG := hG) := by
  unfold snap.NewMessage.spec
  simp only [func_unfold]
  exact snap.NewMessage.implOk

end proof

end EtcdGrove
end Perennial
