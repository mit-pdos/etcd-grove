/-
Trust boundary: `snap.NewMessage` (an axiom; see
`Spec/go_etcd_io/etcd/server/v3/etcdserver/api/snap/NewMessage.lean`). D22 S-h, 2026-10-20;
`notes/decisions.md`, "D22 S-h carried out".
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.NewMessage

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- **Trust boundary** (D22 S-h): `NewMessage(rs, rc, rcSize)` (`snap/message.go`) allocates a
`Message{Message: rs, ReadCloser: rc, TotalSize: int64(proto.Size(rs)) + rcSize, closeC: make(chan
bool, 1)}` (since etcd-io/etcd#21569, re-reviewed 2026-11-27: `rc` itself, no longer wrapped in
`ioutil.NewExactReadCloser(rc, rcSize)`; the stated post holds a fortiori, the reader field being `rc`,
non-nil by `io.rcCloseOk`, whose streams are `rc`'s by the identity): `proto.Size` only reads `rs`
(read-only for good), and the fields are
written once here; `rc`'s `Close` returns (`io.rcCloseOk`, the premise; sweep repairs 1, S1), so the
reader field's `Close` and `CloseWithError` return; (S2) `TotalSize = int64(proto.Size(rs)) + rcSize`
does not overflow, so it is not negative (what `fields` states): `rcSize < 2^62` (the premise) and
`proto.Size(rs) < 2^62` (an assumption of this axiom: the wire size of a raft message held in memory;
etcd's merged message is a `MsgSnap` with an empty snapshot `Data`, 16-67 bytes measured,
`notes/axiom-review/snap-stream.md`); `closeC` is fresh, sent on only by the message's `CloseWithError` (the
transport's, once a send ends) and received from by `CloseNotify`'s callers, the values carrying
nothing the proof reads. `msgIs` records that `m` is this message of `rs` and `rc` (the transport
streams `rc`); since 2026-11-19 it is defined (`msgRO`, `Proof/.../snap/Defs.lean`):
the fields read-only, `TotalSize` not negative, the reader field's streams `rc`'s and its `Close`
returning, and `closeC`'s `isChanBag` at `True` (what the `fields` axiom stated until then; this
one is now the one place those facts are assumed); since 2026-11-20 (prove-grpcsmall, to prove the
promoted `GetTo`) also `rs`'s read-only content, the precondition's persistent `msgOwn rs □ st`
handed back. What would discharge it: translating `snap/message.go`'s `NewMessage` (with
`snap.Message` a translated struct: its imports, `io` and raftpb, in `snap.toml`), over a spec of
`proto.Size` of a raft message. -/
axiom snap.NewMessage.wp_proof : snap.NewMessage.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
