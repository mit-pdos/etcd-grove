/-
`createSnapBody(lg, merged, trailer)` (`snapshot_sender.go`; rafthttp stage 7d, D42; the trailer since
pr-nocrash/etcd-22953). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Snapshot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Defs
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvSnapshot
public import Proof.net.http.Trailer

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`createSnapBody(lg, merged, trailer)`** of a merged message of the frozen raft message `st`
(which marshals), a reader of complete streams in `Φ` and a header map `trailer` (pr-nocrash/etcd-22953,
etcd-io/etcd#22953: the request's trailer map, non-nil): the snapshot's body, a reader of the stream
of the envelope's frame (of an encoding `bs` of `st`) followed by a complete stream of the merged
message's reader (`snapPre`, `snapPhi`), through a digest reader that at the payload's `EOF` sets the
trailer's digest, so its `Read`s are handed the trailer map (`http.streamHasTr`); its `Close` returns
(it closes the merged message's reader). The encoding into a `bytes.Buffer` does not fail, so its
`lg.Panic` is not reached. (raft-entsize [r3c], 2026-11-10) The message frozen at a content below
`2^47` bytes (`msgSzC False`), from the caller (until then the trust boundary `swMsgBound_phys`,
since deleted). -/
abbrev rafthttp.createSnapBody.spec : Prop :=
  ∀ (lg m ml : Loc) (rc : GoInterface) (st : MsgSt) (Φ : List w8 → Prop) (tm : Loc)
    (hs : List (GoString × GoString)),
  lg ≠ null → MsgMarshals st →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      snap.msgIs m ml rc ∗ msgOwn ml DFrac.discard st ∗ msgSzC False ml st ∗
      backend.readerStreams rc Φ ∗ http.hdrOwn tm hs }}
    (App (App (App (Val (@! rafthttp.createSnapBody)) (Val #lg)) (Val #m)) (Val #tm))
  {{ (body : GoInterface), RET #body; ∃ (bs : List w8) (bi : GoInterfaceOk),
      ⌜body = GoInterface.ok bi ∧ MsgWireOk st bs ∧ MsgEnc st bs ∧ bs.length < 2 ^ 63⌝ ∗
      http.streamHasTr body tm (snapPre bs) (snapPhi bs Φ) ∗ rdCloseOk bi }}

end spec

end EtcdGrove
end Perennial
