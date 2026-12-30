/-
**The fields of a merged snapshot message** (`snap.Message`; rafthttp stage 7b, D42, 2026-10-24,
**D22's interface**: settled by the user for the D22 owner, 2026-10-25, D42). The snapshot sender
(`snapshotSender.send`, `createSnapBody`) reads `merged.Message`, `merged.TotalSize` and
`merged.ReadCloser`; `msgIs m ml rc` (`Proof/.../snap/Defs.lean`; opaque until 2026-11-19, now defined with
these facts) is the package's, so this states what
those reads give: the raft message `ml`, some size, not negative (`proto.Size(ml) + rcSize`, which does not overflow: `NewMessage`'s premise
bounds `rcSize`, sweep repairs 1, S2; the
snapshot's size; the sender adds it to a counter, whose `Add` panics on a negative), and the
exact-size reader `rc` that `NewMessage` made (`pioutil.NewExactReadCloser`), whose right to read
(`backend.readerStreams rc Φ`) `NewMessage` returned (2026-12-28; until then `rc` was the reader it wraps),
and whose `Close` (closing the pipe's reader end: from any goroutine, concurrently with a `Read`,
more than once) returns `nil` or `ErrShortRead` (`snap.closeErr`, F2b-1, 2026-12-05).
(Proved from `msgIs`'s definition since 2026-11-19.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Defs
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvSnapshot
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.snap

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI snap

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- What reading a merged message's fields gives (see the file header). -/
abbrev snap.Message.fields.spec : Prop :=
  ∀ (m ml : Loc) (rc : GoInterface),
  msgIs (GF := GF) m ml rc ⊢
    structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Message
      go!"Message" m ↦□ ml ∗
    (∃ tsz : w64, structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Message
      go!"TotalSize" m ↦□ tsz ∗ ⌜0 ≤ sint.Z tsz⌝) ∗
    ∃ ri : GoInterfaceOk,
      structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Message
        go!"ReadCloser" m ↦□ rc ∗ ⌜rc = GoInterface.ok ri⌝ ∗
      □ {{ (True : IProp GF) }}
          (App (Val #(methods ri.ty go!"Close" ri.v)) (Val #()))
        {{ (err : GoInterface), RET #err; snap.closeErr err }}

end spec

end EtcdGrove
end Perennial
