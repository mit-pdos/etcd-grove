/-
`snapshotPayloadReader(req)` (`snapshot_digest.go`, etcd-io/etcd#22953; pr-nocrash/etcd-22953).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.SnapshotDigest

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

/-- **`snapshotPayloadReader(req)`** of a received request whose body is a stream in `Pre` and `Φ`,
having read `s0` (in `Pre`): a reader of the rest of the same stream, from some state at `s0` --
the body itself, or (a digest trailer declared) a digest reader over it, which at the body's `EOF`
checks the trailer's value and returns `errSnapshotDigest` on a mismatch. -/
abbrev rafthttp.snapshotPayloadReader.spec : Prop :=
  ∀ (r : Loc) (R : http.HReq) (rd : GoInterface) (Pre Φ : List w8 → Prop) (e : GoInterface)
    (s0 : List w8),
  Pre s0 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      http.reqAt r R rd ∗ http.bodyStream rd Pre Φ s0 ∗ http.ioEOF e }}
    (App (Val (@! rafthttp.snapshotPayloadReader)) (Val #r))
  {{ (pr : GoInterface), RET #pr; ∃ Src : List w8 → IProp GF,
      http.streamReaderOk pr Src Pre Φ e ∗ Src s0 }}

end spec

end EtcdGrove
end Perennial
