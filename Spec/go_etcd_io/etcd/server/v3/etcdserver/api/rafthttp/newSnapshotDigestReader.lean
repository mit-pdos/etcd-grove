/-
`newSnapshotDigestReader(r, finish)` (`snapshot_digest.go`, etcd-io/etcd#22953; pr-nocrash/etcd-22953).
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

/-- **`newSnapshotDigestReader(rd, finish)`** of a reader of the stream in `Pre` and `Φ` at its
state `Src r0` and a `finish` of `digestFinOk`: a fresh digest reader having read `r0`. -/
abbrev rafthttp.newSnapshotDigestReader.spec : Prop :=
  ∀ (rd : GoInterface) (f : GoFunc) (Src : List w8 → IProp GF) (F : IProp GF)
    (Pre Φ : List w8 → Prop) (e : GoInterface) (r0 : List w8),
  Pre r0 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      http.strongReaderOk rd Src Pre Φ e ∗ digestFinOk f Src F ∗ Src r0 }}
    (App (App (Val (@! rafthttp.newSnapshotDigestReader)) (Val #rd)) (Val #f))
  {{ (d : Loc), RET #d; digestOwn d Src F Pre Φ e r0 }}

end spec

end EtcdGrove
end Perennial
