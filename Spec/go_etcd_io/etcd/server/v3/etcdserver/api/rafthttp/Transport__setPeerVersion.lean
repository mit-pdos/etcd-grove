/-
`(*Transport).setPeerVersion(id, v)` (`transport.go`; etcd-io/etcd#20915, pr-nocrash 2026-11-27).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.PeerVersions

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

/-- **`t.setPeerVersion(id, v)`** of a transport's `peerVersions` and a version `v`, `nil` or one
anyone may read: stores it for `id`; returns. -/
abbrev rafthttp.Transport.setPeerVersion.spec : Prop :=
  ∀ (t : Loc) (id : w64) (v : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      peerVersionsOk t ∗ semverPtrOk v }}
    (App (App (Val (t @!! go.GoType.PointerType rafthttp.Transport.ty @!! go!"setPeerVersion"))
      (Val #id)) (Val #v))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
