/-
`(*Transport).getPeerVersion(id)` (`transport.go`; etcd-io/etcd#20915, pr-nocrash 2026-11-27).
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

/-- **`t.getPeerVersion(id)`** of a transport's `peerVersions`: the version last stored for `id`, or
`nil`; either way `nil` or a version anyone may read (`semverPtrOk`). -/
abbrev rafthttp.Transport.getPeerVersion.spec : Prop :=
  ∀ (t : Loc) (id : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      peerVersionsOk t }}
    (App (Val (t @!! go.GoType.PointerType rafthttp.Transport.ty @!! go!"getPeerVersion")) (Val #id))
  {{ (p : Loc), RET #p; semverPtrOk p }}

end spec

end EtcdGrove
end Perennial
