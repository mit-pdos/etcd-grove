/-
`(*Transport).setPeerVersion` (`transport.go`; added by etcd-io/etcd#22261, pr-nocrash 2026-11-27).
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

/-- `t.setPeerVersion(id, v)` of a peer version `v`: returns (`v` stored for `id`). -/
abbrev rafthttp.Transport.setPeerVersion.spec : Prop :=
  ∀ (t : Loc) (id : go_etcd_io.etcd.client.pkg.v3.types.ID) (v : Loc),
  {{ trPeerVers (GF := GF) t ∗ peerVerOk v }}
    (App (App (Val (t @!! go.GoType.PointerType rafthttp.Transport.ty @!! go!"setPeerVersion")) (Val #id)) (Val #v))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
