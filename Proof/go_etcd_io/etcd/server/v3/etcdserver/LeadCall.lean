/- The local election witness survives the actual atomic load and comparison. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

abbrev EtcdServer.getLead.specAt : Prop :=
  ∀ (cl : Cluster) (s : Loc) (id : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ leadCell (srvLeadAddr s) cl id }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"getLead")) (Val #()))
  {{ (v : w64), RET #v; leadSeen cl id v }}

abbrev EtcdServer.Lead.specAt : Prop :=
  ∀ (cl : Cluster) (s : Loc) (id : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ leadCell (srvLeadAddr s) cl id }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Lead")) (Val #()))
  {{ (v : w64), RET #v; leadSeen cl id v }}

abbrev EtcdServer.isLeader.specAt : Prop :=
  ∀ (cl : Cluster) (s : Loc) (id : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvMemberIDAddr s ↦□ id ∗ leadCell (srvLeadAddr s) cl id }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"isLeader")) (Val #()))
  {{ (b : Bool), RET #b; □ (⌜b = true ∧ id ≠ W64 0⌝ -∗ enteredByCluster cl id) }}

end spec
end EtcdGrove
end Perennial
