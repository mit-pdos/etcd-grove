/- `(*DowngradeInfo).GetEnabled` (`api/etcdserverpb/rpc.pb.go`) on a decoded Status reply's `DowngradeInfo`
(#102 item 10). Lean-first (no Rocq counterpart). -/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InvStatusMsg

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI etcd_dist EtcdPb go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `d.GetEnabled()` returns the decoded message's `Enabled`; `false` for a missing message (`d` is nil). -/
abbrev DowngradeInfo.GetEnabled.spec : Prop :=
  ∀ (p : Loc) (d : Option DowngradeInfoC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ statusDowngradeAt p d }}
    (App (Val (p @!! go.GoType.PointerType etcdserverpb.DowngradeInfo.ty @!! go!"GetEnabled")) (Val #()))
  {{ RET #((d.map DowngradeInfoC.enabled).getD false); True }}

end spec

end EtcdGrove
end Perennial
