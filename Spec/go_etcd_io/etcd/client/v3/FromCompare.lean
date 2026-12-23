/-
`clientv3.FromCompare` (`client/v3/compare.go`) wraps a clone of a protobuf comparison
for the proxy's call to `OpTxn`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvCmp

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The returned `Cmp` holds the same comparison model as the frozen request field. -/
abbrev FromCompare.spec : Prop :=
  ∀ (p : Loc) (m : CmpModel),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ compareFrozenAt p m }}
    (App (Val (@! go_etcd_io.etcd.client.v3.FromCompare)) (Val #p))
  {{ (c : go_etcd_io.etcd.client.v3.Cmp), RET #c; cmpAt c m }}

end spec

end EtcdGrove
end Perennial
