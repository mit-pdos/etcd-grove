/- The physical compaction option sets one field of the operation. -/
module
public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI go_etcd_io.etcd.client.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]

def compactPhysical (f : GoFunc) : IProp GF :=
  iprop(□ ∀ (p : Loc) (op : CompactOp),
    {{ p ↦ op }} (App (Val #f) (Val #p))
    {{ RET #(); p ↦ { op with physical' := true } }})

abbrev WithCompactPhysical.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 }}
    (App (Val (@! go_etcd_io.etcd.client.v3.WithCompactPhysical)) (Val #()))
  {{ (f : GoFunc), RET #f; compactPhysical f }}

end Perennial.EtcdGrove
