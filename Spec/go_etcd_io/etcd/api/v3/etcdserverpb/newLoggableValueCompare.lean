/-
`newLoggableValueCompare(c, cv)` (`raft_internal_stringer.go`): a comparison `c` with a `Value` operand `cv`, the value
replaced by its size.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.Redact

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev newLoggableValueCompare.spec : Prop :=
  ∀ (c cv : Loc) (x : GoSlice) (k : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ Compare.textRoK c k ∗
      cv.[etcdserverpb.Compare_Value, go!"Value"] ↦□ x }}
    (App (App (Val (@! etcdserverpb.newLoggableValueCompare)) (Val #c)) (Val #cv))
  {{ (l : Loc), RET #l; loggableValueCompare.textRoK l k }}

end spec

end EtcdGrove
end Perennial
