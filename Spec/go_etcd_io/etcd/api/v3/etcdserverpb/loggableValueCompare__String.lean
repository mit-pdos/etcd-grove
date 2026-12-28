/-
`(*loggableValueCompare).String()` (`raft_internal_stringer.go`: `proto.CompactTextString(m)`) of a non-nil message: some string, with
a bound on its length.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.Loggable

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
abbrev loggableValueCompare.String.spec : Prop :=
  ∀ (l : Loc) (k : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ loggableValueCompare.textRoK l k }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.loggableValueCompare.ty @!! go!"String")) (Val #()))
  {{ (s : GoString), RET #s; ⌜s.length ≤ k⌝ }}

end spec

end EtcdGrove
end Perennial
