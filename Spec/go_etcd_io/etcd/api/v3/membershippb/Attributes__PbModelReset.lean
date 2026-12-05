/-
`(*membershippb.Attributes).PbModelReset()` (#37 IRR step 1, 2026-12-04, `etcdserverpb.Member`'s files without `ID`, `ClientURLs` and `IsLearner`; `proto.Reset`): `*m = Attributes{}`, on an owned
message in any state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbAttributes

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev Attributes.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ attrsAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType membershippb.Attributes.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val membershippb.Attributes) }}

end spec

end EtcdGrove
end Perennial
