/-
`(*membershippb.Attributes).PbModelClone()` (#37 IRR step 1, 2026-12-04, `etcdserverpb.Member`'s files without `ID`, `ClientURLs` and `IsLearner`; `proto.Clone`): a nil receiver returned as is;
a frozen one (`attrsRoC`) merged into a new `Attributes{}`, which then holds exactly its content, owned
(`attrsOwnC`). Lean-first.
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
abbrev Attributes.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : AttrsC),
  {{ (⌜l = null⌝ ∨ attrsRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType membershippb.Attributes.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType membershippb.Attributes.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType membershippb.Attributes.ty) #l'⌝ ∗
        attrsOwnC l' c }}

end spec

end EtcdGrove
end Perennial
