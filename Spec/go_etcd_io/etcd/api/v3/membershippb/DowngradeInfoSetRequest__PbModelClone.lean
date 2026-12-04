/-
`(*membershippb.DowngradeInfoSetRequest).PbModelClone()` (#37 IRR step 1, 2026-12-04, `DowngradeRequest`'s with a `bool` for its enum; `proto.Clone`): a nil receiver returned as is;
a frozen one (`downgradeInfoSetReqRoC`) merged into a new `DowngradeInfoSetRequest{}`, which then holds exactly its content, owned
(`downgradeInfoSetReqOwnC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbDowngradeInfoSetRequest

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
abbrev DowngradeInfoSetRequest.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : DowngradeInfoSetReqC),
  {{ (⌜l = null⌝ ∨ downgradeInfoSetReqRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType membershippb.DowngradeInfoSetRequest.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType membershippb.DowngradeInfoSetRequest.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType membershippb.DowngradeInfoSetRequest.ty) #l'⌝ ∗
        downgradeInfoSetReqOwnC l' c }}

end spec

end EtcdGrove
end Perennial
