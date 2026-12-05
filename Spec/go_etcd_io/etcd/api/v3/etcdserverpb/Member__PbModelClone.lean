/-
`(*etcdserverpb.Member).PbModelClone()` (#37 S4.3 batch H, 2026-12-04, `MemberUpdateRequest`'s files with `Name`, `ClientURLs` and `IsLearner` added, by the S4.1 recipe; `proto.Clone`): a nil receiver returned as is;
a frozen one (`memberRoC`) merged into a new `Member{}`, which then holds exactly its content, owned
(`memberOwnC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMember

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
abbrev Member.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : MemberC),
  {{ (⌜l = null⌝ ∨ memberRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.Member.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.Member.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.Member.ty) #l'⌝ ∗
        memberOwnC l' c }}

end spec

end EtcdGrove
end Perennial
