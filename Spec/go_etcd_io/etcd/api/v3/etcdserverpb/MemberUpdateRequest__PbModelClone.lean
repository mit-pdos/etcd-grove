/-
`(*etcdserverpb.MemberUpdateRequest).PbModelClone()` (#37 S4.3 batch H, 2026-12-04, QuePaxa's `Decisions_DecidedSlot`'s files renamed, by the S4.1 recipe; `proto.Clone`): a nil receiver returned as is;
a frozen one (`memberUpdReqRoC`) merged into a new `MemberUpdateRequest{}`, which then holds exactly its content, owned
(`memberUpdReqOwnC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberUpdateRequest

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
abbrev MemberUpdateRequest.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : MemberUpdReqC),
  {{ (⌜l = null⌝ ∨ memberUpdReqRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberUpdateRequest.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.MemberUpdateRequest.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.MemberUpdateRequest.ty) #l'⌝ ∗
        memberUpdReqOwnC l' c }}

end spec

end EtcdGrove
end Perennial
