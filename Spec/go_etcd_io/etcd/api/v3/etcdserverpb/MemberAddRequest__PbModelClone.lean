/-
`(*etcdserverpb.MemberAddRequest).PbModelClone()` (#37 S4.3 batch H, 2026-12-04, `Member`'s files without `ID`, `Name` and `ClientURLs`, by the S4.1 recipe; `proto.Clone`): a nil receiver returned as is;
a frozen one (`memberAddReqRoC`) merged into a new `MemberAddRequest{}`, which then holds exactly its content, owned
(`memberAddReqOwnC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberAddRequest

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
abbrev MemberAddRequest.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : MemberAddReqC),
  {{ (⌜l = null⌝ ∨ memberAddReqRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberAddRequest.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.MemberAddRequest.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.MemberAddRequest.ty) #l'⌝ ∗
        memberAddReqOwnC l' c }}

end spec

end EtcdGrove
end Perennial
