/-
`(*etcdserverpb.MemberPromoteRequest).PbModelClone()` (#37 S4.3, by the S4.1 recipe; `proto.Clone`): a nil receiver returned as is;
a frozen one (`memberPromoteReqRoC`) merged into a new `MemberPromoteRequest{}`, which then holds exactly its content, owned
(`memberPromoteReqOwnC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberPromoteRequest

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
abbrev MemberPromoteRequest.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : MemberPromoteReqC),
  {{ (⌜l = null⌝ ∨ memberPromoteReqRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberPromoteRequest.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.MemberPromoteRequest.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.MemberPromoteRequest.ty) #l'⌝ ∗
        memberPromoteReqOwnC l' c }}

end spec

end EtcdGrove
end Perennial
