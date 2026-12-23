/-
`(*authpb.User).PbModelClone()` (#91 landing B2, 2026-12-23; `proto.Clone`): a frozen receiver merged into a new
`User{}`, the decoded object holding exactly its content. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUser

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
abbrev User.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserC),
  {{ (⌜l = null⌝ ∨ authUserRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType authpb.User.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType authpb.User.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType authpb.User.ty) #l'⌝ ∗
        authUserDecC l' c }}

end spec

end EtcdGrove
end Perennial
