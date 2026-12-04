/-
`(*authpb.Permission).PbModelClone()` (#37 S4.3, by the S4.1 recipe; `proto.Clone`): a nil receiver returned as is;
a frozen one (`permRoC`) merged into a new `Permission{}`, which then holds exactly its content, owned
(`permOwnC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbPermission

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
abbrev Permission.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : PermC),
  {{ (⌜l = null⌝ ∨ permRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType authpb.Permission.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType authpb.Permission.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType authpb.Permission.ty) #l'⌝ ∗
        permOwnC l' c }}

end spec

end EtcdGrove
end Perennial
