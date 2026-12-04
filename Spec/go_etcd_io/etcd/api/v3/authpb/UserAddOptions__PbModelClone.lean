/-
`(*authpb.UserAddOptions).PbModelClone()` (#37 S4.3 batch F, by the S4.1 recipe; `proto.Clone`): a nil receiver returned as is;
a frozen one (`userAddOptsRoC`) merged into a new `UserAddOptions{}`, which then holds exactly its content, owned
(`userAddOptsOwnC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUserAddOptions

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
abbrev UserAddOptions.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : UserAddOptsC),
  {{ (⌜l = null⌝ ∨ userAddOptsRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType authpb.UserAddOptions.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType authpb.UserAddOptions.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType authpb.UserAddOptions.ty) #l'⌝ ∗
        userAddOptsOwnC l' c }}

end spec

end EtcdGrove
end Perennial
