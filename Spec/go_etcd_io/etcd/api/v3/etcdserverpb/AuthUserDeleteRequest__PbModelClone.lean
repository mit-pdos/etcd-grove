/-
`(*etcdserverpb.AuthUserDeleteRequest).PbModelClone()` (#37 S4.3 batch D, by the S4.1 recipe; `proto.Clone`): a nil receiver returned as is;
a frozen one (`authUserDeleteReqRoC`) merged into a new `AuthUserDeleteRequest{}`, which then holds exactly its content, owned
(`authUserDeleteReqOwnC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserDeleteRequest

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
abbrev AuthUserDeleteRequest.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserDeleteReqC),
  {{ (⌜l = null⌝ ∨ authUserDeleteReqRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserDeleteRequest.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.AuthUserDeleteRequest.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.AuthUserDeleteRequest.ty) #l'⌝ ∗
        authUserDeleteReqOwnC l' c }}

end spec

end EtcdGrove
end Perennial
