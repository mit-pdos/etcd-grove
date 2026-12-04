/-
`(*etcdserverpb.AuthUserListResponse).PbModelClone()` (#37 S4.3 batch H, 2026-12-04; by the S4.1 recipe; `proto.Clone`): a frozen receiver merged into a new
`AuthUserListResponse{}`, its sub-messages then frozen: the owned object holding exactly its content. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserListResponse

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
abbrev AuthUserListResponse.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserListRespC),
  {{ (⌜l = null⌝ ∨ authUserListRespRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserListResponse.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.AuthUserListResponse.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.AuthUserListResponse.ty) #l'⌝ ∗
        authUserListRespOwnC l' c }}

end spec

end EtcdGrove
end Perennial
