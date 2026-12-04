/-
`(*etcdserverpb.InternalAuthenticateRequest).PbModelClone()` (#37 IRR step 1, 2026-12-04, by the S4.1 recipe; `proto.Clone`): a nil receiver returned as is;
a frozen one (`internalAuthReqRoC`) merged into a new `InternalAuthenticateRequest{}`, which then holds exactly its content, owned
(`internalAuthReqOwnC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalAuthenticateRequest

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
abbrev InternalAuthenticateRequest.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : InternalAuthReqC),
  {{ (⌜l = null⌝ ∨ internalAuthReqRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.InternalAuthenticateRequest.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.InternalAuthenticateRequest.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.InternalAuthenticateRequest.ty) #l'⌝ ∗
        internalAuthReqOwnC l' c }}

end spec

end EtcdGrove
end Perennial
