/-
`(*etcdserverpb.AuthUserChangePasswordRequest).PbModelMergeFrom(src)` (#37 S4.3 batch D, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `AuthUserChangePasswordRequest` being decoded (`authUserChangePasswordReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`authUserChangePasswordReqMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserChangePasswordRequest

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
abbrev AuthUserChangePasswordRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserChangePasswordReqC) (src : Loc) (cs : AuthUserChangePasswordReqC),
  {{ authUserChangePasswordReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ authUserChangePasswordReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserChangePasswordRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); authUserChangePasswordReqDecSt l (if src = null then c else authUserChangePasswordReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
