/-
`(*etcdserverpb.InternalAuthenticateRequest).PbModelMergeFrom(src)` (#37 IRR step 1, 2026-12-04, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `InternalAuthenticateRequest` being decoded (`internalAuthReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`internalAuthReqMergeC`). Lean-first.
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
abbrev InternalAuthenticateRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : InternalAuthReqC) (src : Loc) (cs : InternalAuthReqC),
  {{ internalAuthReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ internalAuthReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.InternalAuthenticateRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); internalAuthReqDecSt l (if src = null then c else internalAuthReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
