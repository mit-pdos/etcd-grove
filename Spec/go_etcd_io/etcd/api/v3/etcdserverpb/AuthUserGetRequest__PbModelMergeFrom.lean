/-
`(*etcdserverpb.AuthUserGetRequest).PbModelMergeFrom(src)` (#37 S4.3 batch D, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `AuthUserGetRequest` being decoded (`authUserGetReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`authUserGetReqMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGetRequest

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
abbrev AuthUserGetRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserGetReqC) (src : Loc) (cs : AuthUserGetReqC),
  {{ authUserGetReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ authUserGetReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserGetRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); authUserGetReqDecSt l (if src = null then c else authUserGetReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
