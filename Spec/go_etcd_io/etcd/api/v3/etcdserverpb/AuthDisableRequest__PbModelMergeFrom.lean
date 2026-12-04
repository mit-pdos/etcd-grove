/-
`(*etcdserverpb.AuthDisableRequest).PbModelMergeFrom(src)` (#37 S4.3 batch D, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `AuthDisableRequest` being decoded (`authDisableReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`authDisableReqMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthDisableRequest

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
abbrev AuthDisableRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AuthDisableReqC) (src : Loc) (cs : AuthDisableReqC),
  {{ authDisableReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ authDisableReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthDisableRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); authDisableReqDecSt l (if src = null then c else authDisableReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
