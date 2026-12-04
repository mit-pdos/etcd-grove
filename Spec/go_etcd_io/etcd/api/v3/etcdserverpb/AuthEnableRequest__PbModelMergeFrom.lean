/-
`(*etcdserverpb.AuthEnableRequest).PbModelMergeFrom(src)` (#37 S4.3 batch D, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `AuthEnableRequest` being decoded (`authEnableReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`authEnableReqMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthEnableRequest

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
abbrev AuthEnableRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AuthEnableReqC) (src : Loc) (cs : AuthEnableReqC),
  {{ authEnableReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ authEnableReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthEnableRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); authEnableReqDecSt l (if src = null then c else authEnableReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
