/-
`(*etcdserverpb.MemberPromoteRequest).PbModelMergeFrom(src)` (#37 S4.3, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `MemberPromoteRequest` being decoded (`memberPromoteReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`memberPromoteReqMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberPromoteRequest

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
abbrev MemberPromoteRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : MemberPromoteReqC) (src : Loc) (cs : MemberPromoteReqC),
  {{ memberPromoteReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ memberPromoteReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberPromoteRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); memberPromoteReqDecSt l (if src = null then c else memberPromoteReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
