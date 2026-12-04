/-
`(*etcdserverpb.MemberUpdateRequest).PbModelMergeFrom(src)` (#37 S4.3 batch H, 2026-12-04, QuePaxa's `Decisions_DecidedSlot`'s files renamed, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `MemberUpdateRequest` being decoded (`memberUpdReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`memberUpdReqMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberUpdateRequest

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
abbrev MemberUpdateRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : MemberUpdReqC) (src : Loc) (cs : MemberUpdReqC),
  {{ memberUpdReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ memberUpdReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberUpdateRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); memberUpdReqDecSt l (if src = null then c else memberUpdReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
