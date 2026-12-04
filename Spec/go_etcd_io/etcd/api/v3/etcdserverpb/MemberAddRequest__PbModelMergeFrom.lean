/-
`(*etcdserverpb.MemberAddRequest).PbModelMergeFrom(src)` (#37 S4.3 batch H, 2026-12-04, `Member`'s files without `ID`, `Name` and `ClientURLs`, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `MemberAddRequest` being decoded (`memberAddReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`memberAddReqMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberAddRequest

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
abbrev MemberAddRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : MemberAddReqC) (src : Loc) (cs : MemberAddReqC),
  {{ memberAddReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ memberAddReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberAddRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); memberAddReqDecSt l (if src = null then c else memberAddReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
