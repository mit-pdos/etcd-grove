/-
`(*etcdserverpb.Member).PbModelMergeFrom(src)` (#37 S4.3 batch H, 2026-12-04, `MemberUpdateRequest`'s files with `Name`, `ClientURLs` and `IsLearner` added, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `Member` being decoded (`memberDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`memberMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMember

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
abbrev Member.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : MemberC) (src : Loc) (cs : MemberC),
  {{ memberDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ memberRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.Member.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); memberDecSt l (if src = null then c else memberMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
