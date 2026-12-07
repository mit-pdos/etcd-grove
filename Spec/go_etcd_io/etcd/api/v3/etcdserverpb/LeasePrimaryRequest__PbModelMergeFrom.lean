/-
(Lease timing S5, 2026-12-06, #90: written from `MemberRemoveRequest`'s file by renaming: the fork's new `LeasePrimaryRequest` has the same Go code, one `uint64` field numbered 1.)
`(*etcdserverpb.LeasePrimaryRequest).PbModelMergeFrom(src)` (#37 S4.3, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `LeasePrimaryRequest` being decoded (`leasePrimaryReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`leasePrimaryReqMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeasePrimaryRequest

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
abbrev LeasePrimaryRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : LeasePrimaryReqC) (src : Loc) (cs : LeasePrimaryReqC),
  {{ leasePrimaryReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ leasePrimaryReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeasePrimaryRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); leasePrimaryReqDecSt l (if src = null then c else leasePrimaryReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
