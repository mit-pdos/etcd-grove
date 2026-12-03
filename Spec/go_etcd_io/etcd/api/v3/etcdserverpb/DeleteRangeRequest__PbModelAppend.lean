/-
`(*etcdserverpb.DeleteRangeRequest).PbModelAppend(b, cached)` (#37 S4.3, by the S4.1 recipe): appends `delRangeReqEnc c`
to `b` and returns `nil` (no message field, so `cached` is not read), the result's array `b`'s when it
fits (`sliceKeep`). Stated over the visible fields and the unknown fields at any fraction
(`delRangeReqFields`), so that it serves a frozen message and an owned one alike. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeRequest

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
abbrev DeleteRangeRequest.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq d1 d2 du : DFrac) (s1 s2 us : GoSlice) (c : DelRangeReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ delRangeReqFields (GF := GF) l dq s1 s2 c ∗ s1 ↦*{d1} c.key ∗ s2 ↦*{d2} c.rangeEnd ∗
      l.[etcdserverpb.DeleteRangeRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.DeleteRangeRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      delRangeReqFields l dq s1 s2 c ∗ s1 ↦*{d1} c.key ∗ s2 ↦*{d2} c.rangeEnd ∗
      l.[etcdserverpb.DeleteRangeRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ delRangeReqEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
