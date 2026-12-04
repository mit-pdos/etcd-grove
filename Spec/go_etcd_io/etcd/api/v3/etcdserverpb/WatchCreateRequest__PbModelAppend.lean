/-
`(*etcdserverpb.WatchCreateRequest).PbModelAppend(b, cached)` (#37 S4.3 batch G, by the S4.1 recipe): appends `watchCreateReqEnc c`
to `b` and returns `nil` (no message field, so `cached` is not read), the result's array `b`'s when it
fits (`sliceKeep`). Stated over the visible fields and the unknown fields at any fraction
(`watchCreateReqFields`), so that it serves a frozen message and an owned one alike. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchCreateRequest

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
abbrev WatchCreateRequest.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq d1 d2 d3 du : DFrac) (s1 s2 s3 us : GoSlice) (c : WatchCreateReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ watchCreateReqFields (GF := GF) l dq s1 s2 s3 c ∗ s1 ↦*{d1} c.key ∗ s2 ↦*{d2} c.rangeEnd ∗
      s3 ↦*{d3} c.filters ∗
      l.[etcdserverpb.WatchCreateRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchCreateRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      watchCreateReqFields l dq s1 s2 s3 c ∗ s1 ↦*{d1} c.key ∗ s2 ↦*{d2} c.rangeEnd ∗ s3 ↦*{d3} c.filters ∗
      l.[etcdserverpb.WatchCreateRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ watchCreateReqEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
