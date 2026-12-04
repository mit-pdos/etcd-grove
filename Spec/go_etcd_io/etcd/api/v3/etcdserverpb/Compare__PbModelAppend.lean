/-
`(*etcdserverpb.Compare).PbModelAppend(b, cached)` (#37 S4.3, by the S4.1 recipe): appends `cmpEnc c`
to `b` and returns `nil` (no message field, so `cached` is not read), the result's array `b`'s when it
fits (`sliceKeep`). Stated over the visible fields, the oneof's member (`cmpTUAt`) and the unknown fields
at any fraction (`cmpFields`), so that it serves a frozen message and an owned one alike. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompare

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
abbrev Compare.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq d3 d4 du dt db : DFrac) (s3 s4 us : GoSlice) (iv : GoInterface) (c : CmpC) (b : GoSlice)
    (bs : List w8) (cached : Bool),
  l ≠ null →
  {{ cmpFields (GF := GF) l dq s3 s4 iv c ∗ s3 ↦*{d3} c.key ∗ s4 ↦*{d4} c.rangeEnd ∗ cmpTUAt iv dt db c.targetUnion ∗
      l.[etcdserverpb.Compare, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.Compare.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      cmpFields l dq s3 s4 iv c ∗ s3 ↦*{d3} c.key ∗ s4 ↦*{d4} c.rangeEnd ∗ cmpTUAt iv dt db c.targetUnion ∗
      l.[etcdserverpb.Compare, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ cmpEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
