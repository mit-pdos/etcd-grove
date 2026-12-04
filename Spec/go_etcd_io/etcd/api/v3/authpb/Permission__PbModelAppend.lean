/-
`(*authpb.Permission).PbModelAppend(b, cached)` (#37 S4.3, by the S4.1 recipe): appends `permEnc c`
to `b` and returns `nil` (no message field, so `cached` is not read), the result's array `b`'s when it
fits (`sliceKeep`). Stated over the visible fields and the unknown fields at any fraction
(`permFields`), so that it serves a frozen message and an owned one alike. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbPermission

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
abbrev Permission.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq d2 d3 du : DFrac) (s2 s3 us : GoSlice) (c : PermC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ permFields (GF := GF) l dq s2 s3 c ∗ s2 ↦*{d2} c.key ∗ s3 ↦*{d3} c.rangeEnd ∗
      l.[authpb.Permission, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType authpb.Permission.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      permFields l dq s2 s3 c ∗ s2 ↦*{d2} c.key ∗ s3 ↦*{d3} c.rangeEnd ∗
      l.[authpb.Permission, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ permEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
