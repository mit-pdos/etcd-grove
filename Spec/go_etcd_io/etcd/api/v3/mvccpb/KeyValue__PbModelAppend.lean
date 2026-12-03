/-
`(*mvccpb.KeyValue).PbModelAppend(b, cached)` (#37 S4.1): appends `kvEnc c`, over the visible
and unknown fields at any fraction (as `PutRequest`'s). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbKeyValue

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
abbrev mvccpb.KeyValue.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq dk dv du : DFrac) (ks vs us : GoSlice) (c : KvC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ kvFields (GF := GF) l dq ks vs c ∗ ks ↦*{dk} c.key ∗ vs ↦*{dv} c.value ∗
      l.[mvccpb.KeyValue, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType mvccpb.KeyValue.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      kvFields l dq ks vs c ∗ ks ↦*{dk} c.key ∗ vs ↦*{dv} c.value ∗
      l.[mvccpb.KeyValue, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ kvEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
