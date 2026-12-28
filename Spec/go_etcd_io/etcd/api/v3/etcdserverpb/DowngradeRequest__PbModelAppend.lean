/-
`(*etcdserverpb.DowngradeRequest).PbModelAppend(b, cached)` (#37 S4.3 batch I, `AuthenticateRequest`'s with an enum): appends `downgradeReqEnc c`
to `b` and returns `nil` (no message field, so `cached` is not read), the result's array `b`'s when it
fits (`sliceKeep`). Stated over the visible fields and the unknown fields at any fraction
(`downgradeReqFields`), so that it serves a frozen message and an owned one alike. The message must marshal
(its `Version` valid UTF-8: else the method appends it and returns an error, `ValidString`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeRequest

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
abbrev DowngradeRequest.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (us : GoSlice) (c : DowngradeReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → downgradeReqStrOk c →
  {{ downgradeReqFields (GF := GF) l dq c ∗
      l.[etcdserverpb.DowngradeRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.DowngradeRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      downgradeReqFields l dq c ∗
      l.[etcdserverpb.DowngradeRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ downgradeReqEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- **At any content and any size-cache state**: if the method returns `nil`, exactly the content's encoding was appended, and the
content marshals. -/
abbrev DowngradeRequest.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (us : GoSlice) (c : DowngradeReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ downgradeReqFields (GF := GF) l dq c ∗
      l.[etcdserverpb.DowngradeRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.DowngradeRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      downgradeReqFields l dq c ∗
      l.[etcdserverpb.DowngradeRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗
        b' ↦* (bs ++ downgradeReqEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ ⌜downgradeReqStrOk c⌝) }}

end spec

end EtcdGrove
end Perennial
