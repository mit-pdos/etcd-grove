/-
`(*membershippb.DowngradeInfoSetRequest).PbModelAppend(b, cached)` (#37 IRR step 1, 2026-12-04, `DowngradeRequest`'s with a `bool` for its enum): appends `downgradeInfoSetReqEnc c`
to `b` and returns `nil` (no message field, so `cached` is not read), the result's array `b`'s when it
fits (`sliceKeep`). Stated over the visible fields and the unknown fields at any frenabled
(`downgradeInfoSetReqFields`), so that it serves a frozen message and an owned one alike. The message must marshal
(its `Ver` valid UTF-8: else the method appends it and returns an error, `ValidString`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbDowngradeInfoSetRequest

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
abbrev DowngradeInfoSetRequest.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (us : GoSlice) (c : DowngradeInfoSetReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → downgradeInfoSetReqStrOk c →
  {{ downgradeInfoSetReqFields (GF := GF) l dq c ∗
      l.[membershippb.DowngradeInfoSetRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType membershippb.DowngradeInfoSetRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      downgradeInfoSetReqFields l dq c ∗
      l.[membershippb.DowngradeInfoSetRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ downgradeInfoSetReqEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
