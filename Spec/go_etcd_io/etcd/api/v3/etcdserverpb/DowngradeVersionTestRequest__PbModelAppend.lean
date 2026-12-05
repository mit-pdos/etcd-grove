/-
`(*etcdserverpb.DowngradeVersionTestRequest).PbModelAppend(b, cached)` (#37 IRR step 1, 2026-12-04, by the S4.1 recipe): appends `downgradeVersionTestReqEnc c`
to `b` and returns `nil` (no message field, so `cached` is not read), the result's array `b`'s when it
fits (`sliceKeep`). Stated over the visible fields and the unknown fields at any fraction
(`downgradeVersionTestReqFields`), so that it serves a frozen message and an owned one alike. The message must marshal
(its `Ver` valid UTF-8: else the method appends it and returns an error, `ValidString`). Lean-first.

`specFail` (#37, `PbMarshalFailOk`, 2026-12-04): the same call at any content, its `Ver` UTF-8 or not:
the method returns `nil` only if `Ver` is valid UTF-8 (the fields and the buffer come back, and `b`'s
array: `sliceKeep`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeVersionTestRequest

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
abbrev DowngradeVersionTestRequest.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (us : GoSlice) (c : DowngradeVersionTestReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → models_lab.pbcodec.utf8Valid c.ver = true →
  {{ downgradeVersionTestReqFields (GF := GF) l dq c ∗
      l.[etcdserverpb.DowngradeVersionTestRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.DowngradeVersionTestRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      downgradeVersionTestReqFields l dq c ∗
      l.[etcdserverpb.DowngradeVersionTestRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ downgradeVersionTestReqEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- See the file header (`specFail`). -/
abbrev DowngradeVersionTestRequest.PbModelAppend.specFail : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (us : GoSlice) (c : DowngradeVersionTestReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ downgradeVersionTestReqFields (GF := GF) l dq c ∗
      l.[etcdserverpb.DowngradeVersionTestRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.DowngradeVersionTestRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      downgradeVersionTestReqFields l dq c ∗
      l.[etcdserverpb.DowngradeVersionTestRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗ sliceKeep w8 b b' ∗
      ⌜err = GoInterface.nil → models_lab.pbcodec.utf8Valid c.ver = true⌝ }}

end spec

end EtcdGrove
end Perennial
