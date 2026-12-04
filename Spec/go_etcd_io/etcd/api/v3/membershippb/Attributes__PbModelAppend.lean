/-
`(*membershippb.Attributes).PbModelAppend(b, cached)` (#37 IRR step 1, 2026-12-04, `etcdserverpb.Member`'s files without `ID`, `ClientURLs` and `IsLearner`): appends `attrsEnc c`
to `b` and returns `nil` (no message field, so `cached` is not read), the result's array `b`'s when it
fits (`sliceKeep`). Stated over the visible fields and the unknown fields at any fraction
(`attrsFields`), so that it serves a frozen message and an owned one alike. The message must marshal
(`attrsStrValid`: `Name` and every element valid UTF-8; else the method appends the first invalid string and
returns an error, `ValidString`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbAttributes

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
abbrev Attributes.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq d1 du : DFrac) (s1 us : GoSlice) (c : AttrsC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → attrsStrValid c →
  {{ attrsFields (GF := GF) l dq s1 c ∗ s1 ↦*{d1} c.clientUrls ∗
      l.[membershippb.Attributes, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType membershippb.Attributes.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      attrsFields l dq s1 c ∗ s1 ↦*{d1} c.clientUrls ∗
      l.[membershippb.Attributes, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ attrsEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
