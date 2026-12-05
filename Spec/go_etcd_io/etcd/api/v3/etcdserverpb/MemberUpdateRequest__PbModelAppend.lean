/-
`(*etcdserverpb.MemberUpdateRequest).PbModelAppend(b, cached)` (#37 S4.3 batch H, 2026-12-04, QuePaxa's `Decisions_DecidedSlot`'s files renamed, by the S4.1 recipe): appends `memberUpdReqEnc c`
to `b` and returns `nil` (no message field, so `cached` is not read), the result's array `b`'s when it
fits (`sliceKeep`). Stated over the visible fields and the unknown fields at any fraction
(`memberUpdReqFields`), so that it serves a frozen message and an owned one alike. The message must marshal
(every element valid UTF-8: else the method appends the first invalid one and returns an error,
`ValidString`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberUpdateRequest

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
abbrev MemberUpdateRequest.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq d1 du : DFrac) (s1 us : GoSlice) (c : MemberUpdReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → (∀ s ∈ c.peerURLs, models_lab.pbcodec.utf8Valid s = true) →
  {{ memberUpdReqFields (GF := GF) l dq s1 c ∗ s1 ↦*{d1} c.peerURLs ∗
      l.[etcdserverpb.MemberUpdateRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberUpdateRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      memberUpdReqFields l dq s1 c ∗ s1 ↦*{d1} c.peerURLs ∗
      l.[etcdserverpb.MemberUpdateRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ memberUpdReqEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
