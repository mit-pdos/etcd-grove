/-
`(*etcdserverpb.MemberAddRequest).PbModelAppend(b, cached)` (#37 S4.3 batch H, 2026-12-04, `Member`'s files without `ID`, `Name` and `ClientURLs`, by the S4.1 recipe): appends `memberAddReqEnc c`
to `b` and returns `nil` (no message field, so `cached` is not read), the result's array `b`'s when it
fits (`sliceKeep`). Stated over the visible fields and the unknown fields at any fraction
(`memberAddReqFields`), so that it serves a frozen message and an owned one alike. The message must marshal
(`memberAddReqStrValid`: every element valid UTF-8; else the method appends the first invalid one and returns an
error, `ValidString`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberAddRequest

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
abbrev MemberAddRequest.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq d1 du : DFrac) (s1 us : GoSlice) (c : MemberAddReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → memberAddReqStrValid c →
  {{ memberAddReqFields (GF := GF) l dq s1 c ∗ s1 ↦*{d1} c.peerURLs ∗
      l.[etcdserverpb.MemberAddRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberAddRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      memberAddReqFields l dq s1 c ∗ s1 ↦*{d1} c.peerURLs ∗
      l.[etcdserverpb.MemberAddRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ memberAddReqEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
