/-
`(*etcdserverpb.Member).PbModelAppend(b, cached)` (#37 S4.3 batch H, 2026-12-04, `MemberUpdateRequest`'s files with `Name`, `ClientURLs` and `IsLearner` added, by the S4.1 recipe): appends `memberEnc c`
to `b` and returns `nil` (no message field, so `cached` is not read), the result's array `b`'s when it
fits (`sliceKeep`). Stated over the visible fields and the unknown fields at any fraction
(`memberFields`), so that it serves a frozen message and an owned one alike. The message must marshal
(`memberStrValid`: `Name` and every element valid UTF-8; else the method appends the first invalid string and
returns an error, `ValidString`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMember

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
abbrev Member.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq d1 d2 du : DFrac) (s1 s2 us : GoSlice) (c : MemberC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → memberStrValid c →
  {{ memberFields (GF := GF) l dq s1 s2 c ∗ s1 ↦*{d1} c.peerURLs ∗ s2 ↦*{d2} c.clientURLs ∗
      l.[etcdserverpb.Member, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.Member.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      memberFields l dq s1 s2 c ∗ s1 ↦*{d1} c.peerURLs ∗ s2 ↦*{d2} c.clientURLs ∗
      l.[etcdserverpb.Member, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ memberEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
