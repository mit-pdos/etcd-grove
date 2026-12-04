/-
`(*etcdserverpb.MemberRemoveResponse).PbModelAppend(b, cached)` (#37 S4.3 batch H, 2026-12-04, `LeaseLeasesResponse`'s
files with `Member` elements, by the S4.1 recipe): appends `memberRemoveRespEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The message must marshal (every element's strings valid UTF-8, `memberRemoveRespStrValid`: else an
element's `PbModelAppend` returns an error, which is returned) and the result fit an `int`
(`bs.length + memberRemoveRespSize c < 2^48`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberRemoveResponse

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
abbrev MemberRemoveResponse.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq ds du : DFrac) (ph : Loc) (ss : GoSlice) (ps : List Loc) (us : GoSlice) (c : MemberRemoveRespC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → memberRemoveRespStrValid c → bs.length + memberRemoveRespSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.MemberRemoveResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.MemberRemoveResponse, go!"Members"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      optHdr ph c.header ∗ ([∗list] p;k ∈ ps;c.members, memberRoC p k) ∗
      (if cached then memberRemoveRespSubFresh ph ps c else True) ∗
      l.[etcdserverpb.MemberRemoveResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberRemoveResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.MemberRemoveResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.MemberRemoveResponse, go!"Members"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[etcdserverpb.MemberRemoveResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ memberRemoveRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
