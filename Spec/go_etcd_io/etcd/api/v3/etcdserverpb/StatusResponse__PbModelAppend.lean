/-
`(*etcdserverpb.StatusResponse).PbModelAppend(b, cached)` (#37 S4.3 batch I, 2026-12-04, pb37-h-s43r, `MemberAddResponse`'s spec with its second sub-message a `DowngradeInfo` and its repeated `Member` replaced by value fields, `PbStatusResponse.lean`): appends `statusRespEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The message must marshal (its strings valid UTF-8, `statusRespStrValid`: else the string's
check, or the `DowngradeInfo`'s `PbModelAppend`, returns an error, which is returned) and the result fit an `int`
(`bs.length + statusRespSize c < 2^48`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbStatusResponse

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
abbrev StatusResponse.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq ds du : DFrac) (ph pd : Loc) (ss us : GoSlice) (c : StatusRespC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → statusRespStrValid c → bs.length + statusRespSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      statusRespFields (GF := GF) l dq ph pd ss c ∗ ss ↦*{ds} c.errors ∗
      optHdr ph c.header ∗ optDowngradeInfo pd c.downgradeInfo ∗
      (if cached then statusRespSubFresh ph pd c else True) ∗
      l.[etcdserverpb.StatusResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.StatusResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      statusRespFields l dq ph pd ss c ∗ ss ↦*{ds} c.errors ∗
      l.[etcdserverpb.StatusResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ statusRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- **At any content and any size-cache state** (the sub-messages' cached sizes may be stale: the method compares each with what it
appended): if the method returns `nil`, exactly the content's encoding was appended, and the content marshals. -/
abbrev StatusResponse.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq ds du : DFrac) (ph pd : Loc) (ss us : GoSlice) (c : StatusRespC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      statusRespFields (GF := GF) l dq ph pd ss c ∗ ss ↦*{ds} c.errors ∗
      optHdr ph c.header ∗ optDowngradeInfo pd c.downgradeInfo ∗
      l.[etcdserverpb.StatusResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.StatusResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      statusRespFields l dq ph pd ss c ∗ ss ↦*{ds} c.errors ∗
      l.[etcdserverpb.StatusResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗
        b' ↦* (bs ++ statusRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ ⌜statusRespStrValid c⌝) }}

end spec

end EtcdGrove
end Perennial
