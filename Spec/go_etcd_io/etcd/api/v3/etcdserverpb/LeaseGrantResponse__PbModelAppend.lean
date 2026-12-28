/-
`(*etcdserverpb.LeaseGrantResponse).PbModelAppend(b, cached)` (#37 S4.3 batch B, by the S4.1 recipe): appends `leaseGrantRespEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The result must fit an `int` (`bs.length + leaseGrantRespSize c < 2^48`), and the message must
marshal (its `Error` valid UTF-8: else the method appends it and returns an error, `ValidString`). Lean-first.

`specFail` (#37, `PbMarshalFailOk`, 2026-12-04): the same call at any content: the method returns `nil`
only if `error` is valid UTF-8 (the fields and the buffer come back, and `b`'s array: `sliceKeep`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseGrantResponse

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
abbrev LeaseGrantResponse.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (ph : Loc) (us : GoSlice) (c : LeaseGrantRespC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → models_lab.pbcodec.utf8Valid c.error = true → bs.length + leaseGrantRespSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"ID"] ↦{dq} c.id ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"TTL"] ↦{dq} c.ttl ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"Error"] ↦{dq} c.error ∗
      optHdr ph c.header ∗ (if cached then leaseGrantRespSubFresh ph c else True) ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseGrantResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.LeaseGrantResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"ID"] ↦{dq} c.id ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"TTL"] ↦{dq} c.ttl ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"Error"] ↦{dq} c.error ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ leaseGrantRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- **At every size, whatever the size caches hold** (K-a2's repair, `PbExactOk`): if `nil` comes back, the encoding was
appended and the strings are valid UTF-8. A sub-message's length prefix is compared with what follows it, so a stale or wrapped size is an error. -/
abbrev LeaseGrantResponse.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (ph : Loc) (us : GoSlice) (c : LeaseGrantRespC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"ID"] ↦{dq} c.id ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"TTL"] ↦{dq} c.ttl ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"Error"] ↦{dq} c.error ∗
      optHdr ph c.header ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseGrantResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.LeaseGrantResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"ID"] ↦{dq} c.id ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"TTL"] ↦{dq} c.ttl ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"Error"] ↦{dq} c.error ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ leaseGrantRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
        ⌜models_lab.pbcodec.utf8Valid c.error = true⌝) }}

/-- See the file header (`specFail`). -/
abbrev LeaseGrantResponse.PbModelAppend.specFail : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (ph : Loc) (us : GoSlice) (c : LeaseGrantRespC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → bs.length + leaseGrantRespSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"ID"] ↦{dq} c.id ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"TTL"] ↦{dq} c.ttl ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"Error"] ↦{dq} c.error ∗
      optHdr ph c.header ∗ (if cached then leaseGrantRespSubFresh ph c else True) ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseGrantResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.LeaseGrantResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"ID"] ↦{dq} c.id ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"TTL"] ↦{dq} c.ttl ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"Error"] ↦{dq} c.error ∗
      l.[etcdserverpb.LeaseGrantResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗ sliceKeep w8 b b' ∗
      ⌜err = GoInterface.nil → models_lab.pbcodec.utf8Valid c.error = true⌝ }}

end spec

end EtcdGrove
end Perennial
