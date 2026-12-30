/-
`(*etcdserverpb.HashKVResponse).PbModelAppend(b, cached)` (#37 S4.3 batch I, by the S4.1 recipe): appends `hashKVRespEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The result must fit an `int` (`bs.length + hashKVRespSize c < 2^48`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashKVResponse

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
abbrev HashKVResponse.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (ph : Loc) (us : GoSlice) (c : HashKVRespC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → bs.length + hashKVRespSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.HashKVResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.HashKVResponse, go!"Hash"] ↦{dq} c.hash ∗
      l.[etcdserverpb.HashKVResponse, go!"CompactRevision"] ↦{dq} c.compactRevision ∗
      l.[etcdserverpb.HashKVResponse, go!"HashRevision"] ↦{dq} c.hashRevision ∗
      optHdr ph c.header ∗ (if cached then hashKVRespSubFresh ph c else True) ∗
      l.[etcdserverpb.HashKVResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.HashKVResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.HashKVResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.HashKVResponse, go!"Hash"] ↦{dq} c.hash ∗
      l.[etcdserverpb.HashKVResponse, go!"CompactRevision"] ↦{dq} c.compactRevision ∗
      l.[etcdserverpb.HashKVResponse, go!"HashRevision"] ↦{dq} c.hashRevision ∗
      l.[etcdserverpb.HashKVResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ hashKVRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- **At every size, whatever the size caches hold** (K-a2's repair, `PbExactOk`): if `nil` comes back, the encoding was
appended. A sub-message's length prefix is compared with what follows it, so a stale or wrapped size is an error. -/
abbrev HashKVResponse.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (ph : Loc) (us : GoSlice) (c : HashKVRespC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.HashKVResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.HashKVResponse, go!"Hash"] ↦{dq} c.hash ∗
      l.[etcdserverpb.HashKVResponse, go!"CompactRevision"] ↦{dq} c.compactRevision ∗
      l.[etcdserverpb.HashKVResponse, go!"HashRevision"] ↦{dq} c.hashRevision ∗
      optHdr ph c.header ∗
      l.[etcdserverpb.HashKVResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.HashKVResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.HashKVResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.HashKVResponse, go!"Hash"] ↦{dq} c.hash ∗
      l.[etcdserverpb.HashKVResponse, go!"CompactRevision"] ↦{dq} c.compactRevision ∗
      l.[etcdserverpb.HashKVResponse, go!"HashRevision"] ↦{dq} c.hashRevision ∗
      l.[etcdserverpb.HashKVResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ hashKVRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1)) }}

end spec

end EtcdGrove
end Perennial
