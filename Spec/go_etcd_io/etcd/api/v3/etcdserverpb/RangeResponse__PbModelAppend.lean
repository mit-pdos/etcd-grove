/-
`(*etcdserverpb.RangeResponse).PbModelAppend(b, cached)` (#37 S4.3, by the S4.1 recipe): appends `rangeRespEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The result must fit an `int` (`bs.length + rangeRespSize c < 2^48`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponse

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
abbrev RangeResponse.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq ds du : DFrac) (ph : Loc) (ss : GoSlice) (ps : List Loc) (us : GoSlice) (c : RangeRespC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → bs.length + rangeRespSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.RangeResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.RangeResponse, go!"Kvs"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[etcdserverpb.RangeResponse, go!"More"] ↦{dq} c.more ∗
      l.[etcdserverpb.RangeResponse, go!"Count"] ↦{dq} c.count ∗
      optHdr ph c.header ∗ ([∗list] p;k ∈ ps;c.kvs, kvRoC p k) ∗
      (if cached then rangeRespSubFresh ph ps c else True) ∗
      l.[etcdserverpb.RangeResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.RangeResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.RangeResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.RangeResponse, go!"Kvs"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[etcdserverpb.RangeResponse, go!"More"] ↦{dq} c.more ∗
      l.[etcdserverpb.RangeResponse, go!"Count"] ↦{dq} c.count ∗
      l.[etcdserverpb.RangeResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ rangeRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- **At every size, whatever the size caches hold** (K-a2's repair, `PbExactOk`): if `nil` comes back, the encoding was
appended. A sub-message's length prefix is compared with what follows it, so a stale or wrapped size is an error. -/
abbrev RangeResponse.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq ds du : DFrac) (ph : Loc) (ss : GoSlice) (ps : List Loc) (us : GoSlice) (c : RangeRespC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.RangeResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.RangeResponse, go!"Kvs"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[etcdserverpb.RangeResponse, go!"More"] ↦{dq} c.more ∗
      l.[etcdserverpb.RangeResponse, go!"Count"] ↦{dq} c.count ∗
      optHdr ph c.header ∗ ([∗list] p;k ∈ ps;c.kvs, kvRoC p k) ∗
      l.[etcdserverpb.RangeResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.RangeResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.RangeResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.RangeResponse, go!"Kvs"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[etcdserverpb.RangeResponse, go!"More"] ↦{dq} c.more ∗
      l.[etcdserverpb.RangeResponse, go!"Count"] ↦{dq} c.count ∗
      l.[etcdserverpb.RangeResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ rangeRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1)) }}

end spec

end EtcdGrove
end Perennial
