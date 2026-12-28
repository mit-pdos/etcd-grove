/-
Two contracts for `(*etcdserverpb.SnapshotResponse).PbModelAppend(b, cached)`.
The bounded contract guarantees success with a fresh cache, valid UTF-8 and
space for the encoded message. The exact contract characterizes successful
results at all sizes, even when the caller lacks cache freshness.
Both contracts work with fractional field ownership and a frozen header.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSnapshotResponse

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
abbrev SnapshotResponse.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (ph : Loc) (db : DFrac) (bl : GoSlice) (us : GoSlice)
    (c : SnapshotRespC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → models_lab.pbcodec.utf8Valid c.version = true → bs.length + snapshotRespSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.SnapshotResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.SnapshotResponse, go!"RemainingBytes"] ↦{dq} c.remainingBytes ∗
      l.[etcdserverpb.SnapshotResponse, go!"Blob"] ↦{dq} bl ∗ bl ↦*{db} c.blob ∗
      l.[etcdserverpb.SnapshotResponse, go!"Version"] ↦{dq} c.version ∗
      optHdr ph c.header ∗ (if cached then snapshotRespSubFresh ph c else True) ∗
      l.[etcdserverpb.SnapshotResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.SnapshotResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.SnapshotResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.SnapshotResponse, go!"RemainingBytes"] ↦{dq} c.remainingBytes ∗
      l.[etcdserverpb.SnapshotResponse, go!"Blob"] ↦{dq} bl ∗ bl ↦*{db} c.blob ∗
      l.[etcdserverpb.SnapshotResponse, go!"Version"] ↦{dq} c.version ∗
      l.[etcdserverpb.SnapshotResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ snapshotRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- Regardless of cached sizes, a successful append writes exactly this message and
requires a valid UTF-8 version. An error still gives the fields back. -/
abbrev SnapshotResponse.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (ph : Loc) (db : DFrac) (bl : GoSlice) (us : GoSlice)
    (c : SnapshotRespC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.SnapshotResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.SnapshotResponse, go!"RemainingBytes"] ↦{dq} c.remainingBytes ∗
      l.[etcdserverpb.SnapshotResponse, go!"Blob"] ↦{dq} bl ∗ bl ↦*{db} c.blob ∗
      l.[etcdserverpb.SnapshotResponse, go!"Version"] ↦{dq} c.version ∗
      optHdr ph c.header ∗
      l.[etcdserverpb.SnapshotResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.SnapshotResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.SnapshotResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.SnapshotResponse, go!"RemainingBytes"] ↦{dq} c.remainingBytes ∗
      l.[etcdserverpb.SnapshotResponse, go!"Blob"] ↦{dq} bl ∗ bl ↦*{db} c.blob ∗
      l.[etcdserverpb.SnapshotResponse, go!"Version"] ↦{dq} c.version ∗
      l.[etcdserverpb.SnapshotResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ snapshotRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
        ⌜models_lab.pbcodec.utf8Valid c.version = true⌝) }}

end spec

end EtcdGrove
end Perennial
