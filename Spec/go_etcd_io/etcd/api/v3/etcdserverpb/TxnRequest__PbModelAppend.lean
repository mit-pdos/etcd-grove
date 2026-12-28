/-
`(*etcdserverpb.TxnRequest).PbModelAppend(b, cached)` (#37 S4.3 batch E): `txnReqEnc t` appended, over its
fields at any fraction (frozen or owned) and its frozen elements (under their witnesses when cached); mutually
recursive with `RequestOp.PbModelAppend` (proved together, `RequestOp__PbModelAppend.lean`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestOwn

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
abbrev TxnRequest.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq d1 d2 d3 du : DFrac) (s1 s2 s3 : GoSlice) (ps1 ps2 ps3 : List Loc) (us : GoSlice)
    (t : TxnReqC) (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → bs.length + txnReqSize t < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.TxnRequest, go!"Compare"] ↦{dq} s1 ∗ s1 ↦*{d1} ps1 ∗
      l.[etcdserverpb.TxnRequest, go!"Success"] ↦{dq} s2 ∗ s2 ↦*{d2} ps2 ∗
      l.[etcdserverpb.TxnRequest, go!"Failure"] ↦{dq} s3 ∗ s3 ↦*{d3} ps3 ∗
      ([∗list] q;e ∈ ps1;t.compare, cmpRoC q e) ∗ reqOpsRoC ps2 t.success ∗ reqOpsRoC ps3 t.failure ∗
      (if cached then txnReqSubFresh ps1 ps2 ps3 t else True) ∗
      l.[etcdserverpb.TxnRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} t.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.TxnRequest, go!"Compare"] ↦{dq} s1 ∗ s1 ↦*{d1} ps1 ∗
      l.[etcdserverpb.TxnRequest, go!"Success"] ↦{dq} s2 ∗ s2 ↦*{d2} ps2 ∗
      l.[etcdserverpb.TxnRequest, go!"Failure"] ↦{dq} s3 ∗ s3 ↦*{d3} ps3 ∗
      l.[etcdserverpb.TxnRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} t.uf ∗
      b' ↦* (bs ++ txnReqEnc t) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- **At every size, on size caches just written** (`txnReqSubFresh`, `true` only under it; the freshness form of `PbExactOk`): if
`nil` comes back, the encoding was appended. A sub-message's length prefix is compared with what follows it, so a wrapped
size is an error. -/
abbrev TxnRequest.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq d1 d2 d3 du : DFrac) (s1 s2 s3 : GoSlice) (ps1 ps2 ps3 : List Loc) (us : GoSlice)
    (t : TxnReqC) (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.TxnRequest, go!"Compare"] ↦{dq} s1 ∗ s1 ↦*{d1} ps1 ∗
      l.[etcdserverpb.TxnRequest, go!"Success"] ↦{dq} s2 ∗ s2 ↦*{d2} ps2 ∗
      l.[etcdserverpb.TxnRequest, go!"Failure"] ↦{dq} s3 ∗ s3 ↦*{d3} ps3 ∗
      ([∗list] q;e ∈ ps1;t.compare, cmpRoC q e) ∗ reqOpsRoC ps2 t.success ∗ reqOpsRoC ps3 t.failure ∗
      (if cached then txnReqSubFresh ps1 ps2 ps3 t else True) ∗
      l.[etcdserverpb.TxnRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} t.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.TxnRequest, go!"Compare"] ↦{dq} s1 ∗ s1 ↦*{d1} ps1 ∗
      l.[etcdserverpb.TxnRequest, go!"Success"] ↦{dq} s2 ∗ s2 ↦*{d2} ps2 ∗
      l.[etcdserverpb.TxnRequest, go!"Failure"] ↦{dq} s3 ∗ s3 ↦*{d3} ps3 ∗
      l.[etcdserverpb.TxnRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} t.uf ∗
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ txnReqEnc t) ∗ ownSliceCap w8 b' (DFrac.own 1)) }}

end spec

end EtcdGrove
end Perennial
