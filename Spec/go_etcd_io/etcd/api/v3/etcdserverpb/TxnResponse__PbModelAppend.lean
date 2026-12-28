/-
`(*etcdserverpb.TxnResponse).PbModelAppend(b, cached)` (#37 S4.3 batch E): `txnRespEnc t` appended, over its
fields at any fraction (frozen or owned) and its frozen elements (under their witnesses when cached); mutually
recursive with `ResponseOp.PbModelAppend` (proved together, `ResponseOp__PbModelAppend.lean`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseOwn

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
abbrev TxnResponse.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq d3 du : DFrac) (ph : Loc) (s3 : GoSlice) (ps3 : List Loc) (us : GoSlice)
    (t : TxnRespC) (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → bs.length + txnRespSize t < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.TxnResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦{dq} t.succeeded ∗
      l.[etcdserverpb.TxnResponse, go!"Responses"] ↦{dq} s3 ∗ s3 ↦*{d3} ps3 ∗
      optHdr ph t.header ∗ respOpsRoC ps3 t.responses ∗
      (if cached then txnRespSubFresh ph ps3 t else True) ∗
      l.[etcdserverpb.TxnResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} t.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.TxnResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦{dq} t.succeeded ∗
      l.[etcdserverpb.TxnResponse, go!"Responses"] ↦{dq} s3 ∗ s3 ↦*{d3} ps3 ∗
      l.[etcdserverpb.TxnResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} t.uf ∗
      b' ↦* (bs ++ txnRespEnc t) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- **At every size, on size caches just written** (`txnRespSubFresh`, `true` only under it; the freshness form of `PbExactOk`): if
`nil` comes back, the encoding was appended. A sub-message's length prefix is compared with what follows it, so a wrapped
size is an error. -/
abbrev TxnResponse.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq d3 du : DFrac) (ph : Loc) (s3 : GoSlice) (ps3 : List Loc) (us : GoSlice)
    (t : TxnRespC) (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.TxnResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦{dq} t.succeeded ∗
      l.[etcdserverpb.TxnResponse, go!"Responses"] ↦{dq} s3 ∗ s3 ↦*{d3} ps3 ∗
      optHdr ph t.header ∗ respOpsRoC ps3 t.responses ∗
      (if cached then txnRespSubFresh ph ps3 t else True) ∗
      l.[etcdserverpb.TxnResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} t.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.TxnResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦{dq} t.succeeded ∗
      l.[etcdserverpb.TxnResponse, go!"Responses"] ↦{dq} s3 ∗ s3 ↦*{d3} ps3 ∗
      l.[etcdserverpb.TxnResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} t.uf ∗
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ txnRespEnc t) ∗ ownSliceCap w8 b' (DFrac.own 1)) }}

end spec

end EtcdGrove
end Perennial
