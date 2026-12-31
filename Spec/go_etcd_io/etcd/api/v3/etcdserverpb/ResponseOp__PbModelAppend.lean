/-
`(*etcdserverpb.ResponseOp).PbModelAppend(b, cached)` (#37 S4.3 batch E): `respOpEnc c` appended, over its
fields at any fraction (frozen or owned) and its frozen member (under the member's witness when cached);
mutually recursive with `TxnResponse.PbModelAppend` (proved together, `ResponseOp__PbModelAppend.lean`, by
induction on the size). Lean-first.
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
abbrev ResponseOp.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (iv : GoInterface) (us : GoSlice) (c : RespOpC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → bs.length + respOpSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.ResponseOp, go!"Response"] ↦{dq} iv ∗ respOpURo iv c.resp ∗
      (if cached then respOpUFresh iv c.resp else True) ∗
      l.[etcdserverpb.ResponseOp, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.ResponseOp.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.ResponseOp, go!"Response"] ↦{dq} iv ∗
      l.[etcdserverpb.ResponseOp, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ respOpEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- **At every size, on size caches just written** (`respOpUFresh`, `true` only under it; the freshness form of `PbExactOk`): if
`nil` comes back, the encoding was appended. A sub-message's length prefix is compared with what follows it, so a wrapped
size is an error. -/
abbrev ResponseOp.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (iv : GoInterface) (us : GoSlice) (c : RespOpC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.ResponseOp, go!"Response"] ↦{dq} iv ∗ respOpURo iv c.resp ∗
      (if cached then respOpUFresh iv c.resp else True) ∗
      l.[etcdserverpb.ResponseOp, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.ResponseOp.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.ResponseOp, go!"Response"] ↦{dq} iv ∗
      l.[etcdserverpb.ResponseOp, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ respOpEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1)) }}

end spec

end EtcdGrove
end Perennial
