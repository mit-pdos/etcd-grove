/-
`(*etcdserverpb.RequestOp).PbModelAppend(b, cached)` (#37 S4.3 batch E): `reqOpEnc c` appended, over its
fields at any fraction (frozen or owned) and its frozen member (under the member's witness when cached);
mutually recursive with `TxnRequest.PbModelAppend` (proved together, `RequestOp__PbModelAppend.lean`, by
induction on the size). Lean-first.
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
abbrev RequestOp.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (iv : GoInterface) (us : GoSlice) (c : ReqOpC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → bs.length + reqOpSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.RequestOp, go!"Request"] ↦{dq} iv ∗ reqOpURo iv c.req ∗
      (if cached then reqOpUFresh iv c.req else True) ∗
      l.[etcdserverpb.RequestOp, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestOp.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.RequestOp, go!"Request"] ↦{dq} iv ∗
      l.[etcdserverpb.RequestOp, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ reqOpEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- **At every size, on size caches just written** (`reqOpUFresh`, `true` only under it; the freshness form of `PbExactOk`): if
`nil` comes back, the encoding was appended. A sub-message's length prefix is compared with what follows it, so a wrapped
size is an error. -/
abbrev RequestOp.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (iv : GoInterface) (us : GoSlice) (c : ReqOpC) (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.RequestOp, go!"Request"] ↦{dq} iv ∗ reqOpURo iv c.req ∗
      (if cached then reqOpUFresh iv c.req else True) ∗
      l.[etcdserverpb.RequestOp, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestOp.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.RequestOp, go!"Request"] ↦{dq} iv ∗
      l.[etcdserverpb.RequestOp, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ reqOpEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1)) }}

end spec

end EtcdGrove
end Perennial
