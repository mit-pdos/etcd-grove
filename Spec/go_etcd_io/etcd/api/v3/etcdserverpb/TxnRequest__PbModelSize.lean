/-
`(*etcdserverpb.TxnRequest).PbModelSize(cached)` (#37 S4.3 batch E): the size, from its elements'
`PbModelSize(cached)`; mutually recursive with `RequestOp.PbModelSize` (proved together,
`RequestOp__PbModelSize.lean`, by induction on the size). `spec` and `specOwned` as `RequestOp`'s
(`RequestOp__PbModelSize.lean`'s header), the elements' witnesses `txnReqSubFresh`. Lean-first.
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
abbrev TxnRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (t : TxnReqC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ txnReqRoC (GF := GF) l t ∗
      (if fr then txnReqFresh l t else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜txnReqSize t < 2 ^ 63 → sint.Z n = txnReqSize t⌝ ∗
      (⌜cached = false ∧ txnReqSize t < 2 ^ 63⌝ -∗ txnReqFresh l t) }}

/-- See the file header. -/
abbrev TxnRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (t : TxnReqC) (sc : w32) (s1 s2 s3 : GoSlice) (ps1 ps2 ps3 : List Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ txnReqOwnP (GF := GF) l t sc s1 s2 s3 ps1 ps2 ps3 ∗
      (if cached then ⌜sc = cacheStore (txnReqSize t)⌝ ∗ txnReqSubFresh ps1 ps2 ps3 t else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, txnReqOwnP l t sc' s1 s2 s3 ps1 ps2 ps3 ∗
      ⌜txnReqSize t < 2 ^ 63 → sint.Z n = txnReqSize t ∧ sc' = cacheStore (txnReqSize t)⌝ ∗
      (⌜txnReqSize t < 2 ^ 63⌝ -∗ txnReqSubFresh ps1 ps2 ps3 t) }}

end spec

end EtcdGrove
end Perennial
