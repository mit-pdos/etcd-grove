/-
`(*etcdserverpb.TxnResponse).PbModelSize(cached)` (#37 S4.3 batch E): the size, from its elements'
`PbModelSize(cached)`; mutually recursive with `ResponseOp.PbModelSize` (proved together,
`ResponseOp__PbModelSize.lean`, by induction on the size). `spec` and `specOwned` as `ResponseOp`'s
(`ResponseOp__PbModelSize.lean`'s header), the elements' witnesses `txnRespSubFresh`. Lean-first.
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
abbrev TxnResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (t : TxnRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ txnRespRoC (GF := GF) l t ∗
      (if fr then txnRespFresh l t else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜txnRespSize t < 2 ^ 63 → sint.Z n = txnRespSize t⌝ ∗
      (⌜cached = false ∧ txnRespSize t < 2 ^ 63⌝ -∗ txnRespFresh l t) }}

/-- See the file header. -/
abbrev TxnResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (t : TxnRespC) (sc : w32) (ph : Loc) (s3 : GoSlice) (ps3 : List Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ txnRespOwnP (GF := GF) l t sc ph s3 ps3 ∗
      (if cached then ⌜sc = cacheStore (txnRespSize t)⌝ ∗ txnRespSubFresh ph ps3 t else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, txnRespOwnP l t sc' ph s3 ps3 ∗
      ⌜txnRespSize t < 2 ^ 63 → sint.Z n = txnRespSize t ∧ sc' = cacheStore (txnRespSize t)⌝ ∗
      (⌜txnRespSize t < 2 ^ 63⌝ -∗ txnRespSubFresh ph ps3 t) }}

end spec

end EtcdGrove
end Perennial
