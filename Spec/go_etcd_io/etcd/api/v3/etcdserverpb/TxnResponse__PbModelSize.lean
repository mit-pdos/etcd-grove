/-
`(*etcdserverpb.TxnResponse).PbModelSize(cached)` (#37 S4.3 batch E): the size, from its elements'
`PbModelSize(cached)`; mutually recursive with `ResponseOp.PbModelSize` (proved together,
`ResponseOp__PbModelSize.lean`, by induction on the size). `spec` and `specOwned` as `ResponseOp`'s
(`ResponseOp__PbModelSize.lean`'s header), the elements' witnesses `txnRespSubFresh`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseOwn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseLent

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

/-- **On a reply whose header is lent** (`txnRespLent`; #81 s8r2, W-b, coordinator-E #81 7430111726):
the uncached call (`proto.Size`'s) returns the size when it fits an `int`, the reply given back. It stores
the caches without setting their flags (the header is not frozen); the elements are frozen, walked by
`ResponseOp.PbModelSize.spec`. -/
abbrev TxnResponse.PbModelSize.specHdrLent : Prop :=
  ∀ (l : Loc) (t : TxnRespC) (dqI dqR : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ txnRespLent (GF := GF) l dqI dqR t }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnResponse.ty @!! go!"PbModelSize"))
      (Val #false))
  {{ (n : w64), RET #n; ⌜txnRespSize t < 2 ^ 63 → sint.Z n = txnRespSize t⌝ ∗ txnRespLent l dqI dqR t }}

end spec

end EtcdGrove
end Perennial
