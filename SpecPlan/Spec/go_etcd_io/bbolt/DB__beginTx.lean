/-
`db.beginTx()` (`db.go`): `Begin(false)`.
(internal; mirrors the code. Round 1, review C8: a proved function of the old tree.)

**Proof sketch (the freelist, integration I7).** Under `metalock`, if the freelist is published
(not `nil`: only `Open`'s own `freepages` runs before), 4d's `AddReadonlyTXID(meta.Txid())`:
`flReaders fl (R ++ [txid])`, with `txid` the current committed txid (`≥ 1`, `< 2 ^ 63`: keeps
`readersOk`). `removeTx` (`Tx.close`) removes it.
-/
module

public import SpecPlan.Spec.go_etcd_io.bbolt.Internal

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Bbolt

open Iris Iris.BI go_etcd_io.bbolt

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- (internal) as `DB.Begin.spec` (read). -/
def DB.beginTx.spec : Prop :=
  ∀ [HasExt osFsExt] (db : Loc) (γ : BoltName) (ns : Bool) (Q : BoltSt → IProp GF),
  {{ isBolt (GF := GF) db γ ns ∗ levelTok γ.lvl ∗ AU <{ ∃∃ (q : Qp) (σ : BoltSt), boltState γ q σ }> @ ⊤ \ ↑γ.ns, ∅ <{ boltState γ q σ, COMM Q σ }> }}
    (App (Val (db @!! go.GoType.PointerType DB.ty @!! go!"beginTx")) (Val #()))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err); (⌜err = GoInterface.nil⌝ ∗ txDB tx db ∗ txLive tx 1 ∗ ∃ σ : BoltSt, boltTx tx γ 1 (TxView.ro σ.data false ns) ∗ Q σ) ∨ (⌜err ≠ GoInterface.nil⌝ ∗ levelTok γ.lvl ∗ AU <{ ∃∃ (q : Qp) (σ : BoltSt), boltState γ q σ }> @ ⊤ \ ↑γ.ns, ∅ <{ boltState γ q σ, COMM Q σ }>) }}

end spec

end Bbolt
end EtcdGrove
end Perennial
