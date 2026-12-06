/-
`Tx.Rollback_r` (bbolt, internal): the spec of a whole reader's `Rollback` (U0b of
`notes/bbolt-proof-plan.md`, a frozen cross-unit contract; session S6 moved it out of `Spec/`, one
spec per function there; B2 moved it out of its proof file into this defs module, so that `DB.View`'s
proof takes it without importing a proof, as `Commit/RollbackSpec.lean`). Proof:
`Proof/go_etcd_io/bbolt/Tx__Rollback_r.lean`; used by `freepages`, `Tx.Rollback`, `DB.View`.
-/
module

public import Proof.go_etcd_io.bbolt.Inv.Ctx
public import Proof.go_etcd_io.bbolt.Txn.RdInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- `tx.Rollback()` of a whole reader (internal, any pair source; design §4.2 "reader
`Tx.Rollback`/`Tx.close` over `rdTx`"): nil; the transaction is done, and its pair source given
back (`pairBack`: the `levelTok K.B.lvl` of a pool loan, or the spare pair), and its `db` field nil (B2). -/
abbrev Tx.Rollback_r.spec : Prop :=
  ∀ (K : BC) (tx : Loc) (src : PairSrc) (T : TxView) (v : View),
  {{ rdTxK (GF := GF) K tx src 1 T v }}
    (App (Val (tx @!! go.GoType.PointerType Tx.ty @!! go!"Rollback")) (Val #()))
  {{ (err : GoInterface), RET #err; ⌜err = interface.nil⌝ ∗ txDoneDef tx ∗ pairBack K src ∗
      tx.[Tx, go!"db"] ↦ (null : Loc) }}

end spec

end bbolt
end EtcdGrove
end Perennial
