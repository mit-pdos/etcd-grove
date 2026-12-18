/-
`Tx.Rollback` (bbolt): its spec in bbolt's API (the frozen spec of 2026-11-03; the vocabulary in
`Spec/go_etcd_io/bbolt/Api.lean`, the decisions in `notes/bbolt-spec-decisions.md`). Proof:
`Proof/go_etcd_io/bbolt/Tx__Rollback.lean` (unfinished until bbolt's invariants are designed).
-/
module

public import Spec.go_etcd_io.bbolt.Api

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
/- Every bbolt spec is stated over OsFs's semantics (round 11, D22: the default `osFs_semantics`,
whose `pwrite` within one aligned OS page is all-or-nothing): the binder `∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]` at
the head of each triple (a section variable is dropped from a definition that does not use it),
and in the signature of each vocabulary predicate, so that every statement carries it (checked
with `#check`). -/
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- `tx.Rollback()` of a live transaction (all of it): closed, nothing committed; a read
transaction gives back the caller's `levelTok γ.lvl`, a writer its share of the writer right, unsynced (`txWr`,
`boltWr γ q false`, R4-A). (2026-12-17, `c = true`) Of a writer already closed by its `Commit` (`txClosed`):
it returns an error (`ErrTxClosed`) and changes nothing. (2026-12-18, `rb = true`) Of a rollback-only
writer (`boltTxRb`: its loans given back, `putLoan_rb`): as a writer's. -/
abbrev Tx.Rollback.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc) (γ : BoltName) (T : TxView) (c rb : Bool),
  {{ if c then txClosed (GF := GF) tx
     else if rb then boltTxRb (GF := GF) tx γ T else boltTx (GF := GF) tx γ 1 T }}
    (App (Val (tx @!! go.GoType.PointerType Tx.ty @!! go!"Rollback")) (Val #()))
  {{ (err : GoInterface), RET #err;
      if c then txClosed tx
      else iprop(⌜err = GoInterface.nil⌝ ∗ txDone tx ∗
        (if T.rw then iprop(∃ q, txWr tx γ q ∗ boltWr γ q false) else levelTok γ.lvl)) }}

end spec

end bbolt
end EtcdGrove
end Perennial
