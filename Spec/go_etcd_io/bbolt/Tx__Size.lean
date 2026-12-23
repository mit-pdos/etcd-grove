/-
`Tx.Size` (bbolt): its spec in bbolt's API (the frozen spec of 2026-11-03; the vocabulary in
`Spec/go_etcd_io/bbolt/Api.lean`, the decisions in `notes/bbolt-spec-decisions.md`). Proof in
`Proof/go_etcd_io/bbolt/Tx__Size.lean`.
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

/-- `tx.Size()`: the database's size as the transaction sees it; (session S4) for a read
transaction, a size of the database file bbolt maps (at most `maxMapSize`, so below `2 ^ 62`: what
the backend's `snapshot.Size` promises). -/
abbrev Tx.Size.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc) (γ : BoltName) (q : Qp) (T : TxView),
  {{ boltTx (GF := GF) tx γ q T }}
    (App (Val (tx @!! go.GoType.PointerType Tx.ty @!! go!"Size")) (Val #()))
  {{ (n : w64), RET #n; boltTx tx γ q T ∗ ⌜T.rw = false → 0 ≤ sint.Z n ∧ sint.Z n < 2 ^ 62⌝ }}

/-- Keep the metadata share used to measure the transaction until the two readers meet.
The continuation restores the caller's transaction share. This lets a concurrent `Size` and
`WriteTo` compare their measurements even when neither call precedes the other. -/
@[no_expose] def Tx.Size.specExact.measured (tx : Loc) (size : Nat) (P : IProp GF) : IProp GF :=
  iprop(∃ (m : Loc) (mv : internal.common.Meta) (dq : DFrac),
    tx.[Tx, go!"meta"] ↦{dq} m ∗ m ↦{dq} mv ∗ ⌜size = mv.pgid'.toNat * 4096⌝ ∗
      (tx.[Tx, go!"meta"] ↦{dq} m -∗ m ↦{dq} mv -∗ P))

theorem Tx.Size.specExact.measured.release (tx : Loc) (size : Nat) (P : IProp GF) :
    Tx.Size.specExact.measured tx size P ⊢ P := by
  unfold Tx.Size.specExact.measured
  iintro ⟨%m, %mv, %dq, Hm, Hmv, -, Hcl⟩
  iapply Hcl $$ Hm Hmv

/-- Two reservations on the same transaction agree. Give one to each goroutine. -/
theorem Tx.Size.specExact.measured.agree_keep (tx : Loc) (s t : Nat) (P Q : IProp GF) :
    Tx.Size.specExact.measured tx s P ∗ Tx.Size.specExact.measured tx t Q ⊢
      Tx.Size.specExact.measured tx s P ∗ Tx.Size.specExact.measured tx t Q ∗ ⌜s = t⌝ := by
  unfold Tx.Size.specExact.measured
  iintro ⟨⟨%m, %mv, %dq, Hm, Hmv, %hs, Hcl⟩, ⟨%m', %mv', %dq', Hm', Hmv', %ht, Hcl'⟩⟩
  icombine Hm Hm' gives %hm
  have he : m = m' := by first | exact hm.2 | exact hm
  subst m'
  icombine Hmv Hmv' gives %hv
  have he : mv = mv' := by first | exact hv.2 | exact hv
  subst mv'
  isplitl [Hm Hmv Hcl]
  · iexists m, mv, dq; iframe Hm Hmv Hcl %hs
  isplitl [Hm' Hmv' Hcl']
  · iexists m, mv, dq'; iframe Hm' Hmv' Hcl' %ht
  ipureintro; exact hs.trans ht.symm

theorem Tx.Size.specExact.measured.agree (tx : Loc) (s t : Nat) (P Q : IProp GF) :
    Tx.Size.specExact.measured tx s P ∗ Tx.Size.specExact.measured tx t Q ⊢ P ∗ Q ∗ ⌜s = t⌝ := by
  iintro H
  icases Tx.Size.specExact.measured.agree_keep tx s t P Q $$ H with ⟨Hs, Ht, %heq⟩
  isplitl [Hs]
  · iapply Tx.Size.specExact.measured.release tx s P $$ Hs
  isplitl [Ht]
  · iapply Tx.Size.specExact.measured.release tx t Q $$ Ht
  ipureintro; exact heq

/-- The exact measurement for a read-only transaction. -/
abbrev Tx.Size.specExact : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc) (γ : BoltName) (q : Qp) (D : Data),
  {{ boltTx (GF := GF) tx γ q (TxView.ro D) }}
    (App (Val (tx @!! go.GoType.PointerType Tx.ty @!! go!"Size")) (Val #()))
  {{ (n : w64), RET #n; Tx.Size.specExact.measured tx n.toNat (boltTx tx γ q (TxView.ro D)) ∗
    ⌜0 ≤ sint.Z n ∧ sint.Z n < 2 ^ 62⌝ }}

end spec

end bbolt
end EtcdGrove
end Perennial
