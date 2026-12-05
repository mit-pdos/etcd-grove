/-
(B4-R item 3, 2026-12-05) A resource framed through an atomic update's commit: how a WAL callee's caller that does
not need the generation's `notCrashed` meets the callee's `Nc` spec (`notCrashed -∗ AU <…> <…, COMM notCrashed ∗ Q>`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section auFrame
-- Over any logic with fancy updates, so that the update's instance is its caller's (a WAL lemma over a
-- `GooseGlobalGS`/`GooseLocalGS` pair, a proof over `HeapGS`).
variable {PROP : Type _} [BI PROP] [BIFUpdate PROP]

/-- An atomic update's postcondition weakened: Rocq Iris's `atomic_update_wand`, absent from the Lean port
(`notes/perennial-changes.md`, "Iris-Lean lacks `atomic_update_wand`"). A copy of raft's `aupd_wand_post`
(`Proof/go_etcd_io/raft/v3/TracedCap.lean`), which the WAL does not import; both go once Perennial has it. -/
theorem walAupd_wand_post {TA TB : Std.Tele} {Eo Ei : CoPset} {α : TA.Arg → PROP}
    {β Φ1 Φ2 : TA.Arg → TB.Arg → PROP} :
    iprop(atomic_update Eo Ei α β Φ1 ∗ (∀.. x, ∀.. y, Φ1 x y -∗ Φ2 x y)) ⊢ atomic_update Eo Ei α β Φ2 := by
  have h := aupd_intro (P := iprop(True))
    (Q := iprop(atomic_update Eo Ei α β Φ1 ∗ (∀.. x, ∀.. y, Φ1 x y -∗ Φ2 x y))) (α := α) (β := β)
    (Φ := Φ2) (Eo := Eo) (Ei := Ei) (by
      iintro ⟨-, ⟨HAU, HW⟩⟩
      ihave Hacc : atomic_acc Eo Ei α (atomic_update Eo Ei α β Φ1) β Φ1 $$ [HAU]
      · iapply aupd_aacc; iexact HAU
      iapply atomic_acc_wand $$ [HW] Hacc
      isplit
      · iintro HAU'; iframe
      · iexact HW)
  iintro H
  iapply h
  isplit
  · ipureintro; trivial
  · iexact H

/-- **A resource framed through an update's commit**: given `R`, an update gives it back at its commit. What a
caller that does not need the generation's `notCrashed` passes to a WAL callee's `Nc` spec, as raft's
`restartAu_nc`. -/
theorem au_frameComm {X : Type} (P P' Q : X → PROP) (R : PROP) (E : CoPset) :
    iprop(AU <{ ∃∃ x : X, P x }> @ E, ∅ <{ P' x, COMM Q x }>) ⊢
      iprop(R -∗ AU <{ ∃∃ x : X, P x }> @ E, ∅ <{ P' x, COMM R ∗ Q x }>) := by
  iintro HAU HR
  iapply walAupd_wand_post
  iframe HAU
  isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iintro %_ HQ
  iframe

end auFrame

end EtcdGrove
end Perennial
