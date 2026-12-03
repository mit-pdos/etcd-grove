/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/B/BootLem.lean (run gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).

Unit B3: small laws for `NewReplica`'s proof (the executor's start state).
-/
module

public import Gryff.Proof.gryff.B.Handler

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.unitB

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net proto
open model replica2
open Perennial.gryff.replica (XS stackOwn stackElems euOwn)

variable [GrN]

attribute [local instance] GooseGlobalGS.gooseInvGS

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext] [Perennial.gryff.GryffCfg]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [π : NetProtoGS] [sem : go.Semantics]

/-- The executor's own state at the empty search state (H-X-2): the search state's half, the
package's empty `stack` (`gryffGlobals`'), `ExecedUpTo` at `-1`. -/
theorem execPriv2_init (ρ : Repl2Names) (h : Loc) (euS : GoSlice) :
    ghostVar ρ.xs (1 : Qp).half xs0 ∗
      (∃ s : GoSlice, globalAddr src.gryff.stack ↦ s ∗ s ↦* ([] : List Loc) ∗
        ownSliceCap Loc s (DFrac.own 1) ∗ ⌜0 < sint.Z s.cap ∧ sint.Z s.cap < 2 ^ 60⌝) ∗
      h.[src.gryff.EPaxosRMWHandler, go!"ExecedUpTo"] ↦□ euS ∗ euOwn euS [] ⊢
    execPriv2 ρ h xs0 [] := by
  iintro ⟨Hx, ⟨%s, Hs, Hss, Hc, %Hcap⟩, #He, Heu⟩
  unfold execPriv2 stackOwn
  iframe Hx
  isplitl [Hs Hss Hc]
  · iexists s, []
    iframe
    isplitr
    · ipureintro; exact ⟨rfl, Hcap⟩
    unfold stackElems
    iapply BigSepL.bigSepL_nil.2; iempintro
  iexists euS
  iframe #
  rw [show xs0.1 = [] from rfl]
  iexact Heu

theorem list14 {α : Type _} (l : List α) (h : l.length = 14) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13, l = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] := by
  rcases l with _ | ⟨a0, l⟩
  · simp at h
  rcases l with _ | ⟨a1, l⟩
  · simp at h
  rcases l with _ | ⟨a2, l⟩
  · simp at h
  rcases l with _ | ⟨a3, l⟩
  · simp at h
  rcases l with _ | ⟨a4, l⟩
  · simp at h
  rcases l with _ | ⟨a5, l⟩
  · simp at h
  rcases l with _ | ⟨a6, l⟩
  · simp at h
  rcases l with _ | ⟨a7, l⟩
  · simp at h
  rcases l with _ | ⟨a8, l⟩
  · simp at h
  rcases l with _ | ⟨a9, l⟩
  · simp at h
  rcases l with _ | ⟨a10, l⟩
  · simp at h
  rcases l with _ | ⟨a11, l⟩
  · simp at h
  rcases l with _ | ⟨a12, l⟩
  · simp at h
  rcases l with _ | ⟨a13, l⟩
  · simp at h
  rcases l with _ | ⟨_, l⟩
  · exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, rfl⟩
  · simp at h

/-- Replica id `i`'s receive cursors at its start (`idSlotRes`'), as `connectRes` holds them. -/
theorem rxCur_split (γ : ProtoNames) (i : Fin nR) :
    ([∗list] q ∈ List.finRange nR, rxCurTok (GF := GF) γ q i 0) ⊢
      ([∗list] q ∈ peers i, rxCurTok γ q i 0) ∗ rxCurTok γ i i 0 := by
  have hp : (List.finRange nR).Perm (i :: peers i) := by
    have h := List.perm_cons_erase (List.mem_finRange i)
    rw [(List.nodup_finRange nR).erase_eq_filter] at h
    refine h.trans (List.Perm.cons _ (List.Perm.of_eq ?_))
    unfold peers; congr 1
  iintro H
  ihave H := (BigSepL.bigSepL_perm hp).1 $$ H
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hi, Hp⟩
  iframe

/-- Replica id `i`'s prediction, from all three's. -/
theorem predsSet_at (γ : ProtoNames) (i : Fin nR) :
    predsSet (GF := GF) γ ⊢ ∃ ws, predIdIs γ i.val ws := by
  unfold predsSet
  iintro ⟨%ws, H⟩
  iexists ws i
  iapply preds_get (GF := GF) γ ws i $$ H

/-- `ppoVal` on small ids, for each replica count. -/
theorem ppoVal_small : ∀ n : Nat, n < 4 → 2 ≤ n → ∀ i : Nat, i < n → ∀ m : Nat, m < n →
    netN.ppoVal (W64 (i : Int)) (W64 (n : Int)) m = W32 (((i : Int) + 1 + (m : Int)) % (n : Int)) := by
  decide

/-- `PreferredPeerOrder`'s entries for replica id `id < N` (N-9's list). -/
theorem ppo_list (id : w64) (hid : uint.nat id < nR) (ps : List w32) (hlen : ps.length = nR)
    (hv : ∀ m : Nat, m < nR → ps[m]? = some (netN.ppoVal id (W64 nR) m)) :
    ps = replica2.ppoList ⟨uint.nat id, hid⟩ := by
  apply List.ext_getElem?
  intro m
  by_cases hm : m < nR
  · rw [hv m hm, replica2.ppoList, List.getElem?_map, List.getElem?_range hm, Option.map_some]
    congr 1
    have hidw : id = W64 ((uint.nat id : Nat) : Int) := by
      apply BitVec.eq_of_toNat_eq; simp [uint.nat]
    have e := ppoVal_small nR (by have := nR_le_three; omega) nR_two_le _ hid m hm
    rw [← hidw] at e
    exact e
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

theorem xs0_facts : xs0.1 = [] ∧ ∀ u, xs0.numF u = 0 := by
  refine ⟨rfl, fun u => ?_⟩
  unfold XS.numF xs0
  simp

end

end Perennial.gryff.unitB
