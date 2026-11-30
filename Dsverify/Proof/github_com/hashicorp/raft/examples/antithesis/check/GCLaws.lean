/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): the GC part's shared laws (the proofs of `GC`, `Garbage`, ...).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

theorem gcl_strsNil : ⊢ strsRO (GF := GF) slice.nil [] := by
  iunfold strsRO; iapply ownSlice_nil

theorem gcl_factsNil : ⊢ factsRO (GF := GF) slice.nil [] := by
  iunfold factsRO; iexists []; isplit
  · iapply ownSlice_nil
  iapply BigSepL2.bigSepL2_nil.2; iempintro

theorem gcl_intsNil : ⊢ intsRO (GF := GF) slice.nil [] := by
  iunfold intsRO; iexists []; isplit
  · iapply ownSlice_nil
  ipureintro; rfl

theorem gcl_intsHas_mem (ws : List w64) (w : w64) :
    intsHas (ws.map sint.Z) (sint.Z w) = decide (w ∈ ws) := by
  have hinj : ∀ a b : w64, sint.Z a = sint.Z b → a = b := fun a b h => BitVec.toInt_inj.mp h
  unfold intsHas
  by_cases h : w ∈ ws
  · rw [decide_eq_true h, List.any_eq_true]; exact ⟨sint.Z w, List.mem_map.2 ⟨w, h, rfl⟩, by simp⟩
  · rw [decide_eq_false h, Bool.eq_false_iff, ne_eq, List.any_eq_true]
    rintro ⟨z, hz, hzw⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    exact h (hinj _ _ (by simpa using hzw) ▸ hy)

theorem gcl_staleLed_eq (s : State) :
    s.staleLed = (s.ledLog.filter (fun p => s.over p.1)).map Prod.fst := by
  unfold State.staleLed
  induction s.ledLog with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    by_cases h : s.over q.1 <;> simp [h, ih]

end proof

end HraftCheck
end EtcdGrove
end Perennial
