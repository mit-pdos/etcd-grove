/-
Lean-first (no Rocq counterpart). #68 H1 (2026-11-29): the proof of `TermAt`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.TermAt
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws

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

theorem TermAt.wp_proof : TermAt.spec (GF := GF) (hG := hG) := by
  intro sl l k
  wp_start as #Hl
  iunfold logRO at Hl
  icases Hl with ⟨%es, #Hes, %HR⟩
  ihave %Hel := ownSlice_len $$ Hes
  have Hll := HR.length_eq
  have hlz : sint.Z sl.len = (l.length : Int) := by rw [← Hll, Hel.1]; word
  have h0 : sint.Z (W64 0) = 0 := rfl
  wp_auto
  wp_if_destruct
  · try wp_auto
    wp_if_destruct
    · try wp_auto
      have hk : sint.Z (k - W64 1) = sint.Z k - 1 := by word
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (k - W64 1) ∧
        sint.Z (k - W64 1) < sint.Z sl.len from by rw [hk]; constructor <;> omega))]
      have hkl : (sint.Z (k - W64 1)).toNat < es.length := by rw [hk, Hll]; omega
      have He : es[(sint.Z (k - W64 1)).toNat]? = some es[(sint.Z (k - W64 1)).toNat] :=
        List.getElem?_eq_getElem hkl
      have Hx := forall₂_getElem HR _ hkl (by rw [← Hll]; exact hkl)
      icases ownSlice_elem_acc _ _ sl _ es (by rw [hk]; omega) He $$ Hes with ⟨He', -⟩
      icases typedPointsto_split _ _ _ $$ He' with Hef
      simp only [TypedPointsto.typedPointstoDef]
      iNamed Hef
      wp_auto
      iapply HΦ
      ipureintro
      rw [Hx.1]
      unfold termAt
      rw [ite_eq_left (by omega), show (sint.Z k - 1).toNat = (sint.Z (k - W64 1)).toNat by rw [hk],
        List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [← Hll]; exact hkl)]
      rfl
    · try wp_auto
      iapply HΦ; ipureintro
      unfold termAt; rw [ite_eq_right (by omega)]; exact h0
  · try wp_auto
    iapply HΦ; ipureintro
    unfold termAt; rw [ite_eq_right (by omega)]; exact h0

end proof

end HraftCheck
end EtcdGrove
end Perennial
