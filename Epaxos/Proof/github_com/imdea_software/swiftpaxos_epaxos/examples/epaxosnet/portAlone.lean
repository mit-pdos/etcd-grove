/- Lean-first (no Rocq counterpart).

`epaxosnet.portAlone`'s proof: the loop over `as` (`l`), every address before the current one either
`w` or at another port (`port` on valid addresses: `portNat`, equal as `uint64`s exactly when equal).
-/
module

public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.portAlone
public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.port
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.AddrFacts

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

open epaxos_dist

set_option goose.wp.extras true

private theorem ret_eq (Φ : val → IProp GF) (b1 b2 : Bool) (h : b1 = b2) (P : IProp GF) :
    (P -∗ Φ #b2) ⊢ P -∗ Φ #b1 := by
  rw [h]

theorem portAlone.wp_proof (wp_port : port.spec (GF := GF) (hG := hG)) :
    portAlone.spec (GF := GF) (hG := hG) := by
  intro sl l dq w hok hw
  wp_start as Hsl
  ihave %Hla := ownSlice_len _ _ _ $$ Hsl
  wp_auto
  ihave HI : (∃ (k : Nat) (av : GoString),
      "i" ∷ i_ptr ↦ W64 k ∗ "a" ∷ a_ptr ↦ av ∗ "Hsl" ∷ sl ↦*{dq} l ∗
      "%Hk" ∷ ⌜k ≤ l.length ∧ ∀ a ∈ l.take k, a ≠ w → portNat a ≠ portNat w⌝ : IProp GF)
    $$ [i a Hsl]
  · iexists 0, _
    iframe
    ipureintro
    exact ⟨by omega, by simp⟩
  wp_for HI
  obtain ⟨Hk1, Hpre⟩ := Hk
  wp_if_destruct
  · have hk : k < l.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z sl.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨x, hx⟩ : ∃ x, l[k]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
    have hxok := hok x (List.mem_of_getElem? hx)
    wp_apply (wp_load_slice_index sl (sint.Z (W64 (k : Int))) l dq x h0) $$ [$Hsl] as Hsl
    · ipureintro; rw [hsk]; exact hx
    try wp_auto
    by_cases hxw : x = w
    · subst hxw
      rw [decide_eq_true rfl]
      wp_auto
      wp_for_post
      iframe
      iexists (k + 1), _
      have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
        rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
      rw [hwk]
      iframe
      ipureintro
      refine ⟨hk, fun a ha hne => ?_⟩
      rw [List.take_add_one, hx, Option.toList_some, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact Hpre a ha hne
      · exact absurd rfl hne
    · rw [decide_eq_false hxw]
      wp_auto
      wp_apply (wp_port x hxok)
      wp_apply (wp_port w hw)
      by_cases hp : portNat x = portNat w
      · rw [decide_eq_true ((W64_portNat_inj hxok hw).2 hp)]
        wp_auto
        wp_for_post
        iapply (ret_eq Φ false (decide (∀ a ∈ l, a ≠ w → portNat a ≠ portNat w))
          (decide_eq_false (fun h => h x (List.mem_of_getElem? hx) hxw hp)).symm (sl ↦*{dq} l)) $$ HΦ
        iexact Hsl
      · rw [decide_eq_false (fun e => hp ((W64_portNat_inj hxok hw).1 e))]
        wp_auto
        wp_for_post
        iframe
        iexists (k + 1), _
        have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
          rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
        rw [hwk]
        iframe
        ipureintro
        refine ⟨hk, fun a ha hne => ?_⟩
        rw [List.take_add_one, hx, Option.toList_some, List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact Hpre a ha hne
        · exact hp
  · have hkl : k = l.length := by word
    subst hkl
    rw [List.take_length] at Hpre
    try wp_auto
    iapply (ret_eq Φ true (decide (∀ a ∈ l, a ≠ w → portNat a ≠ portNat w))
      (decide_eq_true Hpre).symm (sl ↦*{dq} l)) $$ HΦ
    iexact Hsl

end proof

end github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

end Perennial
