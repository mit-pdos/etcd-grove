/-
Lean-first (no Rocq counterpart).

The proof of `runClient`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.runClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.ClientSteps

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lintest

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.anishathalye.porcupine

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.lintest.Assumptions]

theorem runClient.wp_proof : runClient.spec (GF := GF) (hG := hG) :=
    fun σ F inOk libState clockVal Eapp Eclk n γ apply gen clock id ops lr HEapp HEclk Hid Hidn => by
  wp_start as ⟨#Happly, #Hgen, #Hclock, #Hinv, Htok, Htt⟩
  wp_auto
  ihave Hnil := ownSlice_nil (V := Operation) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := Operation) (GF := GF)
  ihave HI : (∃ (i : w64) (hsl : GoSlice) (hc : List Operation) (Lc : List ((OpV × F.D) × w64))
      (lr' : w64),
      "i" ∷ i_ptr ↦ i ∗ "history" ∷ history_ptr ↦ hsl ∗ "Hh" ∷ hsl ↦* hc ∗
      "Hcap" ∷ ownSliceCap Operation hsl (DFrac.own 1) ∗
      "Htok" ∷ clientTok γ (sint.nat id) (Lc.map inlRec, lr') ∗ "Htt" ∷ threadTok ∗
      "%Hok" ∷ ⌜ClientOk id hc (Lc.map prjRec)⌝ ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ (Lc.length : Int) = sint.Z i ∧
        (sint.Z i = 0 ∨ sint.Z i ≤ sint.Z ops)⌝ ∗
      "#Hio" ∷ decsOk F (Lc.map Prod.fst) : IProp GF) $$ [i history Hnil Hcap Htok Htt]
  · iexists W64 0, slice.nil, [], [], lr
    rw [show (([] : List ((OpV × F.D) × w64)).map inlRec) = [] from rfl]
    iframe
    unfold named decsOk
    isplitr
    · iexact Hnil
    isplitr
    · iexact Hcap
    isplitr
    · ipureintro; exact ⟨rfl, fun j o p h => by simp at h⟩
    isplitr
    · ipureintro; simp
    rw [List.map_nil]
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
    iempintro
  wp_for HI
  wp_if_destruct
  · iunfold genSpecB at Hgen
    wp_apply (lc := 1) Hgen as %input #Hin
    · ipureintro; exact ⟨Hid, Hidn⟩
    wp_apply (lc := 2) wp_clock_readP F libState clockVal Eclk n γ clock (sint.nat id)
      (Lc.map inlRec, lr')
      HEclk $$ [$Hclock $Hinv $Hlc1 $Htok] as %call ⟨Htok, %Hcall⟩
    wp_apply (lc := 1) wp_apply_commit F inOk libState clockVal Eapp n γ apply (sint.nat id)
      (Lc.map inlRec, call) input HEapp $$ [$Happly $Hin $Htt $Hinv $Hlc1 $Hlc2 $Htok]
      as %output %d %τ ⟨Htok, %Hτ, #Hioo, Htt⟩
    ihave Htok : clientTok γ (sint.nat id)
        ((Lc ++ [(((input, output), d), τ)]).map inlRec, call) $$ [Htok]
    · have h : ((Lc ++ [(((input, output), d), τ)]).map inlRec, call) =
          ((Lc.map inlRec, call).1 ++ [(((input, output), .inl d), τ)], (Lc.map inlRec, call).2) := by
        simp [inlRec]
      rw [h]
      iexact Htok
    wp_apply wp_clock_readP F libState clockVal Eclk n γ clock (sint.nat id)
      ((Lc ++ [(((input, output), d), τ)]).map inlRec, call) HEclk
      $$ [$Hclock $Hinv $Hlc1 $Htok] as %ret ⟨Htok, %Hret⟩
    wp_apply wp_slice_literal (V := Operation)
      [Operation.mk id input call output ret GoInterface.nil ()]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hh $Hcap $Hsl2] as %hsl' ⟨Hh, Hcap, -⟩
    wp_for_post
    have Hlt : sint.Z i < sint.Z ops := by simpa using Hif
    iframe
    iexists (i + W64 1), hsl', _, Lc ++ [(((input, output), d), τ)], ret
    iframe
    have Hi1 : sint.Z (i + W64 1) = sint.Z i + 1 := by word
    unfold named
    isplitr
    · ipureintro
      rw [List.map_append, List.map_singleton]
      exact Hok.snoc input output call τ ret Hτ (Hret.1 (inlRec (((input, output), d), τ))
        (List.mem_map_of_mem (List.mem_append_right _ (List.mem_singleton_self _))))
    isplitr
    · ipureintro
      simp only [List.length_append, List.length_singleton, Hi1]
      omega
    unfold decsOk
    rw [List.map_append, List.map_singleton]
    iapply BigSepL.bigSepL_snoc.2
    iframe # ∗
  · have Hge : ¬ sint.Z i < sint.Z ops := by simpa using Hif
    iapply HΦ
    iexists hc, Lc, lr'
    iframe
    isplitr
    · ipureintro
      refine ⟨Hok, ?_⟩
      have hl := Hi.2.1
      have hi0 := Hi.1
      have hi2 := Hi.2.2
      word
    iframe #

end proof

end lintest
end EtcdGrove
end Perennial
