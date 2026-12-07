/-
Lean-first (no Rocq counterpart).

The proof of perclient's `runClient`: lintest's (`lintest/runClient.lean`), with client `id`'s
calls `apply(id, i)` committed by `wp_apply_commit_id` (`perclient/ClientSteps.lean`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.runClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.ClientSteps
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.ClientSteps
public import Proof.ReceiptTactics

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace perclient

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.anishathalye.porcupine lintest

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Assumptions]

theorem runClient.wp_proof : runClient.spec (GF := GF) (hG := hG) :=
    fun σ F inOk Q libState P clockVal Eapp Eclk n γ apply gen clock id ops lr clients HEapp HEclk Hid
      Hidc => by
  wp_start as ⟨#Happly, #Hgen, #Hclock, #Hinv, Htok, Hcalls, Htt⟩
  wp_auto
  ihave Hnil := ownSlice_nil (V := Operation) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := Operation) (GF := GF)
  imod receipt_zero (GF := GF) with Hr
  ihave HI : (∃ (i : w64) (hsl : GoSlice) (hc : List Operation) (Lc : List ((OpV × F.D) × w64))
      (lr' : w64),
      "i" ∷ i_ptr ↦ i ∗ "history" ∷ history_ptr ↦ hsl ∗ "Hh" ∷ hsl ↦* hc ∗
      "Hcap" ∷ ownSliceCap Operation hsl (DFrac.own 1) ∗
      "Htok" ∷ clientTok γ (sint.nat id) (Lc, lr') ∗ "Htt" ∷ applyTok ∗
      "Hcalls" ∷ calls (P (sint.nat id)) (sint.nat ops - sint.nat i) ∗
      "%Hok" ∷ ⌜ClientOk id hc (Lc.map prjRec)⌝ ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ (Lc.length : Int) = sint.Z i ∧
        (sint.Z i = 0 ∨ sint.Z i ≤ sint.Z ops)⌝ ∗
      "#Hio" ∷ decsOk F (Lc.map Prod.fst) ∗ "#Hins" ∷ ([∗list] o ∈ hc, □ inOk id o.Input') ∗
      "HQ" ∷ ([∗list] o ∈ hc, Q id o.Input' o.Output') ∗
      "Hr" ∷ ⧗ (sint.nat i) : IProp GF) $$ [i history Hnil Hcap Htok Htt Hcalls Hr]
  · iexists W64 0, slice.nil, [], [], lr
    rw [show sint.nat ops - sint.nat (W64 0) = sint.nat ops by
      rw [show sint.nat (W64 0) = 0 from rfl, Nat.sub_zero]]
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
    isplitr
    · rw [List.map_nil]
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
      iempintro
    isplitr
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
      iempintro
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
    iempintro
  wp_for HI
  wp_if_destruct
  · have Hlt : sint.Z i < sint.Z ops := by simpa [intoVal_eq_iff] using Hif
    rw [show sint.nat ops - sint.nat i = (sint.nat ops - sint.nat (i + W64 1)) + 1 by
      have := Hi.1; word, calls_succ]
    icases Hcalls with ⟨HP, Hcalls⟩
    iunfold genSpecId at Hgen
    wp_apply (lc := 1) Hgen as %input #Hin
    · ipureintro; exact Hid
    wp_apply (lc := 2) wp_clock_read (liftM F.M) libState clockVal Eclk n γ clock (sint.nat id) (Lc, lr')
      HEclk $$ [$Hclock $Hinv $Hlc1 $Htok] as %call ⟨Htok, %Hcall⟩
    wp_apply (lc := 1) wp_apply_commit_id F inOk Q libState P clockVal Eapp n γ apply clients id
      (sint.nat id) (Lc, call) input HEapp ⟨Hid, Hidc⟩ $$ [$Happly $Hin $Htt $HP $Hinv $Hlc1 $Hlc2 $Htok]
      as %output %d %τ ⟨Htok, %Hτ, #Hioo, HQo, Htt⟩
    wp_apply wp_clock_read (liftM F.M) libState clockVal Eclk n γ clock (sint.nat id)
      (Lc ++ [(((input, output), d), τ)], call) HEclk $$ [$Hclock $Hinv $Hlc1 $Htok]
      as %ret ⟨Htok, %Hret⟩
    wp_apply wp_slice_literal (V := Operation)
      [Operation.mk id input call output ret GoInterface.nil ()]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    wp_take_receipt as Hr1
    wp_apply wp_slice_append $$ [$Hh $Hcap $Hsl2] as %hsl' ⟨Hh, Hcap, -⟩
    wp_for_post
    have Hn1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
    ihave Hr : (⧗ (sint.nat (i + W64 1)) : IProp GF) $$ [Hr Hr1]
    · rw [Hn1]
      iapply (receipt_add (GF := GF) (sint.nat i) 1).2
      iframe
    iframe
    iexists (i + W64 1), hsl', _, Lc ++ [(((input, output), d), τ)], ret
    iframe
    have Hi1 : sint.Z (i + W64 1) = sint.Z i + 1 := by word
    unfold named
    isplitr
    · ipureintro
      rw [List.map_append, List.map_singleton]
      exact Hok.snoc input output call τ ret Hτ (Hret.1 (((input, output), d), τ) (by simp))
    isplitr
    · ipureintro
      simp only [List.length_append, List.length_singleton, Hi1]
      omega
    isplitr
    · unfold decsOk
      rw [List.map_append, List.map_singleton]
      iapply BigSepL.bigSepL_snoc.2
      iframe # ∗
    isplitr
    · iapply BigSepL.bigSepL_snoc.2
      iframe # ∗
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
    iempintro
  · have Hge : ¬ sint.Z i < sint.Z ops := by simpa [intoVal_eq_iff] using Hif
    have Hin : sint.nat i = sint.nat ops := by
      have hi0 := Hi.1
      have hi2 := Hi.2.2
      word
    ihave Hr : (⧗ (sint.nat ops) : IProp GF) $$ [Hr]
    · rw [← Hin]; iexact Hr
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

end perclient
end EtcdGrove
end Perennial
