/-
Proof of `Spec/go_etcd_io/etcd/client/v3/reuseOrNewWithCallOptions.lean` (unit P3a). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.reuseOrNewWithCallOptions

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (statusErrOk statusErrOk_nil backoffOk errorStringSpec)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem reuseOrNewWithCallOptions.wp_proof :
    reuseOrNewWithCallOptions.spec (GF := GF) (hG := hG) := by
  intro o sl ros kp ms
  wp_start as ⟨#Hmx, #Hsl, #Hros⟩
  ihave %Hsll := ownSlice_len $$ Hsl
  ihave %Hlms := BigSepL2.bigSepL2_length $$ Hros
  wp_auto
  wp_if_destruct
  · iapply HΦ
    have Hnil : ros = [] := by
      apply List.eq_nil_of_length_eq_zero
      have h := Hsll.1
      rw [Hif] at h
      rw [h]; rfl
    iframe Hmx
    isplitr
    · first | itrivial | (ipureintro; simp)
    isplitr
    · iintro !> %_ %p Hp
      iexact Hp
    have Hmn : ms = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [← Hlms, Hnil]; rfl
    subst Hmn
    iintro !> %x %n' %Hf Hx
    simp only [foldMax, List.foldl_nil, Option.some.injEq] at Hf
    subst Hf
    iexact Hx
  iunfold retryOptsAt at Hmx
  icases Hmx with ⟨%ov, #Hov, #Hok⟩
  wp_auto
  ihave IH : iprop(∃ (n : w64) (fv : go_etcd_io.etcd.client.v3.retryOption)
      (cv : go_etcd_io.etcd.client.v3.options),
      "i" ∷ i_ptr ↦ n ∗ "f" ∷ f_ptr ↦ fv ∗ "cp" ∷ «$r0_ptr» ↦ cv ∗ "#Hcv" ∷ optionsOk cv ∗
      "%Hcp" ∷ ⌜kp = true → cv.retryPolicy' = ov.retryPolicy'⌝ ∗
      "%Hcm" ∷ ⌜∀ n', foldMax (ms.take (sint.nat n)) (some ov.max') = some n' → cv.max' = n'⌝ ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ (ros.length : Int)⌝) $$ [i f «$r0»]
  · iexists W64 0, _, ov
    simp only [named]
    iframe
    iframe #
    ipureintro
    refine ⟨by intros; first | trivial | rfl, ?_, by constructor <;> word⟩
    intro n' h
    simp only [show sint.nat (W64 0) = 0 from rfl, List.take_zero, foldMax, List.foldl_nil,
      Option.some.injEq] at h
    exact h
  wp_for IH
  by_cases Hlt' : sint.Z n < sint.Z sl.len
  rotate_left
  · simp only [decide_eq_false Hlt', Bool.false_eq_true, ↓reduceIte]
    ipersist cp
    wp_auto
    iapply HΦ
    have Hne : ros ≠ [] := by
      intro h
      apply Hif
      rw [h] at Hsll
      have := Hsll.1
      simp only [List.length_nil] at this
      word
    isplitr
    · unfold retryOptsAt
      iexists cv
      iframe #
    isplitr
    · ipureintro; intro h; exact absurd h Hne
    isplitr
    · iintro !> %Hkp %p Hp
      unfold retryOptsPol
      icases Hp with ⟨%ov', #Hov', %Hp⟩
      icombine Hov Hov' gives %Heq
      subst Heq
      iexists cv
      iframe #
      ipureintro; rw [Hcp Hkp]; exact Hp
    iintro !> %x %n' %Hf Hx
    unfold retryOptsMax
    icases Hx with ⟨%ov', #Hov', %Hx⟩
    icombine Hov Hov' gives %Heq
    subst Heq
    iexists cv
    iframe #
    ipureintro
    have hlen : sint.nat n = ms.length := by
      rw [← Hlms]; have := Hsll.1; word
    rw [← Hx] at Hf
    apply Hcm
    rw [hlen, List.take_length]; exact Hf
  wp_if_destruct
  rotate_left
  · exact absurd Hlt' Hif
  · have Hlt : sint.nat n < ros.length := by word
    obtain ⟨ro, Hro⟩ : ∃ ro, ros[sint.nat n]? = some ro := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len := ⟨Hn.1, by word⟩
    rw [ite_eq_left Hbnd]
    icases ownSlice_elem_acc (sint.Z n) ro sl DFrac.discard ros Hn.1 Hro $$ Hsl with ⟨#Hre, -⟩
    obtain ⟨m, Hm⟩ : ∃ m, ms[sint.nat n]? = some m :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Hlms]; exact Hlt)⟩
    ihave #Happ := BigSepL2.bigSepL2_lookup (Φ := fun _ (r : go_etcd_io.etcd.client.v3.retryOption) m =>
      optApplyKeep (GF := GF) r.applyFunc' kp m) Hro Hm $$ Hros
    wp_auto
    iunfold optApplyKeep at Happ
    wp_apply Happ $$ %«$r0_ptr» %cv [cp] as Hcp
    · iframe #; iframe
    icases Hcp with ⟨%cv', Hcp, #Hcv', %Hcv'p, %Hcv'm⟩
    wp_for_post
    iframe
    iexists n + W64 1, ro, cv'
    simp only [named]
    iframe
    iframe #
    ipureintro
    refine ⟨fun h => (Hcv'p h).trans (Hcp h), ?_, by constructor <;> word⟩
    have hs : sint.nat (n + W64 1) = sint.nat n + 1 := by word
    rw [hs, foldMax_take_succ ms (sint.nat n) m Hm]
    exact maxStep_spec _ m cv.max' cv'.max' Hcm Hcv'm

end proof

end EtcdGrove
end Perennial
