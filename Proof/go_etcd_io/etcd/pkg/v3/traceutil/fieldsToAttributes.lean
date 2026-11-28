/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/traceutil/fieldsToAttributes.lean`. Lean-first (no Rocq
counterpart); pr-nocrash/etcd-22774 (2026-11-27).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.fieldsToAttributes
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.fieldToAttribute

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.traceutil.Assumptions]

theorem traceutil.fieldsToAttributes.wp_proof
    (hFTA : traceutil.fieldToAttribute.spec (GF := GF) (hG := hG)) :
    traceutil.fieldsToAttributes.spec (GF := GF) (hG := hG) := by
  intro sl fs dq
  wp_start as ⟨Hs, %Hwf⟩
  ihave %Hfl := ownSlice_len $$ Hs
  wp_auto
  wp_if_destruct
  · (try wp_auto)
    iapply HΦ
    iframe
  · (try wp_auto)
    wp_apply (wp_slice_make2 (V := go_opentelemetry_io.otel.«attribute».KeyValue) sl.len) as %asl ⟨Has, -⟩
    · ipureintro; word
    (try wp_auto)
    rename_i uip
    ihave IH : iprop(∃ (n : w64) (av : List go_opentelemetry_io.otel.«attribute».KeyValue)
        (x : traceutil.Field) (u : w64),
        "i" ∷ i_ptr ↦ n ∗ "f" ∷ f_ptr ↦ x ∗ "Hu" ∷ uip ↦ u ∗ "attrs" ∷ attrs_ptr ↦ asl ∗
        "Has" ∷ asl ↦* av ∗ "Hs" ∷ sl ↦*{dq} fs ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ (fs.length : Int) ∧ av.length = fs.length⌝) $$ [-HΦ «$res0»]
    · iexists W64 0, _, zero_val traceutil.Field, zero_val w64
      simp only [named]
      iframe
      ipureintro
      simp only [List.length_replicate]
      refine ⟨by word, by word, ?_⟩
      rw [Hfl.1]
    wp_for IH
    wp_if_destruct
    · have Hlt : sint.nat n < fs.length := by have h2 := Hfl.1; have h3 := Hn.1; rw [h2]; word
      obtain ⟨x0, Hx0⟩ : ∃ x0, fs[sint.nat n]? = some x0 := ⟨_, List.getElem?_eq_getElem Hlt⟩
      have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len := ⟨Hn.1, Hif⟩
      rw [ite_eq_left Hbnd]
      wp_apply wp_load_slice_index sl (sint.Z n) fs dq x0 Hn.1 $$ [Hs] as Hs
      · iframe; ipureintro; exact Hx0
      (try wp_auto)
      wp_apply hFTA x0 as %kv -
      · iframe #
        ipureintro
        exact traceutil.fieldsWf_of_mem Hwf (List.mem_of_getElem? Hx0)
      (try wp_auto)
      ihave %Hal := ownSlice_len $$ Has
      (try rw [ite_eq_left ⟨Hn.1, by have := Hn.2.2; have := Hal.1; word⟩])
      wp_apply wp_store_slice_index asl (sint.Z n) av kv $$ [Has] as Has
      · iframe; ipureintro; constructor <;> (have := Hn.2.2; word)
      (try wp_auto)
      wp_for_post
      iframe
      iexists n + W64 1, _, x0, n
      simp only [named]
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [List.length_set]; exact Hn.2.2
    · (try wp_auto)
      iapply HΦ
      iframe

end proof

end EtcdGrove
end Perennial
