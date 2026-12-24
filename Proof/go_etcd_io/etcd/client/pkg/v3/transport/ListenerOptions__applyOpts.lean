/-
The proof of `(*ListenerOptions).applyOpts`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.ListenerOptions__applyOpts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
variable [π : NetProtoGS]

theorem transport.ListenerOptions.applyOpts.wp_proof :
    transport.ListenerOptions.applyOpts.spec (GF := GF) (hG := hG) := by
  intro lo v sl dq fs us
  wp_start as ⟨Hlo, Hsl, #Hopts⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  ihave %Hlen2 := BigSepL2.bigSepL2_length $$ Hopts
  wp_auto
  ihave HI : (∃ (i : w64) (o : GoFunc), "i" ∷ i_ptr ↦ i ∗ "opt" ∷ opt_ptr ↦ o ∗ "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ fs.length⌝ ∗
    "Hlo" ∷ lo ↦ (us.take (sint.nat i)).foldl (fun v u => u v) v) $$ [i opt Hlo]
  · iexists _, _
    simp only [named]
    iframe i opt
    isplitr
    · ipureintro; constructor <;> word
    · simp only [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.foldl_nil]
      iexact Hlo
  wp_for HI
  wp_if_destruct
  · have Hlt : sint.nat i < fs.length := by word
    obtain ⟨f, Hfi⟩ : ∃ f, fs[sint.nat i]? = some f := ⟨_, List.getElem?_eq_getElem Hlt⟩
    obtain ⟨u, Hui⟩ : ∃ u, us[sint.nat i]? = some u :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Hlen2]; exact Hlt)⟩
    have Hbnd : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sl.len := ⟨Hi.1, by word⟩
    simp only [Hbnd, and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z i) fs dq f Hi.1 $$ [$Hsl] as Hsl
    · ipureintro; exact Hfi
    ihave #Hf := BigSepL2.bigSepL2_lookup (i := sint.nat i) Hfi Hui $$ Hopts
    unfold transport.optOk
    wp_apply Hf $$ [$Hlo] as Hlo
    wp_for_post
    iframe HΦ Hsl lo
    iexists i + W64 1, f
    simp only [named]
    iframe i opt
    isplitr
    · ipureintro; constructor <;> word
    rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word, List.take_add_one, Hui]
    simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
    iexact Hlo
  · have Hge : us.take (sint.nat i) = us := List.take_of_length_le (by rw [← Hlen2]; word)
    rw [Hge]
    iapply HΦ
    iframe Hlo Hsl

end proof

end EtcdGrove
end Perennial
