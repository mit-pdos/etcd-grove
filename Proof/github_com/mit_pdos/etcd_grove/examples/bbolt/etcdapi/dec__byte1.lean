/-
Lean-first (no Rocq counterpart).

The proof of `dec.byte1`: empty, the flag cleared; else the first byte, and `d.b` moves past it.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__byte1
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

theorem dec.byte1.wp_proof : dec.byte1.spec (GF := GF) (hG := hG) := by
  intro d dq bs ok
  wp_start as Hd
  unfold decOwn
  icases Hd with ⟨%sl, Hd, Hsl⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  ihave %Hwf := ownSlice_wf $$ Hsl
  try wp_auto
  wp_if_destruct
  · have hnil : bs = [] := by
      have h1 : sint.Z (W64 1) = 1 := by decide
      rw [h1] at Hif; apply List.eq_nil_of_length_eq_zero; rw [Hlen.1]; word
    subst hnil
    try wp_auto
    iapply HΦ
    iexists [], false
    iframe
    ipureintro; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨b, t, rfl⟩ : ∃ b t, bs = b :: t := by
      rcases bs with _ | ⟨b, t⟩
      · have h1 : sint.Z (W64 1) = 1 := by decide
        rw [h1] at Hif; simp at Hlen; word
      · exact ⟨b, t, rfl⟩
    have hs : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := by
      simp at Hlen; word
    rw [ite_eq_left hs]
    wp_apply wp_load_slice_index sl (sint.Z (W64 0)) _ dq b (by decide) $$ [Hsl] as Hsl
    · iframe Hsl; ipureintro; rfl
    try wp_auto
    have hb : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z sl.len ∧ sint.Z sl.len ≤ sint.Z sl.cap := by
      simp at Hlen; refine ⟨by decide, by word, Hwf.2⟩
    rw [ite_eq_left hb]
    icases (ownSlice_slice (W64 1) sl.len sl dq (b :: t) ⟨hb.1, hb.2.1, Int.le_refl _⟩).1 $$ Hsl
      with ⟨-, Hmid, -⟩
    try wp_auto
    iapply HΦ
    iexists t, ok
    have hsub : subslice (sint.nat (W64 1)) (sint.nat sl.len) (b :: t) = t := by
      simp only [subslice]; simp at Hlen; rw [show sint.nat (W64 1) = 1 from rfl, ← Hlen.1]; simp
    rw [hsub]
    iframe
    ipureintro; exact ⟨rfl, rfl, rfl⟩

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
