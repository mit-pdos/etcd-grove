/-
Lean-first (no Rocq counterpart).

The proof of `failed`: a scan of the results, returning at the first of code `codeErr`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.failed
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

theorem failed.wp_proof : failed.spec (GF := GF) (hG := hG) := by
  intro sl rs dq
  wp_start as Hrs
  unfold resultsOwn
  icases Hrs with ⟨%xs, Hsl, Hxs⟩
  ihave %Hl := ownSlice_len $$ Hsl
  ihave %Hl2 := BigSepL2.bigSepL2_length $$ Hxs
  wp_auto
  ihave HI : (∃ (k : w64) (rv : EResult),
      "i" ∷ i_ptr ↦ k ∗ "r" ∷ r_ptr ↦ rv ∗ "Hsl" ∷ sl ↦*{dq} xs ∗
      "Hxs" ∷ ([∗list] r;ra ∈ xs;rs, resOwn dq r ra) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z sl.len ∧
        ∀ ra ∈ rs.take (sint.nat k), ra.code ≠ cErr⌝ : IProp GF) $$ [i r Hsl Hxs]
  · iexists W64 0, _
    iframe
    ipureintro
    refine ⟨by decide, Hl.2, fun r hr => ?_⟩
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero] at hr; cases hr
  wp_for HI
  wp_if_destruct
  · have hlt : sint.Z k < sint.Z sl.len := by simpa using Hif
    clear Hif
    have Hb' : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sl.len := ⟨Hk.1, hlt⟩
    list_elem xs (sint.nat k) as x
    have hk : sint.nat k < rs.length := by rw [← Hl2]; word
    obtain ⟨ra, hra⟩ : ∃ ra, rs[sint.nat k]? = some ra := ⟨rs[sint.nat k], List.getElem?_eq_getElem hk⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z k) xs _ x Hk.1 $$ [Hsl] as Hsl
    · iframe; ipureintro; exact Hx_lookup
    ihave %Hc : ⌜x.Code' = ra.code⌝ $$ [Hxs]
    · icases BigSepL2.bigSepL2_lookup_acc (Φ := fun _ r ra => resOwn dq r ra) Hx_lookup hra $$ Hxs
        with ⟨Hx, -⟩
      unfold resOwn
      icases Hx with ⟨%Hx, -⟩
      ipureintro; exact Hx.1
    try wp_auto
    wp_if_destruct
    · have Hif0 : x.Code' = cErr := by simpa [cErr] using Hif
      try wp_auto
      wp_for_post
      iapply HΦ
      iframe
      ipureintro
      constructor
      · intro _; exact ⟨ra, List.mem_of_getElem? hra, by rw [← Hc]; exact Hif0⟩
      · intro _; rfl
    · have Hif0 : x.Code' ≠ cErr := by simpa [cErr] using Hif
      try wp_auto
      wp_for_post
      iframe
      iexists k + W64 1, x
      have hs := sint_nat_succ_of_lt k sl.len Hk.1 hlt
      have hk' := sint_succ_le_of_lt k sl.len Hk.1 hlt
      iframe
      ipureintro
      refine ⟨hk'.1, hk'.2, ?_⟩
      rw [hs, List.take_add_one, hra]
      intro r hr
      simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact Hk.2.2 r hr
      · rw [← Hc]; exact Hif0
  · have hk : sint.nat k = rs.length := by rw [← Hl2, Hl.1]; word
    rw [hk, List.take_length] at Hk
    try wp_auto
    iapply HΦ
    iframe
    ipureintro
    constructor
    · intro h; cases h
    · rintro ⟨r, hr, hc⟩; exact absurd hc (Hk.2.2 r hr)

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
