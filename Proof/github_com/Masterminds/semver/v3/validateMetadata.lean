/-
Proof of `Spec/github_com/Masterminds/semver/v3/validateMetadata.lean` over the real code, over the specs of
`strings.Split` (Perennial's) and `containsOnly`.
-/
module

public import Spec.github_com.Masterminds.semver.v3.validateMetadata
public import Spec.github_com.Masterminds.semver.v3.containsOnly
public import Perennial.Spec.strings.Split
public import Proof.github_com.Masterminds.semver.v3.StrictLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.Masterminds.semver.v3.Assumptions]

theorem semver.validateMetadata.wp_proof
    (wp_Split : _root_.Perennial.strings.Split.spec (GF := GF) (hG := hG))
    (wp_containsOnly : semver.containsOnly.spec (GF := GF) (hG := hG)) :
    semver.validateMetadata.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start as -
  ihave #Hss : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  ihave #Hf : github_com.Masterminds.semver.v3.semverInit (GF := GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hf with ⟨-, -, -, ⟨%eZ, #HeZ⟩, ⟨%eM, #HeM⟩, ⟨%eP, #HeP⟩, -⟩
  wp_auto
  wp_apply (wp_Split s go!"." (by decide)) as %sl ⟨Hsl, -⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  have hiff := semver.identsOk_iff s
  rw [show ([W8 46] : List w8) = go!"." from by decide] at hiff
  rw [hiff]
  generalize strings.split s go!"." = L at *
  ihave HI : (∃ (i : w64) (p : GoString),
      "i" ∷ i_ptr ↦ i ∗ "p" ∷ p_ptr ↦ p ∗ "Hsl" ∷ sl ↦* L ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z sl.len ∧
        ∀ g ∈ L.take (sint.nat i), semver.metaOk g⌝ : IProp GF) $$ [i p Hsl]
  · iexists (W64 0), _
    iframe
    ipureintro; exact ⟨by word, by word, by rw [show sint.nat (W64 0) = 0 from rfl]; simp⟩
  wp_for HI
  obtain ⟨Hi0, Hil, Hok⟩ := Hi
  wp_if_destruct
  · replace Hif : sint.Z i < sint.Z sl.len := by simpa using Hif
    list_elem L (sint.nat i) as g
    have hgm : g ∈ L := List.mem_of_getElem? Hg_lookup
    rw [ite_eq_left ⟨Hi0, Hif⟩]
    wp_apply wp_load_slice_index sl (sint.Z i) L (DFrac.own 1) g Hi0 $$ [Hsl] as Hsl
    · iframe; ipureintro; exact Hg_lookup
    have Hz1 : 0 ≤ sint.Z (i + W64 1) ∧ sint.Z (i + W64 1) ≤ sint.Z sl.len := by word
    have Hn1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
    have hstep : semver.metaOk g → ∀ g' ∈ L.take (sint.nat (i + W64 1)), semver.metaOk g' := by
      intro hg g' hg'
      rw [Hn1, List.take_add_one, Hg_lookup] at hg'
      simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hg'
      rcases hg' with hg' | rfl
      · exact Hok _ hg'
      · exact hg
    have hbad : ¬ semver.metaOk g → ¬ ∀ g' ∈ L, semver.metaOk g' := fun h h' => h (h' g hgm)
    wp_if_destruct
    · wp_for_post
      iapply HΦ
      ipureintro
      exact ⟨fun h => (by cases h), fun h => absurd h (hbad fun h => h.1 (by first | assumption | rfl))⟩
    · rw [show (github_com.Masterminds.semver.v3.allowed : val) = #semver.allowedChars from rfl]
      wp_apply (wp_containsOnly g semver.allowedChars semver.allowedChars_ascii (by decide))
      simp only [semver.all_allowedChars]
      wp_if_destruct
      · wp_for_post
        iframe
        iexists _, _
        iframe
        ipureintro
        exact ⟨Hz1.1, Hz1.2, hstep ⟨by assumption, by assumption⟩⟩
      · wp_for_post
        iapply HΦ
        ipureintro
        exact ⟨fun h => (by cases h), fun h => absurd h (hbad fun h => Hif h.2)⟩
  · replace Hif : ¬ sint.Z i < sint.Z sl.len := by simpa using Hif
    have hge : L.length ≤ sint.nat i := by rw [Hlen.1]; word
    rw [List.take_of_length_le hge] at Hok
    iapply HΦ
    ipureintro
    exact ⟨fun _ => Hok, fun _ => rfl⟩

end proof

end EtcdGrove
end Perennial
