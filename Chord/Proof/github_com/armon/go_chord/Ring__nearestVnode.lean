/- Lean-first (no Rocq counterpart).

The proof of `Ring.nearestVnode.spec`, over its callees' specs: `nearestVnodeToKey`'s loop over the
ring's local vnodes (each `Id` from `vnLocal`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.Ring__nearestVnode
public import Perennial.Spec.bytes.Compare

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem Ring.nearestVnode.wp_proof (wp_Compare : bytes.Compare.spec (GF := GF) (hG := hG)) :
    Ring.nearestVnode.spec (GF := GF) (hG := hG) := by
  intro ok r sl ps key kb dk
  wp_start as ⟨#Hvs, #Hsl, %Hl8, #Hps, Hkey⟩
  have Hne : ps ≠ [] := by intro h; simp [h] at Hl8
  ihave #Hbytes : isPkgInit (PROP := IProp GF) pkg_id.bytes $$ []
  · iPkgInit
  ihave %Hlen := ownSlice_len $$ Hsl
  have hpos : 0 < sint.Z sl.len := by
    have : ps.length ≠ 0 := by simpa using Hne
    have := Hlen.1
    have := Hlen.2
    word
  wp_auto
  ihave HI : (∃ k : w64, "i" ∷ i_ptr ↦ k ∗ "Hkey" ∷ key ↦*{dk} kb ∗
      "%Hk" ∷ ⌜-1 ≤ sint.Z k ∧ sint.Z k < sint.Z sl.len⌝ : IProp GF) $$ [i Hsl Hkey]
  · iexists _
    iframe i Hkey
    ipureintro
    constructor <;> word
  wp_for HI
  split
  · rename_i h0
    have hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sl.len := ⟨by have := of_decide_eq_true h0; word, Hk.2⟩
    wp_auto
    simp only [hb, _root_.and_self, ↓reduceIte]
    list_elem ps (sint.nat k) as p
    wp_apply wp_load_slice_index sl (sint.Z k) ps _ p hb.1 $$ [] as -
    · iframe Hsl; ipureintro; exact Hp_lookup
    have hpm : p ∈ ps := List.mem_of_getElem? Hp_lookup
    ihave #Hlv := BigSepL.bigSepL_lookup (Φ := fun _ p => vnLocal (GF := GF) ok r p) Hp_lookup $$ Hps
    iunfold vnLocal at Hlv
    icases Hlv with ⟨%γ, Hlv⟩
    iunfold vnLocalG at Hlv
    icases Hlv with ⟨#Hp, -, -⟩
    iunfold vnodePtr at Hp
    icases Hp with ⟨%vv, %id, %Hnn, #Hvv, #Hid, %Hok⟩
    iStructNamed Hvv
    wp_auto
    wp_apply wp_Compare _ key DFrac.discard dk id kb $$ [Hkey] as ⟨-, Hkey⟩
    · iframe Hid Hkey
    wp_if_destruct
    · simp only [hb, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index sl (sint.Z k) ps _ p hb.1 $$ [] as -
      · iframe Hsl; ipureintro; exact Hp_lookup
      wp_for_post
      iapply HΦ
      iframe Hkey
      ipureintro; exact hpm
    wp_for_post
    iframe
    iexists _
    iframe i Hkey
    ipureintro
    constructor <;> word
  · rename_i h0
    (try wp_auto)
    have hb : 0 ≤ sint.Z (sl.len - W64 1) ∧ sint.Z (sl.len - W64 1) < sint.Z sl.len := by
      constructor <;> word
    simp only [hb, _root_.and_self]
    list_elem ps (sint.nat (sl.len - W64 1)) as p
    wp_apply wp_load_slice_index sl (sint.Z (sl.len - W64 1)) ps _ p hb.1 $$ [] as -
    · iframe Hsl; ipureintro; exact Hp_lookup
    iapply HΦ
    iframe Hkey
    ipureintro; exact List.mem_of_getElem? Hp_lookup


end proof

end github_com.armon.go_chord

end Perennial
