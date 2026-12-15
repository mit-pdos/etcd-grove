/- Lean-first (no Rocq counterpart).

The proof of `closestPreceedingVnodeIterator.Next.spec`: two scans down the successors and the fingers for the closest
not yet yielded vnode between this one and the key, then the closer of the two, recorded as yielded.
-/
module

public import Chord.Spec.github_com.armon.go_chord.closestPreceedingVnodeIterator__Next
public import Chord.Spec.github_com.armon.go_chord.between
public import Chord.Spec.github_com.armon.go_chord.closest_preceeding_vnode
public import Chord.Spec.github_com.armon.go_chord.Vnode__String
public import Chord.Proof.github_com.armon.go_chord.FindSucDefs
import all Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

set_option hygiene false in
macro "next_tail" : tactic => `(tactic| (
  iunfold optVnodePtr at Hnds Hndf
  icases Hnds with (%Hsn | #Hsnp) <;> icases Hndf with (%Hfn | #Hfnp)
  · -- neither: nil
    subst Hsn; subst Hfn
    (try wp_auto)
    repeat (wp_if_destruct; all_goals (try (exfalso; first | contradiction | (simp at Hif; contradiction))); (try wp_auto))
    (try wp_auto)
    iapply HΦ
    iframe Hkey Hss Hfs
    isplitl
    · (try unfold cpOwn)
      iexists ks, kf, ym, m
      iframe
      ipureintro; refine ⟨?_, ?_, ?_, ?_⟩ <;> word
    · iunfold optVnodePtr; ileft; ipureintro; rfl
  · -- the finger only
    subst Hsn
    ihave ⟨%fv, %fid, %Hfn, #Hfv, #Hfid⟩ := vnodePtr_small ok Hsmall _ $$ Hfnp
    have hfid := Hfn.2
    have hfnn := Hfn.1
    have hkf0 : 0 ≤ sint.Z kf := Hkf.2.2.resolve_left Hfn.1
    iStructNamed Hfv
    (try wp_auto)
    repeat (wp_if_destruct; all_goals (try (exfalso; first | contradiction | (simp at Hif; contradiction))); (try wp_auto))
    (try wp_auto)
    wp_apply (wp_String _ fv fid (by assumption)) as %str -
    · iframe Hfv Hfid
    wp_apply (wp_mapInsert (K := GoString) (V := Unit) go.string ym m str ()) $$ [Hm] as Hm
    · iexact Hm
    (try wp_auto)
    iapply HΦ
    iframe Hkey Hss Hfs
    isplitl
    · (try unfold cpOwn)
      iexists ks, (kf - W64 1), ym, (<[str := ()]> m)
      iframe
      ipureintro; refine ⟨?_, ?_, ?_, ?_⟩ <;> word
    · iunfold optVnodePtr; iright; iexact Hfnp
  · -- the successor only
    subst Hfn
    ihave ⟨%sv, %sid, %Hsn, #Hsv, #Hsid⟩ := vnodePtr_small ok Hsmall _ $$ Hsnp
    have hsid := Hsn.2
    have hsnn := Hsn.1
    have hks0 : 0 ≤ sint.Z ks := Hks.2.2.resolve_left Hsn.1
    iStructNamed Hsv
    (try wp_auto)
    repeat (wp_if_destruct; all_goals (try (exfalso; first | contradiction | (simp at Hif; contradiction))); (try wp_auto))
    (try wp_auto)
    wp_apply (wp_String _ sv sid (by assumption)) as %str -
    · iframe Hsv Hsid
    wp_apply (wp_mapInsert (K := GoString) (V := Unit) go.string ym m str ()) $$ [Hm] as Hm
    · iexact Hm
    (try wp_auto)
    iapply HΦ
    iframe Hkey Hss Hfs
    isplitl
    · (try unfold cpOwn)
      iexists (ks - W64 1), kf, ym, (<[str := ()]> m)
      iframe
      ipureintro; refine ⟨?_, ?_, ?_, ?_⟩ <;> word
    · iunfold optVnodePtr; iright; iexact Hsnp
  · -- both: the closer
    ihave ⟨%fv, %fid, %Hfn, #Hfv, #Hfid⟩ := vnodePtr_small ok Hsmall _ $$ Hfnp
    ihave ⟨%sv, %sid, %Hsn, #Hsv, #Hsid⟩ := vnodePtr_small ok Hsmall _ $$ Hsnp
    have hfid := Hfn.2
    have hfnn := Hfn.1
    have hsid := Hsn.2
    have hsnn := Hsn.1
    have hkf0 : 0 ≤ sint.Z kf := Hkf.2.2.resolve_left Hfn.1
    have hks0 : 0 ≤ sint.Z ks := Hks.2.2.resolve_left Hsn.1
    iStructNamed Hfv
    iStructNamed Hsv
    (try wp_auto)
    repeat (wp_if_destruct; all_goals (try (exfalso; first | contradiction | (simp at Hif; contradiction))); (try wp_auto))
    wp_apply (wp_closest ok _ _ key kb dk cv.hashBits') $$ [Hkey] as %p ⟨%Hp, Hkey⟩
    · iframe Hsnp Hfnp Hkey
    (try wp_auto)
    wp_if_destruct
    · subst Hif
      (try wp_auto)
      wp_apply (wp_String _ sv sid (by assumption)) as %str -
      · iframe Hsv Hsid
      wp_apply (wp_mapInsert (K := GoString) (V := Unit) go.string ym m str ()) $$ [Hm] as Hm
      · iexact Hm
      (try wp_auto)
      iapply HΦ
      iframe Hkey Hss Hfs
      isplitl
      · (try unfold cpOwn)
        iexists (ks - W64 1), kf, ym, (<[str := ()]> m)
        iframe
        ipureintro; refine ⟨?_, ?_, ?_, ?_⟩ <;> word
      · iunfold optVnodePtr; iright; iexact Hsnp
    · rcases Hp with Hp | Hp
      · exact absurd Hp Hif
      subst Hp
      (try wp_auto)
      wp_apply (wp_String _ fv fid (by assumption)) as %str -
      · iframe Hfv Hfid
      wp_apply (wp_mapInsert (K := GoString) (V := Unit) go.string ym m str ()) $$ [Hm] as Hm
      · iexact Hm
      (try wp_auto)
      iapply HΦ
      iframe Hkey Hss Hfs
      isplitl
      · (try unfold cpOwn)
        iexists ks, (kf - W64 1), ym, (<[str := ()]> m)
        iframe
        ipureintro; refine ⟨?_, ?_, ?_, ?_⟩ <;> word
      · iunfold optVnodePtr; iright; iexact Hfnp))

set_option hygiene false in
macro "next_scan2" : tactic => `(tactic| (
  ihave HJ : (∃ k : w64, "i" ∷ i_ptr ↦ k ∗ "%Hk" ∷ ⌜-1 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z fi⌝ : IProp GF)
    $$ [i]
  · iexists _; iframe i; ipureintro; constructor <;> word
  wp_for HJ
  wp_if_destruct
  · have hk0 : 0 ≤ sint.Z k := by first | (simpa using Hif) | word
    have hbf : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z fingS.len := ⟨hk0, by word⟩
    list_elem fings (sint.nat k) as p
    (try wp_auto)
    simp only [hbf, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index fingS (sint.Z k) fings d2 p hbf.1 $$ [Hfs] as Hfs
    · iframe Hfs; ipureintro; exact Hp_lookup
    wp_if_destruct
    · -- nil: the next
      (try wp_auto)
      wp_for_post
      (try wp_auto)
      iframe
      iexists _; iframe i; ipureintro; constructor <;> word
    ihave #Hpo := BigSepL.bigSepL_lookup (Φ := fun _ p => optVnodePtr (GF := GF) ok p) Hp_lookup $$ Hfp
    iunfold optVnodePtr at Hpo
    icases Hpo with (%Hn | #Hpp)
    · exact absurd Hn Hif
    ihave ⟨%pv, %pid, %Hpn, #Hpv, #Hpid⟩ := vnodePtr_small ok Hsmall p $$ Hpp
    iStructNamed Hpv
    (try wp_auto)
    simp only [hbf, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index fingS (sint.Z k) fings d2 p hbf.1 $$ [Hfs] as Hfs
    · iframe Hfs; ipureintro; exact Hp_lookup
    wp_apply (wp_String p pv pid Hpn.2) as %str -
    · iframe Hpv Hpid
    wp_apply (wp_map_lookup2 (K := GoString) (V := Unit) go.string (go.GoType.StructType []) ym m str)
      $$ [Hm] as Hm
    · iexact Hm
    cases hk : m !! str
    · simp only [Option.getD_none, Option.isSome_none]
      (try wp_auto)
      simp only [hbf, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index fingS (sint.Z k) fings d2 p hbf.1 $$ [Hfs] as Hfs
      · iframe Hfs; ipureintro; exact Hp_lookup
      (try wp_auto)
      wp_apply (wp_between vv.Id' key pv.Id' DFrac.discard dk DFrac.discard vid kb pid) $$ [Hkey]
        as %bres ⟨-, Hkey, -⟩
      · iframe Hvid Hkey Hpid
      wp_if_destruct
      rotate_left
      · -- found: break
        (try wp_auto)
        simp only [hbf, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index fingS (sint.Z k) fings d2 p hbf.1 $$ [Hfs] as Hfs
        · iframe Hfs; ipureintro; exact Hp_lookup
        (try wp_auto)
        wp_for_post
        (try wp_auto)
        ihave HS : (∃ (k : w64) (nd : Loc), cp.[closestPreceedingVnodeIterator, go!"finger_idx"] ↦ k ∗
            finger_node_ptr ↦ nd ∗
            ⌜-1 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z fi ∧ (nd = null ∨ 0 ≤ sint.Z k)⌝ ∗
            optVnodePtr ok nd : IProp GF) $$ [Hcfidx finger_node]
        · iexists _, _; iframe Hcfidx finger_node; isplitr
          · ipureintro; refine ⟨by word, by word, Or.inr (by word)⟩
          · iunfold optVnodePtr; iright; iexact Hpp
        icases HS with ⟨%kf, %ndf, Hcfidx, finger_node, %Hkf, #Hndf⟩
        next_tail
      (try wp_auto)
      wp_for_post
      (try wp_auto)
      iframe
      iexists _; iframe i; ipureintro; constructor <;> word
    · simp only [Option.isSome_some]
      (try wp_auto)
      wp_for_post
      (try wp_auto)
      iframe
      iexists _; iframe i; ipureintro; constructor <;> word
  · (try wp_auto)
    first
      | rw [if_pos (by simp)]
      | rw [if_neg (by simp)]
      | skip
    ihave HS : (∃ (k : w64) (nd : Loc), cp.[closestPreceedingVnodeIterator, go!"finger_idx"] ↦ k ∗
            finger_node_ptr ↦ nd ∗
        ⌜-1 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z fi ∧ (nd = null ∨ 0 ≤ sint.Z k)⌝ ∗
        optVnodePtr ok nd : IProp GF) $$ [Hcfidx finger_node]
    · iexists _, _; iframe Hcfidx finger_node; isplitr
      · ipureintro; refine ⟨by word, by word, Or.inl rfl⟩
      · iunfold optVnodePtr; ileft; ipureintro; rfl
    icases HS with ⟨%kf, %ndf, Hcfidx, finger_node, %Hkf, #Hndf⟩
    next_tail))

set_option maxHeartbeats 3200000 in
theorem closestPreceedingVnodeIterator.Next.wp_proof
    (wp_between : between.spec (GF := GF) (hG := hG))
    (wp_closest : closest_preceeding_vnode.spec (GF := GF) (hG := hG))
    (wp_String : Vnode.String.spec (GF := GF) (hG := hG)) :
    closestPreceedingVnodeIterator.Next.spec (GF := GF) (hG := hG) := by
  intro ok cp lv key succS fingS kb succs fings dk d1 d2
  wp_start as ⟨#Hcore, Hcp, Hkey, Hss, Hfs, #Hsp, #Hfp⟩
  ihave %Hsmall := isVnodeCore_small ok lv $$ Hcore
  ihave #Hc2 : (∃ r : Loc, (∃ γ : GName, vnLocalG ok r lv γ) ∗ isRingShared ok r : IProp GF) $$ []
  · unfold isVnodeCore vnLocal; iexact Hcore
  icases Hc2 with ⟨%r, ⟨%γ, #Hloc⟩, #Hsh⟩
  ihave #Hloc' : (vnodePtr ok (lv.[localVnode, go!"Vnode"]) ∗ lv.[localVnode, go!"ring"] ↦□ r ∗
      (∃ γm, sync.isMutex γm (lv.[localVnode, go!"mu"]) (vnLockInv ok lv γ)) : IProp GF) $$ []
  · unfold vnLocalG; iexact Hloc
  icases Hloc' with ⟨#Hvp, #Hring, -⟩
  ihave #Hsh2 : (∃ lt t : Loc, isRingSharedAt ok r lt t : IProp GF) $$ []
  · unfold isRingShared; iexact Hsh
  icases Hsh2 with ⟨%lt, %t, #Hsat⟩
  iunfold isRingSharedAt at Hsat
  icases Hsat with ⟨%cfg, %cv, #Hcfgf, #Hcv, -, -, -, -⟩
  iStructNamed Hcv
  ihave #Hvp' := Hvp
  iunfold vnodePtr at Hvp'
  icases Hvp' with ⟨%vv, %vid, -, #Hvv, #Hvid, -⟩
  iStructNamed Hvv
  ihave %Hsl := ownSlice_len $$ Hss
  ihave %Hfl := ownSlice_len $$ Hfs
  unfold cpOwn
  icases Hcp with ⟨%si, %fi, %ym, %m, Hck, Hcvn, Hcsu, Hcfi, Hcfidx, Hcsidx, Hcy, Hm, %Hidx⟩
  (try wp_auto)
  ihave HJ : (∃ k : w64, "i" ∷ i_ptr ↦ k ∗ "%Hk" ∷ ⌜-1 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z si⌝ : IProp GF)
    $$ [i]
  · iexists _; iframe i; ipureintro; constructor <;> word
  wp_for HJ
  wp_if_destruct
  · have hk0 : 0 ≤ sint.Z k := by first | (simpa using Hif) | word
    have hbs : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z succS.len := ⟨hk0, by word⟩
    list_elem succs (sint.nat k) as p
    (try wp_auto)
    simp only [hbs, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index succS (sint.Z k) succs d1 p hbs.1 $$ [Hss] as Hss
    · iframe Hss; ipureintro; exact Hp_lookup
    wp_if_destruct
    · -- nil: the next
      (try wp_auto)
      wp_for_post
      (try wp_auto)
      iframe
      iexists _; iframe i; ipureintro; constructor <;> word
    ihave #Hpo := BigSepL.bigSepL_lookup (Φ := fun _ p => optVnodePtr (GF := GF) ok p) Hp_lookup $$ Hsp
    iunfold optVnodePtr at Hpo
    icases Hpo with (%Hn | #Hpp)
    · exact absurd Hn Hif
    ihave ⟨%pv, %pid, %Hpn, #Hpv, #Hpid⟩ := vnodePtr_small ok Hsmall p $$ Hpp
    iStructNamed Hpv
    (try wp_auto)
    simp only [hbs, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index succS (sint.Z k) succs d1 p hbs.1 $$ [Hss] as Hss
    · iframe Hss; ipureintro; exact Hp_lookup
    wp_apply (wp_String p pv pid Hpn.2) as %str -
    · iframe Hpv Hpid
    wp_apply (wp_map_lookup2 (K := GoString) (V := Unit) go.string (go.GoType.StructType []) ym m str)
      $$ [Hm] as Hm
    · iexact Hm
    cases hk : m !! str
    · simp only [Option.getD_none, Option.isSome_none]
      (try wp_auto)
      simp only [hbs, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index succS (sint.Z k) succs d1 p hbs.1 $$ [Hss] as Hss
      · iframe Hss; ipureintro; exact Hp_lookup
      (try wp_auto)
      wp_apply (wp_between vv.Id' key pv.Id' DFrac.discard dk DFrac.discard vid kb pid) $$ [Hkey]
        as %bres ⟨-, Hkey, -⟩
      · iframe Hvid Hkey Hpid
      wp_if_destruct
      rotate_left
      · -- found: break
        (try wp_auto)
        simp only [hbs, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index succS (sint.Z k) succs d1 p hbs.1 $$ [Hss] as Hss
        · iframe Hss; ipureintro; exact Hp_lookup
        (try wp_auto)
        wp_for_post
        (try wp_auto)
        ihave HS : (∃ (k : w64) (nd : Loc), cp.[closestPreceedingVnodeIterator, go!"successor_idx"] ↦ k ∗
            successor_node_ptr ↦ nd ∗
            ⌜-1 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z si ∧ (nd = null ∨ 0 ≤ sint.Z k)⌝ ∗
            optVnodePtr ok nd : IProp GF) $$ [Hcsidx successor_node]
        · iexists _, _; iframe Hcsidx successor_node; isplitr
          · ipureintro; refine ⟨by word, by word, Or.inr (by word)⟩
          · iunfold optVnodePtr; iright; iexact Hpp
        icases HS with ⟨%ks, %nds, Hcsidx, successor_node, %Hks, #Hnds⟩
        next_scan2
      (try wp_auto)
      wp_for_post
      (try wp_auto)
      iframe
      iexists _; iframe i; ipureintro; constructor <;> word
    · simp only [Option.isSome_some]
      (try wp_auto)
      wp_for_post
      (try wp_auto)
      iframe
      iexists _; iframe i; ipureintro; constructor <;> word
  · (try wp_auto)
    first
      | rw [if_pos (by simp)]
      | rw [if_neg (by simp)]
      | skip
    ihave HS : (∃ (k : w64) (nd : Loc), cp.[closestPreceedingVnodeIterator, go!"successor_idx"] ↦ k ∗
            successor_node_ptr ↦ nd ∗
        ⌜-1 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z si ∧ (nd = null ∨ 0 ≤ sint.Z k)⌝ ∗
        optVnodePtr ok nd : IProp GF) $$ [Hcsidx successor_node]
    · iexists _, _; iframe Hcsidx successor_node; isplitr
      · ipureintro; refine ⟨by word, by word, Or.inl rfl⟩
      · iunfold optVnodePtr; ileft; ipureintro; rfl
    icases HS with ⟨%ks, %nds, Hcsidx, successor_node, %Hks, #Hnds⟩
    next_scan2

end proof

end github_com.armon.go_chord

end Perennial
