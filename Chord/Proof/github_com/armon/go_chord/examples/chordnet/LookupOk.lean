/- Lean-first (no Rocq counterpart).

The proof of `chordnet.LookupOk.spec`: the length checks, then `IsVnode` of each vnode, true by
`vnodePtr (isDeplVnode d)`.
-/
module

public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.LookupOk
public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.IsVnode
public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.Before
public import Perennial.Spec.crypto.sha1.Sum

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.armon.go_chord.examples.chordnet

open github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.examples.chordnet.Assumptions]
variable [π : Net.NetProtoGS]

set_option goose.wp.extras true

/-- `ok` vnode pointers are not nil. -/
theorem vnodePtrs_nonnull (ok : VnodeV → Prop) (ps : List Loc) :
    ([∗list] p ∈ ps, vnodePtr (GF := GF) ok p) ⊢ ⌜∀ p ∈ ps, p ≠ null⌝ := by
  induction ps with
  | nil => iintro -; ipureintro; simp
  | cons p ps ih =>
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hp, Hr⟩
    ihave %Hr := ih $$ Hr
    iunfold vnodePtr at Hp
    icases Hp with ⟨%vn, %id, %Hnn, -⟩
    ipureintro
    intro q hq; simp at hq; rcases hq with rfl | hq; exact Hnn; exact Hr q hq

/-- A SHA-1 hash is 20 bytes. -/
theorem sha1_length (m : List w8) : (crypto.sha1.sha1 m).length = 20 := by
  unfold crypto.sha1.sha1
  dsimp only
  generalize List.foldl _ _ _ = st
  obtain ⟨a, b, c, d, e⟩ := st
  simp [crypto.sha1.bytes32]

open Classical in
theorem LookupOk.wp_proof
    (wp_IsVnode : IsVnode.spec (GF := GF) (hG := hG))
    (wp_Before : Before.spec (GF := GF) (hG := hG))
    (wp_Sum : crypto.sha1.Sum.spec (GF := GF) (hG := hG)) :
    LookupOk.spec (GF := GF) (hG := hG) := by
  intro v d n key kb dq res ps hfips hl1 hl2
  wp_start as ⟨#Hd, Hkey, #Hres, #Hps, #Hsrt⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hres
  wp_auto
  wp_if_destruct
  · exfalso; word
  wp_if_destruct
  · exfalso; word
  ihave HI : (∃ (k : Nat) (pv : Loc), "i" ∷ i_ptr ↦ W64 (k : Int) ∗ "vn" ∷ vn_ptr ↦ pv ∗
      "%Hk" ∷ ⌜k ≤ ps.length⌝ : IProp GF) $$ [i vn]
  · iexists 0, _
    iframe
    ipureintro
    omega
  wp_for HI
  wp_if_destruct
  · have hk : k < ps.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z res.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨p, hp⟩ : ∃ p, ps[k]? = some p := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index res (sint.Z (W64 (k : Int))) ps DFrac.discard p h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk]; exact hp
    ihave #Hp := (BigSepL.bigSepL_lookup (Φ := fun _ p => vnodePtr (GF := GF)
      (chord_dist.isDeplVnode d) p) hp) $$ Hps
    iunfold vnodePtr at Hp
    icases Hp with ⟨%vn, %id, %Hnn, #Hpv, #Hid, %Hok⟩
    try wp_auto
    rw [decide_eq_false Hnn]
    wp_auto
    wp_apply (wp_IsVnode v d p vn id hfips) $$ []
    · iframe #
    rw [decide_eq_true Hok]
    wp_auto
    wp_for_post
    iframe
    iexists (k + 1), p
    have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
      rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
    rw [hwk]
    iframe
    ipureintro
    omega
  · have hkl : k = ps.length := by word
    try wp_auto
    ihave #Hsha : isPkgInit (PROP := IProp GF) pkg_id.crypto.sha1 $$ []
    · iPkgInit
    wp_apply wp_Sum key dq kb hfips $$ [Hkey] as Hkey
    · iframe Hkey
    try wp_auto
    ihave %Hnn := vnodePtrs_nonnull _ ps $$ Hps
    have hfl : ps.filter (fun p => decide (p ≠ null)) = ps :=
      List.filter_eq_self.2 (fun q hq => by simpa using Hnn q hq)
    iunfold ptrsSorted at Hsrt
    icases Hsrt with ⟨%ids, %hsrt, #Hids⟩
    have hE : ([∗list] p; i ∈ ps.filter (fun p => decide (p ≠ null)); ids, vnodeId (GF := GF) p i) ⊢
        [∗list] p; i ∈ ps; ids, vnodeId (GF := GF) p i := by
      rw [hfl]
    ihave #Hids2 := hE $$ Hids
    ihave %Hlid := BigSepL2.bigSepL2_length $$ Hids2
    ihave Hhs := slice_array (V := w8) h_ptr 20 (array.mk 20 (crypto.sha1.sha1 kb))
      (by simp [sha1_length]) $$ h
    ihave HJ : (∃ (jn : Nat), "j" ∷ j_ptr ↦ W64 (jn : Int) ∗ "%Hj" ∷ ⌜1 ≤ jn ∧ jn ≤ ps.length⌝ :
        IProp GF) $$ [j]
    · iexists 1; iframe; ipureintro; omega
    wp_for HJ
    wp_if_destruct
    · have hjl : jn < ps.length := by word
      have hsj1 : sint.Z (W64 (jn : Int) - W64 1) = ((jn - 1 : Nat) : Int) := by word
      have hsj : sint.Z (W64 (jn : Int)) = (jn : Int) := by word
      have hlen : sint.Z res.len = (ps.length : Int) := by
        have h1 := Hls.1; have h2 := Hls.2; rw [h1]; word
      obtain ⟨p1, hp1⟩ : ∃ p, ps[jn - 1]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨p2, hp2⟩ : ∃ p, ps[jn]? = some p := ⟨_, List.getElem?_eq_getElem hjl⟩
      obtain ⟨i1, hi1⟩ : ∃ i, ids[jn - 1]? = some i := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨i2, hi2⟩ : ∃ i, ids[jn]? = some i := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      ihave #Hv1 := BigSepL2.bigSepL2_lookup (Φ := fun _ p i => vnodeId (GF := GF) p i) hp1 hi1 $$ Hids2
      ihave #Hv2 := BigSepL2.bigSepL2_lookup (Φ := fun _ p i => vnodeId (GF := GF) p i) hp2 hi2 $$ Hids2
      iunfold vnodeId at Hv1 Hv2
      icases Hv1 with ⟨%vv1, #Hpv1, #Hid1⟩
      icases Hv2 with ⟨%vv2, #Hpv2, #Hid2⟩
      iStructNamed Hpv1
      irename Id => Hf1
      iStructNamed Hpv2
      irename Id => Hf2
      rw [hsj1, hlen]
      have hc1 : 0 ≤ ((jn - 1 : Nat) : Int) ∧ ((jn - 1 : Nat) : Int) < (ps.length : Int) := by omega
      simp only [hc1, _root_.and_self, ↓reduceIte]
      wp_apply (wp_load_slice_index res ((jn - 1 : Nat) : Int) ps DFrac.discard p1 hc1.1) $$ [] as -
      · iframe #; ipureintro; simpa using hp1
      rw [hsj, hlen]
      have hc2 : 0 ≤ (jn : Int) ∧ (jn : Int) < (ps.length : Int) := by omega
      simp only [hc2, _root_.and_self, ↓reduceIte]
      wp_apply (wp_load_slice_index res (jn : Int) ps DFrac.discard p2 hc2.1) $$ [] as -
      · iframe #; ipureintro; simpa using hp2
      have hs0 : sint.Z (W64 0) = 0 := by decide
      rw [hs0, go.arrayIndexRef_0, show W64 20 - W64 0 = W64 20 by decide]
      wp_apply wp_Before (slice.mk h_ptr (W64 20) (W64 20)) vv1.Id' vv2.Id' (DFrac.own 1)
        DFrac.discard DFrac.discard (crypto.sha1.sha1 kb) i1 i2 $$ [Hhs] as ⟨Hhs, -, -⟩
      · iframe Hhs Hid1 Hid2
      have hrb : ringBefore (crypto.sha1.sha1 kb) i1 i2 := by
        have := List.pairwise_iff_getElem.1 hsrt (jn - 1) jn (by omega) (by omega) (by omega)
        simp only [List.getElem?_eq_some_iff] at hi1 hi2
        obtain ⟨_, rfl⟩ := hi1; obtain ⟨_, rfl⟩ := hi2
        exact this
      rw [decide_eq_true hrb]
      wp_auto
      wp_for_post
      iframe
      iexists (jn + 1)
      have hwk : W64 (jn : Int) + W64 1 = W64 ((jn + 1 : Nat) : Int) := by
        rw [show ((jn + 1 : Nat) : Int) = (jn : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
      rw [hwk]
      iframe
      ipureintro
      omega
    · iapply HΦ
      iexact Hkey

end proof

end github_com.armon.go_chord.examples.chordnet

end Perennial
