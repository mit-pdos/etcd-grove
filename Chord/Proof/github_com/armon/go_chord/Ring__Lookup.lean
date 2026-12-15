/- Lean-first (no Rocq counterpart).

The proof of `Ring.Lookup.spec` (`Chord/Spec/github_com/armon/go_chord/Ring__Lookup.lean`), over its
callees' specs: the key hashed (`sha1.New`, `Write`, `Sum`), the nearest local vnode
(`nearestVnode`), whose `FindSuccessors` answers non-nils then nils (`vnPrefix`); the loop trims the
nils (`nilsuffix_dropLast`) and stops at a non-nil last element, when no nil is left
(`nilsuffix_last_nonnull`).
-/
module

public import Chord.Proof.github_com.armon.go_chord.SuccList
public import Chord.Spec.github_com.armon.go_chord.Ring__Lookup
public import Chord.Spec.github_com.armon.go_chord.Ring__nearestVnode
public import Chord.Spec.github_com.armon.go_chord.localVnode__FindSuccessors
public import Chord.Spec.crypto.sha1.New
public import Chord.Spec.crypto.sha1.digest__Sum
public import Perennial.Spec.crypto.sha1.digest__Write
public import Perennial.Spec.fmt.Errorf
import all Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : Net.NetProtoGS]

theorem Ring.Lookup.wp_proof
    (wp_Errorf : fmt.Errorf.spec (GF := GF) (hG := hG))
    (wp_New : crypto.sha1.New.spec (GF := GF) (hG := hG))
    (wp_Write : crypto.sha1.digest.Write.spec (GF := GF) (hG := hG))
    (wp_Sum : crypto.sha1.digest.Sum.spec (GF := GF) (hG := hG))
    (wp_nearestVnode : Ring.nearestVnode.spec (GF := GF) (hG := hG))
    (wp_FindSuccessors : localVnode.FindSuccessors.spec (GF := GF) (hG := hG)) :
    Ring.Lookup.spec (GF := GF) (hG := hG) := by
  intro ok r n key kb dq Hoff
  wp_start as ⟨#Hring, Hkey, Htok⟩
  unfold isRing
  icases Hring with ⟨%lt, %t, %vsl, %lvs, #Hsh, #Hin, #Hvn, #Hvs, %Hlen, #Hlvs⟩
  unfold isRingSharedAt
  icases Hsh with ⟨%cfg, %cv, #Hcfg, #Hcv, %Hcok, #Htr, #Hmu, #Hlt⟩
  iStructNamed Hcv
  obtain ⟨⟨Hnv, Hns, Hhf, Hdel⟩, Hhb⟩ := Hcok
  wp_auto
  wp_if_destruct
  · wp_apply (wp_Errorf _ slice.nil [] (DFrac.own 1)) as %e -
    · iframe
      isplitl
      · iapply ownSlice_nil
      · iapply fmt.argsOk_of_argsWf; intro ii h; cases h
    iapply HΦ
    iframe
    ileft; ipureintro; intro h; cases h
  rw [Hhf]
  wp_apply wp_New as %d ⟨%v, Hd, %Hv⟩
  wp_apply (wp_Write d v [] key dq kb Hoff Hv) $$ [Hd Hkey] as ⟨%v1, Hd, %Hv1, Hkey⟩
  · iframe
  wp_apply (wp_Sum d v1 ([] ++ kb) slice.nil [] Hoff Hv1) $$ [Hd] as %kh ⟨Hd, Hkh, Hkhcap⟩
  · iframe Hd
    isplitl
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply (wp_nearestVnode ok r vsl lvs kh _ (DFrac.own 1)) $$ [Hkh] as %lv ⟨%Hlv, Hkh⟩
  · iframe Hvn Hvs Hlvs Hkh
    ipureintro; exact Hlen
  ihave #Hlvl := BigSepL.bigSepL_mem Hlv $$ Hlvs
  wp_auto
  wp_apply (wp_FindSuccessors ok lv n kh _ (DFrac.own 1)) $$ [Hkh Htok] as %sl %err ⟨Hkh, Htok, #Herr, Hres⟩
  · iframe Hkh Htok
    unfold isVnodeCore isRingShared isRingSharedAt
    iexists r
    iframe Hlvl
    iexists lt, t, cfg, cv
    iframe Hcfg Hcv Htr Hmu Hlt
    ipureintro; exact ⟨⟨Hnv, Hns, Hhf, Hdel⟩, Hhb⟩
  icases Hres with (%Hne | ⟨%Heq, %ps, Hps, %Hpsn, #Hpre, #Hsort⟩)
  · cases err with
    | nil => exact absurd rfl Hne.1
    | ok e =>
      wp_auto
      iapply HΦ
      iframe
      ileft; ipureintro; exact Hne.1
  subst Heq
  rw [show ([] : List w8) ++ crypto.sha1.sha1 ([] ++ kb) = crypto.sha1.sha1 kb by simp]
  wp_auto
  ipersist Hps
  ihave HI : (∃ (s' : GoSlice) (qs : List Loc), "successors" ∷ successors_ptr ↦ s' ∗
      "#Hs'" ∷ s' ↦*□ qs ∗ "#Hqs" ∷ vnPrefix ok qs ∗ "#Hqo" ∷ ptrsSorted (crypto.sha1.sha1 kb) qs ∗
      "%Hqsn" ∷ ⌜qs.length ≤ sint.nat n⌝ : IProp GF)
      $$ [successors]
  · iexists sl, ps
    iframe successors Hps Hpre Hsort
    ipureintro; exact Hpsn.1
  wp_for HI
  ihave %Hsl := ownSlice_len _ _ _ $$ Hs'
  wp_if_destruct
  · have hb : 0 ≤ sint.Z (s'.len - W64 1) ∧ sint.Z (s'.len - W64 1) < sint.Z s'.len := by word
    simp only [hb, _root_.and_self, ↓reduceIte]
    list_elem qs (sint.nat (s'.len - W64 1)) as q
    wp_apply wp_load_slice_index s' (sint.Z (s'.len - W64 1)) qs _ q hb.1 $$ [] with -
    · iframe Hs'; ipureintro; exact Hq_lookup
    have hidx : sint.nat (s'.len - W64 1) = qs.length - 1 := by word
    rw [hidx] at Hq_lookup
    iunfold vnPrefix at Hqs
    icases Hqs with ⟨%a, %b, %Hab, #Ha⟩
    obtain ⟨Hab, Han, Hbn⟩ := Hab
    by_cases hq : q = null
    · simp only [hq, _root_.decide_true, goose_wp_simp_extra]
      wp_auto
      ihave %Hwf := ownSlice_wf _ _ _ $$ Hs'
      have hb2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (s'.len - W64 1) ∧
          sint.Z (s'.len - W64 1) ≤ sint.Z s'.cap := by word
      simp only [hb2, _root_.and_self, ↓reduceIte]
      wp_auto
      wp_for_post
      obtain ⟨b', Hb', Hb'n⟩ := nilsuffix_dropLast Hab Han Hbn Hq_lookup hq
      ihave Hs3 := (ownSlice_slice (s'.len - W64 1) s'.len s' DFrac.discard qs ⟨by word, by word, by word⟩).1 $$ Hs'
      icases Hs3 with ⟨#Hs3, -⟩
      have htake : qs.take (sint.nat (s'.len - W64 1)) = qs.dropLast := by
        rw [List.dropLast_eq_take, hidx]
      ihave #Hs4 : (slice.slice s' Loc (W64 0) (s'.len - W64 1) ↦*□ qs.dropLast : IProp GF) $$ [Hs3]
      · rw [← htake]; iexact Hs3
      iframe HΦ «$res0» «$res1» Hkey Hd Hkhcap Hkh Htok
      ihave #Hqo2 : ptrsSorted (GF := GF) (crypto.sha1.sha1 kb) qs.dropLast $$ [Hqo]
      · rw [← htake]; iapply ptrsSorted_take $$ Hqo
      iexists slice.slice s' Loc (W64 0) (s'.len - W64 1), qs.dropLast
      iframe successors Hs4 Hqo2
      isplitl
      · iunfold vnPrefix
        iexists a, b'
        isplitl
        · ipureintro; exact ⟨Hb', Han, Hb'n⟩
        · iexact Ha
      · ipureintro
        have := List.length_dropLast (xs := qs)
        omega
    · simp only [hq, decide_false, goose_wp_simp_extra]
      wp_auto
      wp_if_destruct
      · exfalso; word
      have hb0 := nilsuffix_last_nonnull Hab Hbn Hq_lookup hq
      subst hb0
      simp only [List.append_nil] at Hab
      subst Hab
      iapply HΦ
      iframe
      iright
      isplitr
      · ipureintro; rfl
      iexists qs
      iframe Hs' Ha Hqo
      ipureintro
      constructor <;> word
  · wp_if_destruct
    · wp_apply (wp_Errorf _ slice.nil [] (DFrac.own 1)) as %e -
      · iframe
        isplitl
        · iapply ownSlice_nil
        · iapply fmt.argsOk_of_argsWf; intro ii h; cases h
      iapply HΦ
      iframe
      ileft; ipureintro; intro h; cases h
    · exfalso; word
  done

end proof

end github_com.armon.go_chord

end Perennial
