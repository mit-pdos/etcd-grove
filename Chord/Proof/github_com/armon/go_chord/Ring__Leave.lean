/- Lean-first (no Rocq counterpart).

The proof of `Ring.Leave.spec` (`Chord/Spec/github_com/armon/go_chord/Ring__Leave.lean`), over its
callees' specs: `stopVnodes`, each vnode's `leave` (a vnode core: its own part and the ring's shared
part), `mergeErrors` of errors it can format, `stopDelegate`.
-/
module

public import Chord.Spec.github_com.armon.go_chord.Ring__Leave
public import Chord.Spec.github_com.armon.go_chord.Ring__stopVnodes
public import Chord.Spec.github_com.armon.go_chord.Ring__stopDelegate
public import Chord.Spec.github_com.armon.go_chord.localVnode__leave
public import Chord.Spec.github_com.armon.go_chord.mergeErrors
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

theorem Ring.Leave.wp_proof
    (wp_stopVnodes : Ring.stopVnodes.spec (GF := GF) (hG := hG))
    (wp_stopDelegate : Ring.stopDelegate.spec (GF := GF) (hG := hG))
    (wp_leave : localVnode.leave.spec (GF := GF) (hG := hG))
    (wp_mergeErrors : mergeErrors.spec (GF := GF) (hG := hG)) :
    Ring.Leave.spec (GF := GF) (hG := hG) := by
  intro ok r
  wp_start as ⟨#Hring, Htok⟩
  unfold isRing
  icases Hring with ⟨%lt, %t, %vsl, %lvs, #Hsh, #Hin, #Hvn, #Hvs, %Hlen, #Hlvs⟩
  wp_auto
  wp_apply (wp_stopVnodes ok r lt t)
  · iexact Hsh
  ihave %Hsl := ownSlice_len _ _ _ $$ Hvs
  ihave HI : (∃ (i : w64) (e : GoInterface) (v : Loc),
      "i" ∷ i_ptr ↦ i ∗ "err" ∷ err_ptr ↦ e ∗ "vn" ∷ vn_ptr ↦ v ∗ "#He" ∷ errOk e ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z vsl.len⌝ : IProp GF) $$ [i err vn]
  · iexists W64 0, interface.nil, _
    iframe
    isplitr
    · iapply errOk_nil
    · ipureintro; word
  wp_for HI
  wp_if_destruct
  · simp only [Hi.1, Hif, and_self, ↓reduceIte]
    list_elem lvs (sint.nat i) as lv
    wp_apply wp_load_slice_index vsl (sint.Z i) lvs _ lv Hi.1 $$ [] with -
    · iframe Hvs; ipureintro; exact Hlv_lookup
    ihave #Hlv := BigSepL.bigSepL_lookup Hlv_lookup $$ Hlvs
    wp_apply (wp_leave ok lv) $$ [Htok] as %e' ⟨Htok, #He'⟩
    · iframe Htok
      unfold isVnodeCore isRingShared
      iexists r
      iframe Hlv
      iexists lt, t
      iexact Hsh
    wp_apply (wp_mergeErrors e e') as %e'' #He''
    · iframe He He'
    wp_for_post
    iframe
    iexists i + W64 1, e'', lv
    iframe
    isplitr
    · iexact He''
    · ipureintro; word
  · wp_apply (wp_stopDelegate ok r lt t)
    · iexact Hsh
    wp_end

end proof

end github_com.armon.go_chord

end Perennial
