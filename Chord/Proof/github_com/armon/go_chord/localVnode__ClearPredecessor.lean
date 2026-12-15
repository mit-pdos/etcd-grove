/- Lean-first (no Rocq counterpart).

The proof of `localVnode.ClearPredecessor.spec`: under `vn.mu` (`vnLockInv`), the predecessor set
to nil if it names `p` (by `Vnode.String`; nil is a predecessor the invariant allows); the delegate
is nil (`Ring.invokeDelegate`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__ClearPredecessor
public import Chord.Spec.github_com.armon.go_chord.Ring__invokeDelegate
public import Chord.Spec.github_com.armon.go_chord.Vnode__String
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
import all Chord.Proof.github_com.armon.go_chord.Api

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

theorem localVnode.ClearPredecessor.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_String : Vnode.String.spec (GF := GF) (hG := hG))
    (wp_invokeDelegate : Ring.invokeDelegate.spec (GF := GF) (hG := hG)) :
    localVnode.ClearPredecessor.spec (GF := GF) (hG := hG) := by
  intro ok lv p
  wp_start as ⟨#Hcore, #Hp⟩
  ihave #Hcore' := Hcore
  unfold isVnodeCore vnLocal vnLocalG
  icases Hcore' with ⟨%r, ⟨%γ, #Hvp, #Hring, #Hmu⟩, #Hsh⟩
  ihave #Hsh' := Hsh
  unfold isRingShared isRingSharedAt isLocalTr isTCPOut
  icases Hsh' with ⟨%lt, %t, %cfg, %cv, #Hcfg, -, -, -, -, %lm, -, -, ⟨%sock, %tmo, %mi, -, -, -, -, -, -, %Hsmall⟩, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  (try wp_auto)
  wp_if_destruct
  · iapply HΦ; itrivial
  iunfold optVnodePtr at Hp
  icases Hp with (%Hpn | #Hpv)
  · exact absurd Hpn Hif
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [] as ⟨Hlk, Hinv⟩
  · iframe Hmu
  iunfold vnLockInv at Hinv
  icases Hinv with ⟨%succS, %fingS, %succs, %fings, %lastf, %pred, %stab, %tmr, %started,
    Hsf, Hss, Hff, Hfs, Hlf, Hpr, Hst, Htm, Hg2, %Hinvp, #Hsp, #Hfp, #Hpp⟩
  (try wp_auto)
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(∃ b : Bool, ⌜v = #b⌝ ∗ old_ptr ↦ pred ∗ p_ptr ↦ p))) $$ [old p]
  · ihave #Hpp' := Hpp
    iunfold optVnodePtr at Hpp'
    icases Hpp' with (%Hn | #Hpv')
    · subst Hn
      wp_auto
      iexists false
      iframe
      ipureintro; rfl
    iunfold vnodePtr at Hpv'
    icases Hpv' with ⟨%v1, %id1, %Hnn1, #Hv1, #Hid1, %Hok1⟩
    ihave #Hpv2 := Hpv
    iunfold vnodePtr at Hpv2
    icases Hpv2 with ⟨%v2, %id2, %Hnn2, #Hv2, #Hid2, %Hok2⟩
    have h1 := (Hsmall _ Hok1).1
    have h2 := (Hsmall _ Hok2).1
    simp only at h1 h2
    wp_if_destruct
    · iexists false; iframe; ipureintro; rfl
    · wp_apply (wp_String pred v1 id1 (by omega)) as %s1 -
      · iframe Hv1 Hid1
      wp_apply (wp_String p v2 id2 (by omega)) as %s2 -
      · iframe Hv2 Hid2
      iexists (decide (s1 = s2))
      iframe
      ipureintro; rfl
  iintro %v ⟨%b, %Hv, old, p⟩
  subst Hv
  cases b
  · wp_auto
    wp_apply wp_Unlock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
    · iframe Hmu Hlk
      inext
      iunfold vnLockInv
      iexists succS, fingS, succs, fings, lastf, pred, stab, tmr, started
      iframe
      isplitr
      · ipureintro; exact Hinvp
      iframe Hsp Hfp
      iexact Hpp
    (try wp_auto)
    iapply HΦ; itrivial
  · wp_auto
    wp_apply wp_Unlock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
    · iframe Hmu Hlk
      inext
      iunfold vnLockInv
      iexists succS, fingS, succs, fings, lastf, null, stab, tmr, started
      iframe
      isplitr
      · ipureintro; exact Hinvp
      iframe Hsp Hfp
      iunfold optVnodePtr; ileft; ipureintro; rfl
    (try wp_auto)
    wp_apply wp_invokeDelegate ok r as %c -
    · unfold isRingShared isRingSharedAt isLocalTr isTCPOut
      iexact Hsh
    (try wp_auto)
    iapply HΦ; itrivial

end proof

end github_com.armon.go_chord

end Perennial
