/- Lean-first (no Rocq counterpart).

The proof of `localVnode.checkPredecessor.spec`: the predecessor read under `vn.mu`, pinged
through the ring's `LocalTransport` (`Ping`), and cleared under `vn.mu` if dead and unchanged.
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__checkPredecessor
public import Chord.Spec.github_com.armon.go_chord.LocalTransport__Ping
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

theorem localVnode.checkPredecessor.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_Ping : LocalTransport.Ping.spec (GF := GF) (hG := hG)) :
    localVnode.checkPredecessor.spec (GF := GF) (hG := hG) := by
  intro ok lv
  wp_start as ⟨#Hcore, Htok⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.armon.go_chord $$ []
  · iPkgInit
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hc2 : (∃ r : Loc, (∃ γ : GName, vnLocalG ok r lv γ) ∗ ∃ lt t : Loc,
      isRingSharedAt ok r lt t : IProp GF) $$ []
  · unfold isVnodeCore vnLocal isRingShared; iexact Hcore
  icases Hc2 with ⟨%r, ⟨%γ, #Hloc⟩, %lt, %t, #Hsh⟩
  ihave #Hloc' : (vnodePtr ok (lv.[localVnode, go!"Vnode"]) ∗ lv.[localVnode, go!"ring"] ↦□ r ∗
      (∃ γm, sync.isMutex γm (lv.[localVnode, go!"mu"]) (vnLockInv ok lv γ)) : IProp GF) $$ []
  · unfold vnLocalG; iexact Hloc
  icases Hloc' with ⟨#Hvp, #Hring, #Hmu⟩
  ihave #Hsh' := Hsh
  iunfold isRingSharedAt at Hsh'
  icases Hsh' with ⟨%cfg, %cv, #Hcfg, #Hcv, %Hcok, #Htr, #Hrmu, #Hlt⟩
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [] as ⟨Hlk, Hinv⟩
  · iframe Hmu
  iunfold vnLockInv at Hinv
  icases Hinv with ⟨%succS, %fingS, %succs, %fings, %lastf, %pred, %stab, %tmr, %started,
    Hsf, Hss, Hff, Hfs, Hlf, Hpr, Hst, Htm, Hg2, %Hinvp, #Hsp, #Hfp, #Hpp⟩
  (try wp_auto)
  wp_apply wp_Unlock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
  · iframe Hmu Hlk
    inext
    iunfold vnLockInv
    iexists succS, fingS, succs, fings, lastf, pred, stab, tmr, started
    iframe
    isplitr
    · ipureintro; exact Hinvp
    iframe #
  (try wp_auto)
  wp_if_destruct
  · -- pred = nil
    (try wp_auto)
    iapply HΦ
    iframe Htok
    iapply errOk_nil
  · iunfold optVnodePtr at Hpp
    icases Hpp with (%Hn | #Hpv)
    · exact absurd Hn Hif
    wp_apply (wp_Ping ok r lt t pred) $$ [Htok] as %res %err ⟨Htok, #Herr⟩
    · iframe Hlt Hpv Htok
    (try wp_auto)
    cases err with
    | ok e =>
      (try wp_auto)
      iapply HΦ
      iframe Htok Herr
    | nil =>
      (try wp_auto)
      cases res
      · (try wp_auto)
        wp_apply wp_Lock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [] as ⟨Hlk, Hinv⟩
        · iframe Hmu
        iunfold vnLockInv at Hinv
        icases Hinv with ⟨%succS', %fingS', %succs', %fings', %lastf', %pred', %stab', %tmr',
          %started', Hsf, Hss, Hff, Hfs, Hlf, Hpr, Hst, Htm, Hg2, %Hinvp', #Hsp', #Hfp', #Hpp'⟩
        (try wp_auto)
        wp_bind (If _ _ _)
        iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ vn_ptr ↦ lv ∗ ∃ np : Loc,
            lv.[localVnode, go!"predecessor"] ↦ np ∗ optVnodePtr ok np))) $$ [Hpr vn]
        · wp_if_destruct
          · (try wp_auto)
            iframe
            iunfold optVnodePtr
            ileft; ipureintro; rfl
          · (try wp_auto)
            iframe
            iexact Hpp'
        iintro %v ⟨%hv, vn, %np, Hpr, #Hnp⟩
        subst hv
        (try wp_auto)
        wp_apply wp_Unlock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
        · iframe Hmu Hlk
          inext
          iunfold vnLockInv
          iexists succS', fingS', succs', fings', lastf', np, stab', tmr', started'
          iframe
          isplitr
          · ipureintro; exact Hinvp'
          iframe #
        (try wp_auto)
        iapply HΦ
        iframe Htok
        iapply errOk_nil
      · (try wp_auto)
        iapply HΦ
        iframe Htok
        iapply errOk_nil

end proof

end github_com.armon.go_chord

end Perennial
