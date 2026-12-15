/- Lean-first (no Rocq counterpart).

The proof of `localVnode.stabilize.specL` (`Chord/Spec/github_com/armon/go_chord/localVnode__stabilize.lean`),
over its callees' specs: the timer cleared under `vn.mu`; the shutdown channel read (`shutdownCh`):
if `stopVnodes` made it, one `true` sent (`shutChOk` is a bag of no content) and no reschedule;
otherwise the round (`checkNewSuccessor`, `notifySuccessor`, `fixFingerTable`, `checkPredecessor`,
each error logged: `errOk`), `stabilized` set under `vn.mu`, and the deferred `vn.schedule()`, from
the hypothesis `▷ scheduleI ok`, its later taken off with a credit of the first steps.
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__stabilize
public import Chord.Spec.github_com.armon.go_chord.Ring__shutdownCh
public import Chord.Spec.github_com.armon.go_chord.localVnode__checkNewSuccessor
public import Chord.Spec.github_com.armon.go_chord.localVnode__notifySuccessor
public import Chord.Spec.github_com.armon.go_chord.localVnode__fixFingerTable
public import Chord.Spec.github_com.armon.go_chord.localVnode__checkPredecessor
public import Chord.Spec.log.PrintfOk
public import Perennial.Spec.time.Now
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

theorem localVnode.stabilize.wp_proofL [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.spec (GF := GF) (hG := hG))
    (wp_Printf : log.PrintfOk.spec (GF := GF) (hG := hG))
    (wp_shutdownCh : Ring.shutdownCh.spec (GF := GF) (hG := hG))
    (wp_checkNewSuccessor : localVnode.checkNewSuccessor.spec (GF := GF) (hG := hG))
    (wp_notifySuccessor : localVnode.notifySuccessor.spec (GF := GF) (hG := hG))
    (wp_fixFingerTable : localVnode.fixFingerTable.spec (GF := GF) (hG := hG))
    (wp_checkPredecessor : localVnode.checkPredecessor.spec (GF := GF) (hG := hG)) :
    localVnode.stabilize.specL (GF := GF) (hG := hG) := by
  intro ok lv
  iintro #IH
  wp_start as ⟨#Hcore, Htok⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.armon.go_chord $$ []
  · iPkgInit
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hlog : isPkgInit (PROP := IProp GF) pkg_id.log $$ []
  · iPkgInit
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Hc2 : (∃ r : Loc, (∃ γ : GName, vnLocalG ok r lv γ) ∗ isRingShared ok r : IProp GF) $$ []
  · unfold isVnodeCore vnLocal; iexact Hcore
  icases Hc2 with ⟨%r, ⟨%γ, #Hloc⟩, #Hsh⟩
  ihave #Hloc' : (vnodePtr ok (lv.[localVnode, go!"Vnode"]) ∗ lv.[localVnode, go!"ring"] ↦□ r ∗
      (∃ γm, sync.isMutex γm (lv.[localVnode, go!"mu"]) (vnLockInv ok lv γ)) : IProp GF) $$ []
  · unfold vnLocalG; iexact Hloc
  icases Hloc' with ⟨#Hvp, #Hring, #Hmu⟩
  wp_apply wp_with_defer as %defer defer
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [] as ⟨Hlk, Hinv⟩
  · iframe Hmu
  iunfold vnLockInv at Hinv
  icases Hinv with ⟨%succS, %fingS, %succs, %fings, %lastf, %pred, %stab, %tmr, %started,
    Hsf, Hss, Hff, Hfs, Hlf, Hpr, Hst, Htm, Hg2, %Hinvp, #Hsp, #Hfp, #Hpp⟩
  wp_auto_lc 1
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 IH with #Hsched
  wp_apply wp_Unlock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
  · iframe Hmu Hlk
    inext
    iunfold vnLockInv
    iexists succS, fingS, succs, fings, lastf, pred, stab, _, started
    iframe
    isplitr
    · ipureintro; exact Hinvp
    iframe #
  (try wp_auto)
  wp_apply (wp_shutdownCh ok r) as %sd Hsd
  · iexact Hsh
  wp_if_destruct
  rotate_left
  · icases Hsd with (%Hn | Hsd)
    · exact absurd Hn Hif
    icases (shutChOk_bag _).1 $$ Hsd with ⟨%γs, #Hbag⟩
    wp_apply (wp_bag_send γs _ true (fun _ : Bool => iprop(True : IProp GF))) $$ []
    · iframe Hbag
    (try wp_auto)
    iapply HΦ
    iexact Htok
  wp_apply (wp_checkNewSuccessor ok lv) $$ [Htok] as %e1 ⟨Htok, #He1⟩
  · iframe Htok Hcore
  (try wp_auto)
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝))) $$ [err]
  · cases e1 with
    | nil => wp_auto; ipureintro; rfl
    | ok e =>
      wp_auto
      wp_apply wp_slice_literal (V := GoInterface) [GoInterface.ok e]
      isplitr
      · ipureintro; rfl
      iintro %esl ⟨Hesl, -⟩
      wp_apply (wp_Printf _ _ [GoInterface.ok e] (DFrac.own 1)) $$ [Hesl] as -
      · iframe Hesl
        iapply (errOk_argsOk_s_method _ (by decide) _) $$ He1
      (try wp_auto)
      ipureintro; rfl
  iintro %v %hv
  subst hv
  (try wp_auto)
  wp_apply (wp_notifySuccessor ok lv) $$ [Htok] as %e2 ⟨Htok, #He2⟩
  · iframe Htok Hcore
  (try wp_auto)
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝))) $$ [err]
  · cases e2 with
    | nil => wp_auto; ipureintro; rfl
    | ok e =>
      wp_auto
      wp_apply wp_slice_literal (V := GoInterface) [GoInterface.ok e]
      isplitr
      · ipureintro; rfl
      iintro %esl ⟨Hesl, -⟩
      wp_apply (wp_Printf _ _ [GoInterface.ok e] (DFrac.own 1)) $$ [Hesl] as -
      · iframe Hesl
        iapply (errOk_argsOk_s_method _ (by decide) _) $$ He2
      (try wp_auto)
      ipureintro; rfl
  iintro %v %hv
  subst hv
  (try wp_auto)
  wp_apply (wp_fixFingerTable ok lv) $$ [Htok] as %e3 ⟨Htok, #He3⟩
  · iframe Htok Hcore
  (try wp_auto)
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝))) $$ [err]
  · cases e3 with
    | nil => wp_auto; ipureintro; rfl
    | ok e =>
      wp_auto
      wp_apply wp_slice_literal (V := GoInterface) [GoInterface.ok e]
      isplitr
      · ipureintro; rfl
      iintro %esl ⟨Hesl, -⟩
      wp_apply (wp_Printf _ _ [GoInterface.ok e] (DFrac.own 1)) $$ [Hesl] as -
      · iframe Hesl
        iapply (errOk_argsOk_s_method _ (by decide) _) $$ He3
      (try wp_auto)
      ipureintro; rfl
  iintro %v %hv
  subst hv
  (try wp_auto)
  wp_apply (wp_checkPredecessor ok lv) $$ [Htok] as %e4 ⟨Htok, #He4⟩
  · iframe Htok Hcore
  (try wp_auto)
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝))) $$ [err]
  · cases e4 with
    | nil => wp_auto; ipureintro; rfl
    | ok e =>
      wp_auto
      wp_apply wp_slice_literal (V := GoInterface) [GoInterface.ok e]
      isplitr
      · ipureintro; rfl
      iintro %esl ⟨Hesl, -⟩
      wp_apply (wp_Printf _ _ [GoInterface.ok e] (DFrac.own 1)) $$ [Hesl] as -
      · iframe Hesl
        iapply (errOk_argsOk_s_method _ (by decide) _) $$ He4
      (try wp_auto)
      ipureintro; rfl
  iintro %v %hv
  subst hv
  (try wp_auto)
  wp_apply wp_Lock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [] as ⟨Hlk, Hinv⟩
  · iframe Hmu
  iunfold vnLockInv at Hinv
  icases Hinv with ⟨%succS', %fingS', %succs', %fings', %lastf', %pred', %stab', %tmr', %started',
    Hsf, Hss, Hff, Hfs, Hlf, Hpr, Hst, Htm, Hg2, %Hinvp', #Hsp', #Hfp', #Hpp'⟩
  imod machineClockLb_min with #Hclk
  (try wp_auto)
  wp_apply (wp_Now _) $$ [Hclk] as %now -
  · iframe Hclk
  (try wp_auto)
  wp_apply wp_Unlock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
  · iframe Hmu Hlk
    inext
    iunfold vnLockInv
    iexists succS', fingS', succs', fings', lastf', pred', _, tmr', started'
    iframe
    isplitr
    · ipureintro; exact Hinvp'
    iframe #
  (try wp_auto)
  ihave #Hs1 : iprop({{ isPkgInit (PROP := IProp GF) pkg_id.github_com.armon.go_chord ∗ isVnodeCore ok lv }}
      (App (Val (lv @!! go.GoType.PointerType github_com.armon.go_chord.localVnode.ty @!!
        go!"schedule")) (Val #()))
      {{ RET #(); True }}) $$ []
  · unfold localVnode.scheduleI
    iapply Hsched
  wp_apply Hs1
  · iframe Hcore
  (try wp_auto)
  iapply HΦ
  iexact Htok

end proof

end github_com.armon.go_chord

end Perennial
