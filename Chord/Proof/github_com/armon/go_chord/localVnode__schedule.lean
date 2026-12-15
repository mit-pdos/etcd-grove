/- Lean-first (no Rocq counterpart).

The proof of `localVnode.schedule.spec`, over its callees' specs, by Löb induction: `schedule` arms
`time.AfterFunc(randStabilize(...), vn.stabilize)` (the callback with a thread token of its own:
`time.AfterFunc.specTok`), whose WP is `stabilize`'s spec from `schedule`'s a later away
(`localVnode.stabilize.specL`): the induction hypothesis. The timer field is written under `vn.mu`.
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__schedule
public import Chord.Spec.github_com.armon.go_chord.localVnode__stabilize
public import Chord.Spec.github_com.armon.go_chord.randStabilize
public import Chord.Spec.time.AfterFuncTok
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

/-- `schedule`'s spec as a proposition, by Löb induction (see the file header). -/
theorem localVnode.scheduleI_holds
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_randStabilize : randStabilize.spec (GF := GF) (hG := hG))
    (wp_AfterFunc : time.AfterFunc.specTok (GF := GF) (hG := hG))
    (wp_stabilizeL : localVnode.stabilize.specL (GF := GF) (hG := hG))
    (ok : VnodeV → Prop) :
    ⊢ localVnode.scheduleI (GF := GF) (hG := hG) ok := by
  iloeb as IH
  iunfold localVnode.scheduleI
  iintro %lv
  imodintro
  wp_start as #Hcore
  ihave #Hstab := wp_stabilizeL ok lv $$ IH
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.armon.go_chord $$ []
  · iPkgInit
  ihave #Hcore' := Hcore
  unfold isVnodeCore isRingShared vnLocal
  icases Hcore' with ⟨%r, ⟨%γ, #Hloc⟩, %lt, %t, #Hsh⟩
  unfold isRingSharedAt
  icases Hsh with ⟨%cfg, %cv, #Hcfg, #Hcv, %Hcok, -⟩
  ihave #Hloc' := Hloc
  unfold vnLocalG
  icases Hloc' with ⟨#Hvp, #Hring, #Hmu⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [] as ⟨Hlk, Hinv⟩
  · iframe Hmu
  iunfold vnLockInv at Hinv
  icases Hinv with ⟨%succS, %fingS, %succs, %fings, %lastf, %pred, %stab, %tmr, %started,
    Hsf, Hss, Hff, Hfs, Hlf, Hpr, Hst, Htm, Hg2, %Hinvp, #Hsp, #Hfp, #Hpp⟩
  (try wp_auto)
  wp_apply (wp_randStabilize cfg cv) as %d -
  · iframe Hcv
  (try wp_auto)
  wp_apply wp_AfterFunc as %tm -
  · iintro Htok
    iapply Hstab $$ [Htok]
    · iframe Hpkg Hcore Htok
    inext
    iintro Htok
    iframe Htok
    ipureintro; exact isPanic_intoVal _
  (try wp_auto)
  wp_apply wp_Unlock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
  · iframe Hmu Hlk
    inext
    iunfold vnLockInv
    iexists succS, fingS, succs, fings, lastf, pred, stab, _, started
    iframe
    isplitr
    · ipureintro; exact Hinvp
    iframe #
  wp_end

theorem localVnode.schedule.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_randStabilize : randStabilize.spec (GF := GF) (hG := hG))
    (wp_AfterFunc : time.AfterFunc.specTok (GF := GF) (hG := hG))
    (wp_stabilizeL : localVnode.stabilize.specL (GF := GF) (hG := hG)) :
    localVnode.schedule.spec (GF := GF) (hG := hG) := by
  intro ok lv
  have h := localVnode.scheduleI_holds wp_Lock wp_Unlock wp_randStabilize wp_AfterFunc wp_stabilizeL ok
  unfold localVnode.scheduleI at h
  iintro %Φ Hpre HΦ
  ihave #H := h
  iapply H $$ Hpre HΦ

end proof

end github_com.armon.go_chord

end Perennial
