/- Lean-first (no Rocq counterpart).

The proof of `localVnode.checkNewSuccessor.spec`: a loop (`continue` after a live successor is
found): the first successor (`firstSuccessor`), its predecessor through the ring's
`LocalTransport` (`GetPredecessor`); on an error, the known successors counted under `vn.mu`
(`knownSuccessors`), then pinged in turn, the dead ones dropped (`dropFirstSuccessor`); otherwise,
if the predecessor is `between` this vnode and its successor and alive, the successors shifted
right with it first, under `vn.mu`, if the first is still `succ` (`succShape_shiftRight`: its head
non-nil, so the flag `started` is true).
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__checkNewSuccessor
public import Chord.Spec.github_com.armon.go_chord.localVnode__firstSuccessor
public import Chord.Spec.github_com.armon.go_chord.localVnode__dropFirstSuccessor
public import Chord.Spec.github_com.armon.go_chord.localVnode__knownSuccessors
public import Chord.Spec.github_com.armon.go_chord.between
public import Chord.Spec.github_com.armon.go_chord.LocalTransport__GetPredecessor
public import Chord.Spec.github_com.armon.go_chord.LocalTransport__Ping
public import Chord.Proof.github_com.armon.go_chord.SuccShift
public import Chord.Proof.github_com.armon.go_chord.NetErr
public import Perennial.Spec.fmt.Errorf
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

theorem localVnode.checkNewSuccessor.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_Errorf : fmt.Errorf.spec (GF := GF) (hG := hG))
    (wp_between : between.spec (GF := GF) (hG := hG))
    (wp_firstSuccessor : localVnode.firstSuccessor.spec (GF := GF) (hG := hG))
    (wp_dropFirstSuccessor : localVnode.dropFirstSuccessor.spec (GF := GF) (hG := hG))
    (wp_knownSuccessors : localVnode.knownSuccessors.spec (GF := GF) (hG := hG))
    (wp_GetPredecessor : LocalTransport.GetPredecessor.spec (GF := GF) (hG := hG))
    (wp_Ping : LocalTransport.Ping.spec (GF := GF) (hG := hG)) :
    localVnode.checkNewSuccessor.spec (GF := GF) (hG := hG) := by
  intro ok lv
  wp_start as ⟨#Hcore, Htok⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.armon.go_chord $$ []
  · iPkgInit
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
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
  ihave HI : (threadTok : IProp GF) $$ [Htok]
  · iexact Htok
  wp_for HI
  ihave Htok : (threadTok : IProp GF) $$ [HI]
  · unfold threadTok threadToks threadToksFrom; iexact HI
  wp_apply (wp_firstSuccessor ok lv r γ) as %succ ⟨#Hsucc, -⟩
  · iframe Hcore Hloc
  (try wp_auto)
  wp_if_destruct
  · -- no successor: an error
    wp_apply (wp_Errorf _ slice.nil [] (DFrac.own 1)) as %e ⟨-, %es, -, He⟩
    · iframe
      isplitl
      · iapply ownSlice_nil
      · iapply fmt.argsOk_of_argsWf; intro ii h; cases h
    (try wp_auto)
    wp_for_post
    (try wp_auto)
    iapply HΦ
    ihave Hok := errorfErr_errOk _ _ _ _ $$ He
    iframe Hok Htok
  iunfold optVnodePtr at Hsucc
  icases Hsucc with (%Hn | #Hsv)
  · exact absurd Hn Hif
  wp_apply (wp_GetPredecessor ok r lt t succ) $$ [Htok] as %ms %err ⟨Htok, #Herr, #Hms⟩
  · iframe Hsh Hsv
    iexact Htok
  (try wp_auto)
  cases err with
  | ok e =>
    (try wp_auto)
    icases Hmu with ⟨%γHmu, #Hmu⟩
    wp_apply wp_Lock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [] as ⟨Hlk, Hinv⟩
    · iframe Hmu
    iunfold vnLockInv at Hinv
    icases Hinv with ⟨%succS, %fingS, %succs, %fings, %lastf, %pred, %stab, %tmr, %started,
      Hsf, Hss, Hff, Hfs, Hlf, Hpr, Hst, Htm, Hg2, %Hinvp, #Hsp, #Hfp, #Hpp⟩
    (try wp_auto)
    wp_apply (wp_knownSuccessors lv succS succs (DFrac.own 1) (DFrac.own 1)) $$ [Hsf Hss] as ⟨Hsf, Hss⟩
    · iframe Hsf Hss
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
    · -- at most one known successor: the error
      wp_for_post
      (try wp_auto)
      iapply HΦ
      iframe Htok Herr
    ihave HJ : (∃ i : w64, "i" ∷ i_ptr ↦ i ∗ "found" ∷ found_ptr ↦ false ∗
        "Htok" ∷ threadTok : IProp GF) $$ [i found Htok]
    · iexists _; iframe
    wp_for HJ
    by_cases hc : sint.Z i < sint.Z (W64 (knownOf succs : Int))
    · simp only [decide_eq_true hc, ↓reduceIte]
      (try wp_auto)
      wp_apply (wp_firstSuccessor ok lv r γ) as %first ⟨#Hfirst, -⟩
      · iframe Hcore Hloc
      (try wp_auto)
      wp_if_destruct
      · wp_apply (wp_Errorf _ slice.nil [] (DFrac.own 1)) as %e2 ⟨-, %es2, -, He2⟩
        · iframe
          isplitl
          · iapply ownSlice_nil
          · iapply fmt.argsOk_of_argsWf; intro ii h; cases h
        (try wp_auto)
        wp_for_post
        (try wp_auto)
        wp_for_post
        (try wp_auto)
        iapply HΦ
        ihave Hok := errorfErr_errOk _ _ _ _ $$ He2
        iframe Hok Htok
      iunfold optVnodePtr at Hfirst
      icases Hfirst with (%Hn | #Hfv)
      · exact absurd Hn Hif
      wp_apply (wp_Ping ok r lt t first) $$ [Htok] as %alive %perr ⟨Htok, -⟩
      · iframe Hlt Hfv
        iexact Htok
      (try wp_auto)
      cases alive
      · (try wp_auto)
        wp_if_destruct
        · wp_apply (wp_Errorf _ slice.nil [] (DFrac.own 1)) as %e2 ⟨-, %es2, -, He2⟩
          · iframe
            isplitl
            · iapply ownSlice_nil
            · iapply fmt.argsOk_of_argsWf; intro ii h; cases h
          (try wp_auto)
          wp_for_post
          (try wp_auto)
          wp_for_post
          (try wp_auto)
          iapply HΦ
          ihave Hok := errorfErr_errOk _ _ _ _ $$ He2
          iframe Hok Htok
        wp_apply (wp_dropFirstSuccessor ok lv first)
        · iframe Hcore Hfv
        (try wp_auto)
        wp_for_post
        iframe
        iexists _
        iframe
      · (try wp_auto)
        wp_for_post
        (try wp_auto)
        wp_for_post
        iframe
    · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      (try wp_auto)
      wp_for_post
      (try wp_auto)
      iapply HΦ
      iframe Htok Herr
  | nil =>
    (try wp_auto)
    iunfold optVnodePtr at Hms
    icases Hms with (%Hmn | #Hmv)
    · subst Hmn
      (try wp_auto)
      wp_for_post
      (try wp_auto)
      iapply HΦ
      iframe Htok
      iapply errOk_nil
    ihave #Hmv' := Hmv
    iunfold vnodePtr at Hmv'
    icases Hmv' with ⟨%mv, %mid, %Hmn, #Hmp, #Hmid, -⟩
    ihave #Hsv' := Hsv
    iunfold vnodePtr at Hsv'
    icases Hsv' with ⟨%sv, %sid, -, #Hsp, #Hsid, -⟩
    ihave #Hvp' := Hvp
    iunfold vnodePtr at Hvp'
    icases Hvp' with ⟨%vv, %vid, -, #Hvvp, #Hvid, -⟩
    simp only [decide_eq_false Hmn, decide_false, Bool.not_false]
    iStructNamed Hmp
    iStructNamed Hsp
    iStructNamed Hvvp
    (try wp_auto)
    wp_apply (wp_between vv.Id' sv.Id' mv.Id' DFrac.discard DFrac.discard DFrac.discard vid sid mid)
      as %b -
    · iframe Hvid Hsid Hmid
    (try wp_auto)
    cases b
    · (try wp_auto)
      wp_for_post
      (try wp_auto)
      iapply HΦ
      iframe Htok
      iapply errOk_nil
    (try wp_auto)
    wp_apply (wp_Ping ok r lt t ms) $$ [Htok] as %alive %perr ⟨Htok, #Hperr⟩
    · iframe Hlt Hmv
      iexact Htok
    (try wp_auto)
    cases alive
    · (try wp_auto)
      wp_for_post
      (try wp_auto)
      iapply HΦ
      iframe Htok Hperr
    cases perr with
    | ok pe =>
      (try wp_auto)
      wp_for_post
      (try wp_auto)
      iapply HΦ
      iframe Htok Hperr
    | nil =>
    (try wp_auto)
    icases Hmu with ⟨%γHmu, #Hmu⟩
    wp_apply wp_Lock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [] as ⟨Hlk, Hinv⟩
    · iframe Hmu
    iunfold vnLockInv at Hinv
    icases Hinv with ⟨%succS, %fingS, %succs, %fings, %lastf, %pred, %stab, %tmr, %started,
      Hsf, Hss, Hff, Hfs, Hlf, Hpr, Hst, Htm, Hg2, %Hinvp, #Hsp, #Hfp, #Hpp⟩
    have Hlen := Hinvp.1
    obtain ⟨s0, Hs0⟩ : ∃ s0, succs[0]? = some s0 := by
      cases succs with
      | nil => simp at Hlen
      | cons a l => exact ⟨a, rfl⟩
    (try wp_auto)
    ihave %Hssl := ownSlice_len $$ Hss
    have h0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z succS.len := by
      have := Hssl.1; constructor <;> word
    rw [ite_eq_left h0]
    wp_apply (wp_load_slice_index succS (sint.Z (W64 0)) succs (DFrac.own 1) s0 h0.1) $$ [Hss] as Hss
    · iframe Hss; ipureintro; simpa using Hs0
    (try wp_auto)
    wp_if_destruct
    · ihave %Hwf := ownSlice_wf $$ Hss
      have hn8 : sint.Z succS.len = 8 := by have := Hssl.1; word
      have hs1 : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z succS.len ∧
          sint.Z succS.len ≤ sint.Z succS.cap := ⟨by word, by word, Hwf.2⟩
      rw [ite_eq_left hs1]
      (try wp_auto)
      have hs2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (succS.len - W64 1) ∧
          sint.Z (succS.len - W64 1) ≤ sint.Z succS.cap := ⟨by word, by word, by word⟩
      rw [ite_eq_left hs2]
      wp_apply (wp_slice_copy_within succS succs (W64 1) succS.len (W64 0) (succS.len - W64 1)
        ⟨by word, by word, by word⟩ ⟨by word, by word, by word⟩) $$ [Hss] as %n ⟨-, Hss⟩
      · iexact Hss
      have e1 : sint.nat succS.len = 8 := by word
      have e2 : sint.nat (succS.len - W64 1) = 7 := by word
      rw [e1, e2]
      rw [ite_eq_left h0]
      wp_apply (wp_store_slice_index succS (sint.Z (W64 0)) _ ms) $$ [Hss] as Hss
      · iframe Hss; ipureintro; simp only [List.length_append, List.length_take, List.length_drop,
          subslice, Hlen]; constructor <;> word
      rw [shiftRight_eq succs ms Hlen]
      subst Hif
      have hhd : succs.head? ≠ some null := by
        rw [List.head?_eq_getElem?, Hs0]; intro h; exact Hif (Option.some.inj h)
      obtain ⟨-, hfl, hl0, hl1, hsh, hst⟩ := Hinvp
      ihave #Hmo : optVnodePtr (GF := GF) ok ms $$ []
      · iunfold optVnodePtr; iright; iexact Hmv
      ihave #Hnew := optPtrs_of_mem (GF := GF) ok succs (ms :: succs.take 7) ms
        (by
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl (List.mem_of_mem_take hx)) $$ Hsp Hmo
      (try wp_auto)
      wp_apply wp_Unlock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
      · iframe Hmu Hlk
        inext
        iunfold vnLockInv
        iexists succS, fingS, ms :: succs.take 7, fings, lastf, pred, stab, tmr, started
        iframe
        isplitr
        · ipureintro
          refine ⟨by simp [Hlen], hfl, hl0, hl1, succShape_shiftRight succs ms 7 Hmn hsh hhd, ?_⟩
          intro hf
          exact absurd (hst hf s0 (List.mem_of_getElem? Hs0)) Hif
        iframe #
      (try wp_auto)
      wp_for_post
      (try wp_auto)
      iapply HΦ
      iframe Htok
      iapply errOk_nil
    · (try wp_auto)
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
      wp_for_post
      (try wp_auto)
      iapply HΦ
      iframe Htok
      iapply errOk_nil

end proof

end github_com.armon.go_chord

end Perennial
