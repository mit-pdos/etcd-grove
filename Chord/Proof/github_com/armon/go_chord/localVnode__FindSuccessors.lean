/- Lean-first (no Rocq counterpart).

The proof of `localVnode.FindSuccessors`: `specS` (`FindSuccessorsI` holds) by Löb induction, the
recursive call through `LocalTransport.FindSuccessors` (`specL`) a later away; `spec` from it.
Under the lock, copies of the successors and fingers and their count; then the immediate successor,
the closest preceding vnodes (the iterator), and the further successors.
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__FindSuccessors
public import Chord.Spec.github_com.armon.go_chord.LocalTransport__FindSuccessors
public import Chord.Spec.github_com.armon.go_chord.localVnode__knownSuccessors
public import Chord.Spec.github_com.armon.go_chord.betweenRightIncl
public import Chord.Spec.github_com.armon.go_chord.closestPreceedingVnodeIterator__init
public import Chord.Spec.github_com.armon.go_chord.closestPreceedingVnodeIterator__Next
public import Chord.Spec.github_com.armon.go_chord.Vnode__String
public import Chord.Spec.log.PrintfOk
public import Perennial.Spec.fmt.Errorf
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Chord.Proof.github_com.armon.go_chord.FindSucDefs
public import Chord.Proof.github_com.armon.go_chord.SuccList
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

theorem localVnode.FindSuccessors.wp_proofS
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_Errorf : fmt.Errorf.spec (GF := GF) (hG := hG))
    (wp_Printf : log.PrintfOk.spec (GF := GF) (hG := hG))
    (wp_known : localVnode.knownSuccessors.spec (GF := GF) (hG := hG))
    (wp_bri : betweenRightIncl.spec (GF := GF) (hG := hG))
    (wp_init : closestPreceedingVnodeIterator.init.spec (GF := GF) (hG := hG))
    (wp_Next : closestPreceedingVnodeIterator.Next.spec (GF := GF) (hG := hG))
    (wp_String : Vnode.String.spec (GF := GF) (hG := hG))
    (wp_LTFS : LocalTransport.FindSuccessors.specL (GF := GF) (hG := hG)) :
    localVnode.FindSuccessors.specS (GF := GF) (hG := hG) := by
  intro ok
  iloeb as IH
  iunfold localVnode.FindSuccessorsI
  iintro %lv %n %key %kb %dq
  imodintro
  wp_start as ⟨#Hcore, Hkey, Htok⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.armon.go_chord $$ []
  · iPkgInit
  ihave %Hsmall := isVnodeCore_small ok lv $$ Hcore
  ihave #Hc2 : (∃ r : Loc, (∃ γ : GName, vnLocalG ok r lv γ) ∗ isRingShared ok r : IProp GF) $$ []
  · unfold isVnodeCore vnLocal; iexact Hcore
  icases Hc2 with ⟨%r, ⟨%γ, #Hloc⟩, #Hsh⟩
  ihave #Hloc' : (vnodePtr ok (lv.[localVnode, go!"Vnode"]) ∗ lv.[localVnode, go!"ring"] ↦□ r ∗
      (∃ γm, sync.isMutex γm (lv.[localVnode, go!"mu"]) (vnLockInv ok lv γ)) : IProp GF) $$ []
  · unfold vnLocalG; iexact Hloc
  icases Hloc' with ⟨#Hvp, #Hring, #Hmu⟩
  ihave #Hsh2 : (∃ lt t : Loc, isRingSharedAt ok r lt t : IProp GF) $$ []
  · unfold isRingShared; iexact Hsh
  icases Hsh2 with ⟨%lt, %t, #Hsat⟩
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [$Hmu] as ⟨Hlk, Hinv⟩
  iunfold vnLockInv at Hinv
  icases Hinv with ⟨%succS, %fingS, %succs, %fings, %lastf, %pred, %stab, %tmr, %started,
    Hsf, Hss, Hff, Hfs, Hlf, Hpr, Hst, Htm, Hg2, %Hinvp, #Hsucc, #Hfp, #Hpp⟩
  ihave #Hsp := succList_opt ok lv succs $$ Hsucc
  wp_auto_lc 1
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 IH with #HI
  ihave %Hsl := ownSlice_len $$ Hss
  ihave %Hfl := ownSlice_len $$ Hfs
  wp_apply (wp_slice_make2 (V := Loc) succS.len) as %cs ⟨Hcs, -⟩
  · ipureintro; exact Hsl.2
  wp_apply (wp_slice_copy cs _ succS succs (DFrac.own 1)) $$ [Hcs Hss] as %c1 ⟨-, Hcs, Hss⟩
  · iframe Hcs Hss
  have hcopy : ∀ (l : List Loc) (m : Nat) (z : Loc), m = l.length →
      l.take (List.replicate m z).length ++ (List.replicate m z).drop l.length = l := by
    intro l m z hm; subst hm; simp
  rw [hcopy succs _ _ (by have := Hsl.1; omega)]
  (try wp_auto)
  wp_apply (wp_slice_make2 (V := Loc) fingS.len) as %cf ⟨Hcf, -⟩
  · ipureintro; exact Hfl.2
  wp_apply (wp_slice_copy cf _ fingS fings (DFrac.own 1)) $$ [Hcf Hfs] as %c2 ⟨-, Hcf, Hfs⟩
  · iframe Hcf Hfs
  rw [hcopy fings _ _ (by have := Hfl.1; omega)]
  (try wp_auto)
  wp_apply (wp_known lv succS succs (DFrac.own 1) (DFrac.own 1)) $$ [Hsf Hss] as ⟨Hsf, Hss⟩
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
  ihave %Hcsl := ownSlice_len $$ Hcs
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  -- `n` out of range: an error
  wp_if_destruct
  · (try wp_auto)
    wp_apply wp_slice_literal (V := GoInterface) [GoInterface.ok (interface.mk go.int #n)]
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_apply (wp_Errorf _ _ [GoInterface.ok (interface.mk go.int #n)] (DFrac.own 1)) $$ [Hasl]
      as %e ⟨-, %s, -, He⟩
    · iframe Hasl
      iapply fmt.argsOk_of_argsWf
      intro ii h; simp at h; subst h; exact argWf_int n
    ihave #Heo := errorfErr_errOk _ _ _ _ $$ He
    (try wp_auto)
    iapply HΦ
    iframe Hkey Htok Heo
    ileft; ipureintro; exact ⟨(by intro h; cases h), rfl⟩
  (try wp_auto)
  wp_if_destruct
  · (try wp_auto)
    wp_apply wp_slice_literal (V := GoInterface) [GoInterface.ok (interface.mk go.int #n)]
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_apply (wp_Errorf _ _ [GoInterface.ok (interface.mk go.int #n)] (DFrac.own 1)) $$ [Hasl]
      as %e ⟨-, %s, -, He⟩
    · iframe Hasl
      iapply fmt.argsOk_of_argsWf
      intro ii h; simp at h; subst h; exact argWf_int n
    ihave #Heo := errorfErr_errOk _ _ _ _ $$ He
    (try wp_auto)
    iapply HΦ
    iframe Hkey Htok Heo
    ileft; ipureintro; exact ⟨(by intro h; cases h), rfl⟩
  have hn1 : 1 ≤ sint.Z n := by word
  have hnl : sint.Z n ≤ sint.Z cs.len := by word
  have hl8 : succs.length = 8 := Hinvp.1
  have hcs8 : sint.Z cs.len = 8 := by have := Hcsl.1; have := Hcsl.2; word
  -- the first successor
  have hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z cs.len := by constructor <;> word
  simp only [hb0, _root_.and_self, ↓reduceIte]
  list_elem succs (sint.nat (W64 0)) as s0
  wp_apply wp_load_slice_index cs (sint.Z (W64 0)) succs _ s0 hb0.1 $$ [Hcs] as Hcs
  · iframe Hcs; ipureintro; exact Hs0_lookup
  wp_if_destruct
  · -- no successor: an error
    (try wp_auto)
    wp_apply (wp_Errorf _ slice.nil [] (DFrac.own 1)) as %e ⟨-, %s, -, He⟩
    · iframe
      isplitl
      · iapply ownSlice_nil
      · iapply fmt.argsOk_of_argsWf; intro ii h; cases h
    ihave #Heo := errorfErr_errOk _ _ _ _ $$ He
    (try wp_auto)
    iapply HΦ
    iframe Hkey Htok Heo
    ileft; ipureintro; exact ⟨(by intro h; cases h), rfl⟩
  ihave #Hs0o := BigSepL.bigSepL_lookup (Φ := fun _ p => optVnodePtr (GF := GF) ok p) Hs0_lookup $$ Hsp
  iunfold optVnodePtr at Hs0o
  icases Hs0o with (%Hn | #Hs0p)
  · exact absurd Hn Hif
  have hs0n : s0 ≠ null := Hif
  have hshape : shapeAB succs := by
    refine succShape_shapeAB Hinvp.2.2.2.2.1 ?_ Hif
    have : sint.nat (W64 0) = 0 := by word
    rw [this] at Hs0_lookup
    rw [List.head?_eq_getElem?]; exact Hs0_lookup
  ihave #Hs0p' := Hs0p
  iunfold vnodePtr at Hs0p'
  icases Hs0p' with ⟨%s0v, %s0id, -, #Hs0v, #Hs0id, -⟩
  ihave #Hvp' := Hvp
  iunfold vnodePtr at Hvp'
  icases Hvp' with ⟨%vv, %vid, -, #Hvv, #Hvid, -⟩
  ihave #HvId : vnodeId (GF := GF) (lv.[localVnode, go!"Vnode"]) vid $$ []
  · unfold vnodeId; iexists vv; iframe Hvv Hvid
  ihave #Hs0Id : vnodeId (GF := GF) s0 s0id $$ []
  · unfold vnodeId; iexists s0v; iframe Hs0v Hs0id
  iStructNamed Hs0v
  iStructNamed Hvv
  (try wp_auto)
  simp only [hb0, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index cs (sint.Z (W64 0)) succs _ s0 hb0.1 $$ [Hcs] as Hcs
  · iframe Hcs; ipureintro; exact Hs0_lookup
  (try wp_auto)
  wp_apply (wp_bri vv.Id' s0v.Id' key DFrac.discard DFrac.discard dq vid s0id kb) $$ [Hkey]
    as ⟨-, -, Hkey⟩
  · iframe Hvid Hs0id Hkey
  have hs0 : sint.nat (W64 0) = 0 := by word
  wp_if_destruct
  · -- the key is the first successor's: the first `n` successors
    ihave %Hcsw := ownSlice_wf $$ Hcs
    simp only [show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z n ∧ sint.Z n ≤ sint.Z cs.cap from
      ⟨by word, by word, by word⟩, ↓reduceIte]
    (try wp_auto)
    icases (ownSlice_slice (V := Loc) (W64 0) n cs (DFrac.own 1) succs ⟨by word, by word, by word⟩).1
      $$ Hcs with ⟨-, Hmid, -⟩
    (try wp_auto)
    iapply HΦ
    iframe Hkey Htok
    isplitr
    · iapply errOk_nil
    iright
    isplitr
    · ipureintro; rfl
    iexists _
    iframe Hmid
    have hsub : subslice (sint.nat (W64 0)) (sint.nat n) succs = succs.take (sint.nat n) := by
      rw [hs0]; simp [subslice]
    rw [hsub]
    isplitr
    · ipureintro
      refine ⟨by simp; omega, by simp; omega, ?_⟩
      intro p hp
      rw [hs0] at Hs0_lookup
      have hn0 : 0 < sint.nat n := by word
      rw [List.head?_take, if_neg (by omega), List.head?_eq_getElem?, Hs0_lookup] at hp
      cases hp; exact hs0n
    isplitr
    · iapply vnPrefix_of_shape ok _ (shapeAB_take hshape _)
      iapply optPtrs_sub ok succs _ (fun p hp => List.mem_of_mem_take hp) $$ Hsp
    · have hk : ringBetweenRI vid s0id kb := Hif
      have hd0 : succs[0]? = some s0 := by rw [hs0] at Hs0_lookup; exact Hs0_lookup
      have h := succList_ptrsSorted (GF := GF) ok lv succs vid s0id kb s0 0 (sint.nat n) hd0 hs0n hk
      simp only [List.drop_zero] at h
      iapply h
      iframe Hsucc HvId Hs0Id
  (try wp_auto)
  ihave %Hcfl := ownSlice_len $$ Hcf
  wp_apply (wp_init cp_ptr _ lv cs cf key) $$ [cp] as Hcp
  · iframe cp
    ipureintro; exact ⟨Hcsl.2, Hcfl.2⟩
  ihave #Hsat' := Hsat
  iunfold isRingSharedAt at Hsat'
  icases Hsat' with ⟨%cfg, %cv, #Hcfgf, #Hcv, %Hcfg, #Htr, #Hrmu, #Hlt⟩
  ihave HL : (∃ _u : Unit, "Hcp" ∷ cpOwn cp_ptr lv key cs cf ∗ "Hkey" ∷ key ↦*{dq} kb ∗ "Hcs" ∷ cs ↦* succs ∗
      "Hcf" ∷ cf ↦* fings ∗ "Htok" ∷ threadTok : IProp GF) $$ [Hcp Hkey Hcs Hcf Htok]
  · iexists ()
    iframe Hcp Hkey Hcs Hcf Htok
  wp_for HL
  (try wp_auto)
  wp_apply (wp_Next ok cp_ptr lv key cs cf kb succs fings dq (DFrac.own 1) (DFrac.own 1))
    $$ [Hcp Hkey Hcs Hcf] as %cl ⟨Hcp, Hkey, Hcs, Hcf, #Hcl⟩
  · iframe Hcore Hcp Hkey Hcs Hcf Hsp Hfp
  wp_if_destruct
  · -- exhausted: the further successors
    wp_for_post
    (try wp_auto)
    have hk8 : knownOf succs ≤ 8 := by have := knownOf_le succs; omega
    ihave HJ : (∃ k : w64, "i" ∷ i_ptr ↦ k ∗ "Hkey" ∷ key ↦*{dq} kb ∗ "Hcs" ∷ cs ↦* succs ∗
        "Htok" ∷ threadTok ∗ "%Hk" ∷ ⌜1 ≤ sint.Z k⌝ : IProp GF) $$ [i Hkey Hcs Htok]
    · iexists _
      iframe i Hkey Hcs Htok
      ipureintro; word
    wp_for HJ
    wp_if_destruct
    · have hkb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z cs.len := by
        have : sint.Z k ≤ sint.Z (W64 (knownOf succs : Int) - n) := Hif
        constructor <;> word
      simp only [hkb, _root_.and_self, ↓reduceIte]
      list_elem succs (sint.nat k) as p
      wp_apply wp_load_slice_index cs (sint.Z k) succs _ p hkb.1 $$ [Hcs] as Hcs
      · iframe Hcs; ipureintro; exact Hp_lookup
      wp_if_destruct
      · -- nil: the next
        (try wp_auto)
        wp_for_post
        iframe
        iexists _
        iframe i Hkey Hcs Htok
        ipureintro; word
      ihave #Hpo := BigSepL.bigSepL_lookup (Φ := fun _ p => optVnodePtr (GF := GF) ok p) Hp_lookup $$ Hsp
      iunfold optVnodePtr at Hpo
      icases Hpo with (%Hn | #Hpp')
      · exact absurd Hn Hif
      have hpn : p ≠ null := Hif
      ihave #Hpp'' := Hpp'
      iunfold vnodePtr at Hpp''
      icases Hpp'' with ⟨%pv, %pid, -, #Hpv, #Hpid, -⟩
      ihave #HpId : vnodeId (GF := GF) p pid $$ []
      · unfold vnodeId; iexists pv; iframe Hpv Hpid
      iStructNamed Hpv
      (try wp_auto)
      simp only [hkb, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index cs (sint.Z k) succs _ p hkb.1 $$ [Hcs] as Hcs
      · iframe Hcs; ipureintro; exact Hp_lookup
      (try wp_auto)
      wp_apply (wp_bri vv.Id' pv.Id' key DFrac.discard DFrac.discard dq vid pid kb) $$ [Hkey]
        as ⟨-, -, Hkey⟩
      · iframe Hvid Hpid Hkey
      wp_if_destruct
      · -- the key is this successor's: from it on, at most `n`
        have hkp : ringBetweenRI vid pid kb := Hif
        have hsortk := fun m => succList_ptrsSorted (GF := GF) ok lv succs vid pid kb p (sint.nat k) m
          Hp_lookup hpn hkp
        ihave %Hcsw := ownSlice_wf $$ Hcs
        simp only [show 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z cs.len ∧ sint.Z cs.len ≤ sint.Z cs.cap from
          ⟨by word, by word, Hcsw.2⟩, ↓reduceIte]
        icases (ownSlice_slice (V := Loc) k cs.len cs (DFrac.own 1) succs ⟨by word, by word, by word⟩).1
          $$ Hcs with ⟨-, Hrem, -⟩
        have hrl : subslice (sint.nat k) (sint.nat cs.len) succs = succs.drop (sint.nat k) := by
          unfold subslice
          rw [List.take_of_length_le (by have := Hcsl.1; omega)]
        rw [hrl]
        have hhead : ∀ q, (succs.drop (sint.nat k)).head? = some q → q ≠ null := by
          intro q hq
          rw [List.head?_drop, Hp_lookup] at hq
          cases hq; exact hpn
        have hsh : shapeAB (succs.drop (sint.nat k)) := shapeAB_drop hshape _
        ihave #Hdrop := optPtrs_sub ok succs (succs.drop (sint.nat k))
          (fun q hq => List.mem_of_mem_drop hq) $$ Hsp
        ihave %Hrl := ownSlice_len $$ Hrem
        (try wp_auto)
        wp_if_destruct
        · -- more than `n`: the first `n`
          ihave %Hrw := ownSlice_wf $$ Hrem
          (try wp_auto)
          have hsl : (slice.slice cs Loc k cs.len).len = cs.len - k := rfl
          have hlt : sint.Z n < sint.Z (cs.len - k) := by rw [← hsl]; exact Hif
          have hcap : sint.Z n ≤ sint.Z (cs.cap - k) := by
            have := Hcsw.2; have := hkb; word
          simp only [hcap, ↓reduceIte]
          icases (ownSlice_slice (V := Loc) (W64 0) n (slice.slice cs Loc k cs.len) (DFrac.own 1)
            (succs.drop (sint.nat k)) ⟨by word, by word, by rw [hsl]; omega⟩).1 $$ Hrem with ⟨-, Hr2, -⟩
          simp only [show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z n from ⟨by word, by word⟩,
            ↓reduceIte]
          (try wp_auto)
          wp_for_post
          (try wp_auto)
          iapply HΦ
          iframe Hkey Htok
          isplitr
          · iapply errOk_nil
          iright
          isplitr
          · ipureintro; rfl
          iexists _
          iframe Hr2
          have hsub : subslice (sint.nat (W64 0)) (sint.nat n) (succs.drop (sint.nat k)) =
              (succs.drop (sint.nat k)).take (sint.nat n) := by
            rw [hs0]; simp [subslice]
          rw [hsub]
          isplitr
          · ipureintro
            have hn8 : sint.nat n ≤ 8 := by word
            have hn0 : 0 < sint.nat n := by word
            refine ⟨by simp; omega, by simp; omega, ?_⟩
            intro q hq
            rw [List.head?_take, if_neg (by omega)] at hq
            exact hhead q hq
          isplitr
          · iapply vnPrefix_of_shape ok _ (shapeAB_take hsh _)
            iapply optPtrs_sub ok _ _ (fun q hq => List.mem_of_mem_take hq) $$ Hdrop
          · iapply (hsortk (sint.nat n))
            iframe Hsucc HvId HpId
        · -- at most `n`: all of them
          (try wp_auto)
          wp_for_post
          (try wp_auto)
          iapply HΦ
          iframe Hkey Htok
          isplitr
          · iapply errOk_nil
          iright
          isplitr
          · ipureintro; rfl
          iexists _
          iframe Hrem
          isplitr
          · ipureintro
            have hle : sint.Z (slice.slice cs Loc k cs.len).len ≤ sint.Z n := by
              show sint.Z (cs.len - k) ≤ sint.Z n; omega
            refine ⟨by rw [Hrl.1]; exact Int.toNat_le_toNat hle, by simp; omega, hhead⟩
          isplitr
          · iapply vnPrefix_of_shape ok _ hsh $$ Hdrop
          · have h := hsortk (succs.drop (sint.nat k)).length
            rw [List.take_length] at h
            iapply h
            iframe Hsucc HvId HpId
      (try wp_auto)
      wp_for_post
      iframe
      iexists _
      iframe i Hkey Hcs Htok
      ipureintro; word
    · -- none: an error
      (try wp_auto)
      wp_apply (wp_Errorf _ slice.nil [] (DFrac.own 1)) as %e ⟨-, %s, -, He⟩
      · iframe
        isplitl
        · iapply ownSlice_nil
        · iapply fmt.argsOk_of_argsWf; intro ii h; cases h
      ihave #Heo := errorfErr_errOk _ _ _ _ $$ He
      (try wp_auto)
      iapply HΦ
      iframe Hkey Htok Heo
      ileft; ipureintro; exact ⟨(by intro h; cases h), rfl⟩
  iunfold optVnodePtr at Hcl
  icases Hcl with (%Hn | #Hclp)
  · exact absurd Hn Hif
  (try wp_auto)
  ihave #Hltfs := wp_LTFS ok r lt t cl n key kb dq $$ HI
  wp_apply Hltfs $$ [Hkey Htok] as %res %err ⟨Hkey, Htok, #Herr, Hres⟩
  · iframe Hsat Hclp Hkey Htok
  icases Hres with (%Hne | ⟨%He, %ps, Hps, %Hpl, #Hpv, #Hpsort⟩)
  · -- it failed: log, and try the next
    cases err with
    | nil => exact absurd rfl Hne
    | ok e =>
    (try wp_auto)
    ihave ⟨%clv, %clid, %Hcl', #Hclv, #Hclid⟩ := vnodePtr_small ok Hsmall cl $$ Hclp
    wp_apply (wp_String cl clv clid Hcl'.2) as %str -
    · iframe Hclv Hclid
    (try wp_auto)
    wp_apply wp_slice_literal (V := GoInterface)
      [GoInterface.ok (interface.mk go.string #str), GoInterface.ok e]
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    ihave #Hlog : isPkgInit (PROP := IProp GF) pkg_id.log $$ []
    · iPkgInit
    wp_apply (wp_Printf _ _ [GoInterface.ok (interface.mk go.string #str), GoInterface.ok e] (DFrac.own 1))
      $$ [Hasl] as -
    · iframe Hasl
      iapply (strErr_argsOk_ss _ (by decide) str (GoInterface.ok e)) $$ Herr
    (try wp_auto)
    wp_for_post
    iframe
    iexists ()
    iframe Hcp Hkey Hcs Hcf Htok
  · -- an answer
    subst He
    (try wp_auto)
    wp_for_post
    (try wp_auto)
    iapply HΦ
    iframe Hkey Htok
    isplitr
    · iapply errOk_nil
    iright
    isplitr
    · ipureintro; rfl
    iexists ps
    iframe Hps Hpv Hpsort
    ipureintro
    have hsu : sint.nat n = uint.nat n := by word
    have hn8 : sint.nat n ≤ 8 := by word
    refine ⟨by omega, by omega, Hpl.2⟩


/-- `FindSuccessors`' spec, from `specS` (dropping the non-nil first pointer). -/
theorem localVnode.FindSuccessors.wp_proof (h : localVnode.FindSuccessors.specS (GF := GF) (hG := hG)) :
    localVnode.FindSuccessors.spec (GF := GF) (hG := hG) := by
  intro ok lv n key kb dq
  iintro %Φ Hpre HΦ
  ihave #HI : localVnode.FindSuccessorsI (GF := GF) ok $$ []
  · iapply (h ok)
  iunfold localVnode.FindSuccessorsI at HI
  iapply HI $$ Hpre
  inext
  iintro %sl %err ⟨Hkey, Htok, #He, Hres⟩
  iapply HΦ
  iframe Hkey Htok He
  icases Hres with (%Hn | ⟨%He2, %ps, Hps, %Hpl, #Hpv, #Hpsort⟩)
  · ileft; ipureintro; exact Hn
  · iright
    isplitr
    · ipureintro; exact He2
    iexists ps
    iframe Hps Hpv Hpsort
    ipureintro; exact ⟨Hpl.1, Hpl.2.1⟩

end proof

end github_com.armon.go_chord

end Perennial
