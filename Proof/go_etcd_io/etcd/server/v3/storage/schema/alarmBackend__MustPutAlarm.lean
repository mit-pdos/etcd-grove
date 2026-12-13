/-
Proof of `Spec/.../schema/alarmBackend__MustPutAlarm.lean`: the backend's `BatchTx`, `LockInsideApply`
(the caller's critical-section contract: its hook's triple, then its update), `mustUnsafePutAlarm` (its
put triple: `UnsafePut(Alarm, key, nil)` into a hook bucket, nothing the readers see changes) and the
deferred `Unlock`, which gives the part back idle. Lean-first (alarm-noax, 2026-12-05; as
`membershipBackend.MustDeleteMemberFromBackend`'s).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.alarmBackend__MustPutAlarm
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.alarmBackend__mustUnsafePutAlarm
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBkts

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

theorem schema.alarmBackend.MustPutAlarm.wp_proof
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hMU : schema.alarmBackend.mustUnsafePutAlarm.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) :
    schema.alarmBackend.MustPutAlarm.spec (GF := GF) (hG := hG) := by
  intro abl d P f Pre Q Post bk W m c Pr hbk hhas hal huf
  wp_start as ⟨#Hbe, #Hhk, %Hf, Hcs, Hwt, Hrt, #HB, Hrb, #Hro, HU⟩
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave Hsi : (schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%bka, #HA, #HAb⟩, -⟩
  ihave #Hbk : backend.isBucket bka mvcc.alarmBI $$ []
  · unfold mvcc.alarmBI
    iapply mvcc.bucketIs_isBucket hID hName hSafe $$ [$Hpkg $HAb]
  icases backend.isBackend_b d.γB d.P W P d.be Pr $$ HB with ⟨%t', %rt, %db, %lg', -, -, -, -, -, -, -, -,
    -, -, -, %HPw⟩
  -- the bucket's parameters
  have hRB : d.P.RB mvcc.alarmBI.name = true := schema.kb_RB d _ (by decide)
  have hSB : d.P.SB mvcc.alarmBI.name = false := schema.kb_SB d _ (by decide)
  have hHB : d.P.HB mvcc.alarmBI.name = true := schema.kb_HB d _ (by decide)
  have hname : mvcc.alarmBI.name = go!"alarm" := rfl
  -- the key: the member's encoding, not empty, short
  have hlen0 : 0 < (EtcdPb.alarmMemEnc c).length := EtcdPb.alarmMemEnc_pos c hal
  have hlen1 : (EtcdPb.alarmMemEnc c).length ≤ backend.maxKeySize := by
    have := EtcdPb.alarmMemEnc_le c huf
    unfold backend.maxKeySize; omega
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (hBT d.γB d.P W P Pr d.be) $$ [$Hbpkg $HB] as %t #Ht
  (try wp_auto)
  -- `LockInsideApply()`: the hook's triple from the caller's contract
  iunfold srvApi.csContractA at Hcs
  icases Hcs with ⟨Hpre, Hrun, Hcl⟩
  have hrun : mvcc.api.hookRun (GF := GF) P f Pre Q =
      iprop(□ {{ P ∗ Pre }} (App (Val #f) (Val #())) {{ RET #(); Q }}) := by
    unfold mvcc.api.hookRun; exact if_neg Hf
  rw [hrun]
  iunfold apply.bkRT at Hrt
  icases Hrt with ⟨Hrd, Ho⟩
  wp_apply (hLI d.γB d.P W P Pr d.be t backend.rdOpen DFrac.discard f Pre Q)
    $$ [$Hbpkg $HB $Ht $Ho $Hhk $Hpre Hrun] as ⟨%st, Hl, %Hfree, HW, HQ, HPr, Ho, -⟩
  · iright
    isplitr
    · ipureintro; exact Hf
    iapply backend.hookBL_of_triple $$ Hrun
  ihave HPP := Hcl $$ HQ
  imod HPP with ⟨HP, HPost⟩
  (try wp_auto)
  have hlim := HPw.2.2.1
  have hp0 := Hfree.2.1
  -- the alarm part as the put's `rbPut`
  ihave Hrb : backend.rbPart d.γB (· = mvcc.alarmBI.name) bk $$ [Hrb]
  · rw [hname]; iexact Hrb
  icases backend.batchLocked_rbPart d.γB d.P d.be st (· = mvcc.alarmBI.name) bk $$ [$Hl $Hrb]
    with ⟨Hl, Hrb, %Hag⟩
  have hSa : st.S.lookup mvcc.alarmBI.name = bk.lookup mvcc.alarmBI.name := by
    have h := Hag _ rfl
    rw [backend.rbData_lookup, hRB] at h
    simpa using h
  ihave Hrb : backend.rbPut d.γB d.P mvcc.alarmBI.name st.S $$ [Hrb]
  · rw [schema.rbPut_tracked _ _ _ _ hRB]
    iapply (backend.rbPart_congr _ _ (backend.rbData d.P st.S) bk (fun n hn => Hag n hn)).2 $$ Hrb
  let st1 := st.put mvcc.alarmBI (EtcdPb.alarmMemEnc c) ([] : GoString) false false
  -- `s.mustUnsafePutAlarm(tx, alarm)`: its put triple, the backend's `UnsafePut`
  wp_apply (hMU abl ⟨go.GoType.PointerType backend.batchTxBuffered.ty, #t⟩ m c bka
      iprop(backend.batchLocked d.γB d.P d.be st ∗ backend.rbPut d.γB d.P mvcc.alarmBI.name st.S)
      iprop(backend.batchLocked d.γB d.P d.be st1 ∗ backend.rbPut d.γB d.P mvcc.alarmBI.name st1.S)
      huf) $$ [Hl Hrb]
  · (try iframe #)
    iframe Hl Hrb
    iintro !> %key %val %Φ' !> ⟨#Hk, #Hv, Hl, Hrb⟩ HΦ'
    ihave Hhkp := backend.hkPut_of_not_HK (GF := GF) d.γB d.P mvcc.alarmBI.name
      (EtcdPb.alarmMemEnc c) st.S (schema.kb_HK d _ _ (by decide))
    ihave Hfkp := backend.fkPut_other (GF := GF) d.γB mvcc.alarmBI.name (EtcdPb.alarmMemEnc c)
      (fun h => by unfold backend.fkKey at h; exact absurd h.1 (by decide))
    wp_apply (hUP d.γB d.P W P Pr d.be t st bka mvcc.alarmBI key val (EtcdPb.alarmMemEnc c)
        ([] : GoString) hhas hlen0 hlen1 (by omega) (fun h => absurd h (by rw [hSB]; decide))
        (fun h => by unfold backend.fkKey at h; exact absurd h.1 (by decide))
        (mvcc.KBReal.P_hv_of_ne d (by decide))
      (mvcc.KBReal.P_hw_of_ne d (by decide)) false false
        (_hkc := by decide))
      $$ [$Hbpkg $HB $Ht $Hl $Hbk $Hk $Hv $Hhkp $Hrb $Hfkp] as ⟨Hl, -, Hrb, -⟩
    iapply HΦ'
    iframe Hl
    iExactEq Hrb
    rfl
  iintro ⟨Hl, Hrb⟩
  -- the part of `alarm`, at the entry put
  have hl1 : ∀ n, n = mvcc.alarmBI.name →
      (backend.rbData d.P st1.S).lookup n =
        (apply.bkPut bk mvcc.alarmBI.name (EtcdPb.alarmMemEnc c) []).lookup n := by
    intro n hn
    subst hn
    rw [backend.rbData_lookup, if_pos hRB]
    show (st.S.insert _ ((backend.bktOf st.S _).insert _ _)).lookup _ = _
    unfold apply.bkPut
    rw [GMap.lookup_insert, GMap.lookup_insert]
    unfold backend.bktOf
    rw [hSa]
  ihave Hrb : backend.rbPart d.γB (· = mvcc.alarmBI.name)
      (apply.bkPut bk mvcc.alarmBI.name (EtcdPb.alarmMemEnc c) []) $$ [Hrb]
  · iapply (backend.rbPart_congr _ _ _ _ hl1).1
    rw [← schema.rbPut_tracked (GF := GF) d.γB d.P mvcc.alarmBI.name _ hRB]
    iExactEq Hrb
    rfl
  (try wp_auto)
  -- the deferred `Unlock()`: a write into a hook bucket, nothing the readers see changed
  have hvs : backend.viewSame d.P st1 :=
    mvcc.viewSame_putHB HPw hHB hhas (backend.viewSame_of_freeOk Hfree)
  have hroom : sint.Z st1.pend + d.P.hookMax < 2 ^ 58 := by
    have h2 := HPw.2.2.2.1
    have : sint.Z st1.pend = sint.Z st.pend + 1 := by
      show sint.Z (st.pend + W64 1) = _; word
    omega
  ihave ⟨#Hth, %Hnw⟩ := backend.viewSame_thin d.γB d.P _ hvs
  -- the caller's update of `Pr`, from the session's start to its end (D11 (b) slice 4)
  have hmod := backend.rbAgree_modify (P := d.P) (S := (· = go!"alarm")) (D := st.S) (bk := bk)
    (n := mvcc.alarmBI.name) (fun b => b.insert (EtcdPb.alarmMemEnc c) ([] : GoString)) Hag hRB rfl
  imod (backend.rbUpdS_spend (P := d.P) (S := (· = go!"alarm")) (D0 := st.S) (D1 := st1.S)
    (bk' := (apply.bkPut bk go!"alarm" (EtcdPb.alarmMemEnc c) [])) Hag hmod.1 hmod.2)
    $$ [$HU $HPr] with HPr
  iunfold apply.bkWT at Hwt
  wp_apply (backend.batchTxBuffered.Unlock.spec_freeR hUL d.γB d.P W P Pr d.be t st1 Post (· = mvcc.alarmBI.name) _
      Hfree.2.2.2.2.1 hroom) $$ [$Hbpkg $HB $Ht $Hl $Hwt $Hrb HW HP HPost HPr] as ⟨HPost, Hrb⟩
  · ileft; iframe HW HP HPost Hth HPr; ipureintro; exact Hnw
  (try wp_auto)
  iapply HΦ
  iframe HPost
  isplitl [Hrd Ho]
  · iunfold apply.bkRT; iframe Hrd Ho
  iExactEq Hrb
  rfl

end proof

end EtcdGrove
end Perennial
