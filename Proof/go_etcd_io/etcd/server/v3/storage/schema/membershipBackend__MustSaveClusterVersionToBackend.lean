/-
Proof of `Spec/.../schema/membershipBackend__MustSaveClusterVersionToBackend.lean` (cluster-writers,
2026-12-08): the key `ClusterClusterVersionKeyName` (schema's package fact), the backend's `BatchTx`,
`LockInsideApply` (the caller's critical-section contract: its hook's triple, then its update),
`UnsafePut(Cluster, key, []byte(ver.String()))` (a hook bucket: nothing the readers see changes) and the
deferred `Unlock`, which gives the part back idle. As `MustSaveMemberToBackend`'s proof, without the JSON.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustSaveClusterVersionToBackend
public import Spec.github_com.Masterminds.semver.v3.Version__String
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBkts
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.ApiLaws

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

set_option maxHeartbeats 1000000 in
theorem schema.membershipBackend.MustSaveClusterVersionToBackend.wp_proofClose
    (hStr : semver.Version.String.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) :
    schema.membershipBackend.MustSaveClusterVersionToBackend.specClose (GF := GF) (hG := hG) := by
  intro mb d P f Pre Q Post S bk ver dq x W Pr hS _hbc hc
  wp_start as ⟨#Hbe, #Hhk, %Hf, Hpre, Hrun, Hwt, Hrt, #HB, Hrb, Hver, HU⟩
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hsvpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave Hsi : (schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%bc, #HCl, -⟩, -, -, -, -,
    ⟨%skey, #Hkey, #Hkeyb⟩, -⟩
  ihave #Hkeyb' : (skey ↦*□ apply.clusterVersionKey : IProp GF) $$ []
  · unfold apply.clusterVersionKey; iexact Hkeyb
  ihave #Hbc := schema.cluster_isBucket hID hName hSafe bc $$ [$Hpkg $HCl]
  icases backend.isBackend_b d.γB d.P W P d.be Pr $$ HB with ⟨%t', %rt, %db, %lg', -, -, -, -, -, -, -, -,
    -, -, -, %HPw⟩
  -- the bucket's parameters
  have hRBc : d.P.RB mvcc.clusterBI.name = true := schema.kb_RB d _ (by decide)
  have hSBc : d.P.SB mvcc.clusterBI.name = false := schema.kb_SB d _ (by decide)
  have hHBc : d.P.HB mvcc.clusterBI.name = true := schema.kb_HB d _ (by decide)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (hBT d.γB d.P W P Pr d.be) $$ [$Hbpkg $HB] as %t #Ht
  (try wp_auto)
  -- `LockInsideApply()`: the hook's triple from the caller's contract
  ihave Hrun := mvcc.api.hookRun_lent (GF := GF) P f Pre Q _ Hf $$ Hrun
  iunfold apply.bkRT at Hrt
  icases Hrt with ⟨Hrd, Ho⟩
  wp_apply (hLI d.γB d.P W P Pr d.be t backend.rdOpen DFrac.discard f Pre Q)
    $$ [$Hbpkg $HB $Ht $Ho $Hhk $Hpre Hrun] as ⟨%st, Hl, %Hfree, HW, HQ, HPr, Ho, -⟩
  · iright
    isplitr
    · ipureintro; exact Hf
    iexact Hrun
  (try wp_auto)
  -- `[]byte(ver.String())`
  wp_apply (hStr ver dq x) $$ [$Hsvpkg $Hver] as Hver
  wp_apply wp_string_to_bytes as %vs ⟨Hvs, -⟩
  ipersist Hvs
  (try wp_auto)
  have hlim := HPw.2.2.1
  have hp0 := Hfree.2.1
  -- `UnsafePut(Cluster, ckey, value)`
  icases backend.batchLocked_rbPart d.γB d.P d.be st S bk $$ [$Hl $Hrb] with ⟨Hl, Hrb, %HagS⟩
  icases schema.rbPart_focus d.γB S bk mvcc.clusterBI.name hS $$ Hrb with ⟨Hr, Hback2⟩
  icases backend.batchLocked_rbPart d.γB d.P d.be st (· = mvcc.clusterBI.name) bk $$ [$Hl $Hr]
    with ⟨Hl, Hr, %Hag⟩
  have hSm : st.S.lookup mvcc.clusterBI.name = bk.lookup mvcc.clusterBI.name := by
    have h := Hag _ rfl
    rw [backend.rbData_lookup, hRBc] at h
    simpa using h
  ihave Hr : backend.rbPut d.γB d.P mvcc.clusterBI.name st.S $$ [Hr]
  · rw [schema.rbPut_tracked _ _ _ _ hRBc]
    iapply (backend.rbPart_congr _ _ (backend.rbData d.P st.S) bk (fun n hn => Hag n hn)).2 $$ Hr
  ihave Hhkp := backend.hkPut_of_not_HK (GF := GF) d.γB d.P mvcc.clusterBI.name apply.clusterVersionKey
    st.S (schema.kb_HK d _ _ (by decide))
  ihave Hfkp := backend.fkPut_other (GF := GF) d.γB mvcc.clusterBI.name apply.clusterVersionKey
    (fun h => by unfold backend.fkKey at h; exact absurd h.1 (by decide))
  wp_apply (hUP d.γB d.P W P Pr d.be t st bc mvcc.clusterBI skey vs apply.clusterVersionKey
      (semver.render x) hc (by simp [apply.clusterVersionKey]) (by simp [apply.clusterVersionKey, backend.maxKeySize]) (by omega)
      (fun h => absurd h (by rw [hSBc]; decide))
      (fun h => by unfold backend.fkKey at h; exact absurd h.1 (by decide))
      (mvcc.KBReal.P_hv_of_ne d (by decide))
      (mvcc.KBReal.P_hw_of_ne d (by decide)) false false
      (_hkc := by decide))
    $$ [$Hbpkg $HB $Ht $Hl $Hbc $Hkeyb' $Hvs $Hhkp $Hr $Hfkp] as ⟨-, Hl, -, Hr, -⟩
  -- the part of `cluster`, at the entry put
  let st1 := st.put mvcc.clusterBI apply.clusterVersionKey (semver.render x) false false
  have hl1 : ∀ n, n = mvcc.clusterBI.name →
      (backend.rbData d.P st1.S).lookup n =
        (bk.insert mvcc.clusterBI.name
          (((bk.lookup mvcc.clusterBI.name).getD ∅).insert apply.clusterVersionKey
            (semver.render x))).lookup n := by
    intro n hn
    subst hn
    rw [backend.rbData_lookup, if_pos hRBc]
    show (st.S.insert _ ((backend.bktOf st.S _).insert _ _)).lookup _ = _
    rw [GMap.lookup_insert, GMap.lookup_insert]
    unfold backend.bktOf
    rw [hSm]
  ihave Hr : backend.rbPart d.γB (· = mvcc.clusterBI.name) (bk.insert mvcc.clusterBI.name
      (((bk.lookup mvcc.clusterBI.name).getD ∅).insert apply.clusterVersionKey
        (semver.render x))) $$ [Hr]
  · iapply (backend.rbPart_congr _ _ _ _ hl1).1
    rw [← schema.rbPut_tracked (GF := GF) d.γB d.P mvcc.clusterBI.name _ hRBc]
    iExactEq Hr
    rfl
  ihave Hrb := Hback2 $$ %(((bk.lookup mvcc.clusterBI.name).getD ∅).insert apply.clusterVersionKey
    (semver.render x)) Hr
  (try wp_auto)
  -- the deferred `Unlock()`: a write into a hook bucket, nothing the readers see changed
  have hvs : backend.viewSame d.P st1 :=
    mvcc.viewSame_putHB HPw hHBc hc (backend.viewSame_of_freeOk Hfree)
  have hroom : sint.Z st1.pend + d.P.hookMax < 2 ^ 58 := by
    have h2 := HPw.2.2.2.1
    have : sint.Z st1.pend = sint.Z st.pend + 1 := by
      show sint.Z (st.pend + W64 1) = _; word
    omega
  ihave ⟨#Hth, %Hnw⟩ := backend.viewSame_thin d.γB d.P _ hvs
  -- the caller's update of `Pr`, from the session's start to its end (D11 (b) slice 4)
  have hmod := backend.rbAgree_modify (P := d.P) (S := S) (D := st.S) (bk := bk) (n := mvcc.clusterBI.name)
    (fun b => b.insert apply.clusterVersionKey (semver.render x)) HagS hRBc hS
  -- (D67 lead 24) the installed writer's close, at the lock's raw half and `Pr` (as the member saver's)
  icases backend.batchLocked_rb_split d.γB d.P d.be st1 $$ Hl with ⟨Hrb1, Hback1⟩
  iunfold backend.rbCloseS at HU
  imod HU $$ %(backend.rbData d.P st.S) %(backend.rbData d.P st1.S) %HagS %hmod.1 %hmod.2 HQ HPr Hrb1
    with ⟨HP, HPost, HPr, Hrb1⟩
  ihave Hl := Hback1 $$ Hrb1
  iunfold apply.bkWT at Hwt
  wp_apply (backend.batchTxBuffered.Unlock.spec_freeR hUL d.γB d.P W P Pr d.be t st1 Post S _
      Hfree.2.2.2.2.1 hroom) $$ [$Hbpkg $HB $Ht $Hl $Hwt $Hrb HW HP HPost HPr] as ⟨HPost, Hrb⟩
  · ileft; iframe HW HP HPost Hth HPr; ipureintro; exact Hnw
  (try wp_auto)
  iapply HΦ
  iframe HPost Hver
  isplitl [Hrd Ho]
  · iunfold apply.bkRT; iframe Hrd Ho
  iExactEq Hrb
  rfl

theorem schema.membershipBackend.MustSaveClusterVersionToBackend.ofClose
    (h : schema.membershipBackend.MustSaveClusterVersionToBackend.specClose (GF := GF) (hG := hG)) :
    schema.membershipBackend.MustSaveClusterVersionToBackend.specPlain (GF := GF) (hG := hG) := by
  intro mb d P f Pre Q Post S bk ver dq x W Pr hS hbc hc
  iintro %Φ ⟨#Hpkg, #Hbe, #Hhk, %Hf, Hcs, Hwt, Hrt, #HB, Hrb, Hver, HU⟩ HΦ
  iunfold srvApi.csContractA at Hcs
  icases Hcs with ⟨Hpre, Hrun, Hcl⟩
  iapply (h mb d P f Pre Q Post S bk ver dq x W Pr hS hbc hc) $$ [Hpre Hrun Hcl Hwt Hrt Hrb Hver HU] HΦ
  iframe Hpkg Hbe Hhk Hpre Hrun Hwt Hrt HB Hrb Hver
  isplitr
  · ipureintro; exact Hf
  iunfold backend.rbCloseS
  iintro %v0 %v1 %h0 %h1 %hoff HQ HPr Hrb1
  imod Hcl $$ HQ with ⟨HP, HPost⟩
  iframe HP HPost Hrb1
  iunfold backend.rbUpdS at HU
  iapply HU $$ %v0 %v1 %h0 %h1 %hoff HPr

theorem schema.membershipBackend.MustSaveClusterVersionToBackend.wp_proof
    (hStr : semver.Version.String.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) :
    schema.membershipBackend.MustSaveClusterVersionToBackend.spec (GF := GF) (hG := hG) := by
  have h := schema.membershipBackend.MustSaveClusterVersionToBackend.wp_proofClose hStr hBT hLI hUP hUL hID hName hSafe
  exact ⟨schema.membershipBackend.MustSaveClusterVersionToBackend.ofClose h, h⟩

end proof

end EtcdGrove
end Perennial
