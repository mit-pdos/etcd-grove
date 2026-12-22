/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__applySnapshot.lean`. Lean-first (no Rocq
counterpart); the request path's unit 4b (2026-10-13): no snapshot. D22 receiver epochs, S8d
(2026-10-26): a non-empty snapshot, `applySnapshot_walk` (`SnapApplyWalk.lean`) and
`srvSnapApplied_of_walk` (`SnapApplyPost.lean`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__loadLeaseClaim
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseDemote
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__applySnapshot
public import Spec.go_etcd_io.raft.v3.IsEmptySnap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyWalk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyPost
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageLeasesOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRFacts
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__Recover

public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Revoke

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem EtcdServer.applySnapshot.wp_proofEmpty
    (hIES : IsEmptySnap.spec (GF := GF) (hG := hG)) :
    EtcdServer.applySnapshot.specEmpty (GF := GF) (hG := hG) := by
  intro s ep ap
  wp_start as #Hsn
  ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (wp_IsEmptySnap_nil hIES) $$ [$Hrpkg]
  (try wp_auto)
  iapply HΦ
  itrivial

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **`applySnapshot` with a non-empty snapshot, in the server's auth mode** (F9; P6.2, 2026-11-03):
`specSnapM`, from its callees' specs and the auth store's `Recover` (used with auth on, through
`authRecoverOn_glue`): the mode-generic walk (`applySnapshot_walk`) and post
(`srvSnapApplied_of_walk`), then `srvSnapAppliedM` by the mode (`srvSnapAppliedM_of_G`). (R2d'a swap
batch 2, 2026-11-06) The rest buckets opened by `srvRestRp_open` at the image `r0` (the walk takes
the image as an argument; until then `srvRest_open` at the model of `A`). -/
theorem EtcdServer.applySnapshot.wp_proof_snapM
    (hIES : IsEmptySnap.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hLLC : EtcdServer.loadLeaseClaim.spec (GF := GF) (hG := hG))
    (hLD : EtcdServer.leaseDemote.spec (GF := GF) (hG := hG))
    (hRTx : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hrRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hrRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hrUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hGI : raftpb.SnapshotMetadata.GetIndex.spec (GF := GF) (hG := hG))
    (hGT : raftpb.SnapshotMetadata.GetTerm.spec (GF := GF) (hG := hG))
    (hOSB : storage.OpenSnapshotBackend.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hBUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hLR : lease.lessor.Recover.applyDomain (GF := GF) (hG := hG))
    (hGTP : EtcdServer.getTxPostLockInsideApplyHook.spec (GF := GF) (hG := hG))
    (hSTP : backend.backend.SetTxPostLockInsideApplyHook.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hNAB : schema.NewAlarmBackend.spec (GF := GF) (hG := hG))
    (hAR : v3alarm.AlarmStore.Recover.spec (GF := GF) (hG := hG))
    (hNAuB : schema.NewAuthBackend.spec (GF := GF) (hG := hG))
    (hNMB : schema.NewMembershipBackend.spec (GF := GF) (hG := hG))
    (hCSB : membership.RaftCluster.SetBackend.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG))
    (hCRec : membership.RaftCluster.Recover.spec (GF := GF) (hG := hG))
    (hRAP : rafthttp.Transport.RemoveAllPeers.spec (GF := GF) (hG := hG))
    (hAP : rafthttp.Transport.AddPeer.spec (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hMem : membership.RaftCluster.Members.specMem (GF := GF) (hG := hG))
    (hNUA : EtcdServer.NewUberApplier.spec (GF := GF) (hG := hG))
    (hGL : lease.lessor.GetLease.spec (GF := GF) (hG := hG))
    (hAt : lease.lessor.Attach.spec (GF := GF) (hG := hG))
    (hDt : lease.lessor.Detach.spec (GF := GF) (hG := hG))
    (hSRD : lease.lessor.SetRangeDeleter.spec (GF := GF) (hG := hG))
    (hLk : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (hGrant : lease.lessor.Grant.specDomain (GF := GF) (hG := hG))
    (hCk : lease.lessor.Checkpoint.spec (GF := GF) (hG := hG))
    (hTTL : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (hRv : lease.lessor.Revoke.specDomain (GF := GF) (hG := hG))
    (hLead : EtcdServer.Leader.spec (GF := GF) (hG := hG))
    (hTerm : EtcdServer.Term.spec (GF := GF) (hG := hG))
    (hFS : EtcdServer.ForceSnapshot.spec (GF := GF) (hG := hG))
    (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG))
    (hRec : auth.authStore.Recover.spec (GF := GF) (hG := hG))
    (hTODO : traceutil.TODO.spec (GF := GF) (hG := hG))
    -- (R4, 2026-11-07) mvcc's laws (the walk's restore and open, `applySnapshot_walk`)
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    (Hp : mvcc.api.persistent.law (GF := GF)) (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF)) (hOpen : mvcc.api.etcdStorage_open.law (GF := GF))
    (hRest : mvcc.api.backendRest_open.law (GF := GF))
    (hj : mvcc.api.mvccBackend_join.law (GF := GF))
    -- (d6 round (B) B2) the new applier's builders at the new names' channel (`envAus_tie_link`)
    (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    -- (D1, 2026-12-14; ledger "Amendment D1 specSnapM") `specSnapM`'s CI pair predicate, hook predicate, per-generation
    -- lock family, incoming tag and raft-term certificate, and the walk's laws over them at every cluster and tag
    -- (`applySnapshot_walk`'s; defaults: their `metaTMR`/`srvCIP`/`hookSpec` instances)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)]
    (TMt : Cluster → Option Nat → TMFam GF := fun cl _ => @metaTMR _ _ _ _ _ cl)
    (tag0 : Option Nat := none)
    (RtC : Cluster → w64 → w64 → IProp GF := fun _ _ _ => iprop(True))
    (hHk : ∀ (cl : Cluster) (tag : Option Nat), snapHookLaw (GF := GF) (hG := hG) cl (CIPc cl) HkS (TMt cl tag) := by
      exact fun cl _ => snapHookLaw_default cl)
    (hHks : ∀ (cl : Cluster) (tag : Option Nat), snapHooksLaw (GF := GF) (hG := hG) cl (CIPc cl) (TMt cl tag) := by
      exact fun cl _ => snapHooksLaw_default cl)
    (hRl : ∀ (cl : Cluster) (lw : GName) (γr : ReadNames) (E : apply.AEnv GF),
      snapReloadLaw (GF := GF) cl (CIPc cl) (RtC cl) lw γr E := by
      exact fun cl lw γr E => snapReloadLaw_default cl _ lw γr E)
    (hCr : ∀ (cl : Cluster) (tag : Option Nat), snapCreateLaw (GF := GF) cl (TMt cl tag) := by
      exact fun cl _ => snapCreateLaw_default cl)
    (hTMc : ∀ (cl : Cluster) (tag : Option Nat), tmClaimLaw (GF := GF) (TMt cl tag) := by
      exact fun cl _ => metaTMR_claimLaw cl) :
    EtcdServer.applySnapshot.specSnapM (GF := GF) (hG := hG) none (CIPc := CIPc) (HkS := HkS) (TMt := TMt) (tag0 := tag0)
      (RtC := RtC) := by
  · intro hrbw s ep ap sn sv γ ci TM E ρ γr k0 ai at0 dsi nc cfg ss hk hi hcsz d D lgh hkb hdbo hsop hP hmmap hdd tI hmeta st b hle hp al ast lp cl x A r0 hRO A' u hxA hst hnl hbr hlp γp stp γd γt img nt hnt halarm halbi hmbP hmemb memI himg hurl hmsz hvoters hverk γn t c rs dir ps idm hdir hdok hps hlid msi cs0 fg quota wad hbuq hAA' hiA hcl hA' hcatch hleaseI hpre0 hlmk hany hauthI γnc γw q hns rt hrt
    iintro %Φ Hpre HΦ
    icases Hpre with ⟨#Hpkg, Hrtm, #HcpI, #HrtC, #Hsrv, #Hsn, #Hsnap, #Hnc, #Hncb, HwT, Hrcv, Hai, Hat, Hdsi, Hlr, Hbr, Htk, #Hcfg, #Hcfgl, #Hssf, #Hhkf, #Hiss, Hfile, Hpath, #HdfOff, #Hfg, #Hvoff, #Hbh, Hst, Hab, HKV, HRS, #HAlb, #Hlinv, #Hlpf, #Hlrev, #Hkvf, #Him, HCp, #HkSz, #HWP, #Hstpf, #Hsws, #Hsdinv, #Half, #HisAl, #Haustf, #Hclf, #Hirc, #Hclgz, #Hcidc, #Htrf, Htlive, #Hmidf, #Hmembers, Hmsi, Hcs0, Hboot, #Hfgf, #Hfgok, #Hqbf, #Hwadf, #HoSC, HoOh, HauR, #HalA, #HauA, #HleA, #HclA, #Hlcfg, #Hmtc, #Hrcn, #HmetaB⟩
    -- (the claim tie's ghost, ledger 2026-12-07) the rows of the replay arm, and the apply thread's half of the
    -- claim ghost (at the backend's log's claim), lent to the walk's `loadLeaseClaim`
    iunfold srvRestRpM at HRS
    icases HRS with ⟨HRS, Hclh, Htag⟩
    ihave Hclh := (apply.claimHalf_split _ _).1 $$ Hclh
    -- (claim tie step 4) the old backend's claim-key half goes with it
    icases Hclh with ⟨Hclh, -, -, Hle⟩
    -- (ruling 1) the lessor-epoch half rides with it (the walk's)
    icombine Hclh Hle as Hclh
    ihave %hon := isServerM_isOn s γ ci TM E ρ γr (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMs := TMt γr.raft.raft.cl tag0) $$ Hsrv
    -- (the lease-expiry plan's S2–S4, 2026-11-05) a cluster that grants leases restores the image's
    -- records (`Recover` at the lessor's mode, the records `imageLeasesAt_recs`)
    cases hlgE : E.lg
    case true =>
      -- (auth-lease S3a, Draft rev 5 §5) either auth mode, at the mode's table (`appliedTableM
      -- E.authOn`): the image's leased keys' leases live in it (`hnl`), its log plain in the mode
      -- and its grant ids distinct
      ihave #Hsrv3 := Hsrv
      iunfold isServerM at Hsrv3
      icases Hsrv3 with ⟨-, -, -, -, #Hat3, -, -, -⟩
      iunfold srvAtomicsM at Hat3
      icases Hat3 with ⟨-, -, #HkM⟩
      have hnlW : ∀ (k : GoString) (id : w64),
          mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γr.kv A')) !! ⟨k⟩ = some id →
          id ∈ (appliedTableM γr A').ids := hnl
      ihave Hpl0 : |={⊤}=> ⌜(E.lm = .mono → plainLogOn .mono A') ∧
          (E.lm = .revocable → (srvGrantLog A').Nodup)⌝ $$ []
      · ihave #HkO := HkM
        iunfold srvKVInvsU at HkO
        icases HkO with ⟨#HkO, -⟩
        iunfold srvKVInvs at HkO
        icases HkO with ⟨#HkI, -, #HrI, -⟩
        imod kv_log_plainOn γr.raft γr.kv A' $$ HkI HrI HAlb with %Hpl
        imod kv_grantLog_nodup_on γr.raft γr.kv A' $$ HkI HrI HAlb with %Hnd
        imodintro; ipureintro
        refine ⟨fun h => ?_, fun h => Hnd (by rw [← hlmk]; exact h)⟩
        rw [← hlmk, h] at Hpl; exact Hpl
      imod Hpl0 with %Hpl0
      unfold imageLeasesAtM at hleaseI
      -- the apply thread's rest buckets, opened
      ihave ⟨%f0, %Hf0, HRO, HL0, #HGI, #HRq, HEv⟩ := srvRestRpMB_open E γr A r0 $$ HRS
      ihave ⟨%U, HEvU, %HUok⟩ := srvEver_open E A $$ HEv
      have hsI : ∀ X : List w64, srvIds E X = X := fun X => by simp [srvIds, hlgE]
      have eG : srvGrantIf (GF := GF) E = srvGrantable E := by
        unfold srvGrantIf; rw [hlgE]; rfl
      have eQ : srvReqsIf (GF := GF) E (appliedTableM γr A) = srvReqs E (appliedTableM γr A) := by
        unfold srvReqsIf; rw [hlgE]; rfl
      ihave #HGr : srvGrantable E $$ []
      · rw [← eG]; iexact HGI
      ihave #HRq2 : srvReqs E (appliedTableM γr A) $$ []
      · rw [← eQ]; iexact HRq
      iunfold srvGrantable at HGr
      icases HGr with ⟨#HGall, -⟩
      iunfold srvReqs at HRq2
      -- the image's records (`imageLeasesAt_recs`) and their TTLs
      -- (2026-12-09) and the records' TTLs at most `maxLeaseTTL` (`hrecB`, for the lessor's floor)
      obtain ⟨recs, hbe, hperm', hrem0, hge, hrecB, hrecT⟩ :=
        imageLeasesAtT_recs (appliedTableM_nodup γr A') hleaseI
      -- (#90 pg66, S8c's (B), ledger pg65 (R1)) the records' TTLs at the server's TTL pin (`srvWlt`), as at a restart
      -- (`restart_ttlPin` at the image's log `A'`), for `Recover`'s wand
      ihave %hργ : ⌜ρ.rd = γr⌝ $$ []
      · ihave #HsrvR := Hsrv
        iunfold isServerM at HsrvR
        icases HsrvR with ⟨%h, -⟩
        ipureintro; exact h
      ihave #HkOt := HkM
      iunfold srvKVInvsU at HkOt
      icases HkOt with ⟨#HkOt, -⟩
      iunfold srvKVInvs at HkOt
      icases HkOt with ⟨#HkIt, -, #HrIt, -⟩
      imod restart_ttlPin γr A' hpre0 γr.kv.lt.mt rfl recs hperm' hrecT $$ HkIt HrIt HAlb with #HWltRg
      ihave #HWltR : □ (∀ (γl : GName) (id tr : w64), ⌜(id, tr) ∈ recs.map (fun x => (x.1, x.2.1))⌝ -∗
          srvWlt ρ.kv γl id (sint.Z (lease.grantTTL ρ.kv.lt.mt tr))) $$ []
      · imodintro; iExactEq HWltRg; subst hργ; rfl
      obtain ⟨f, hfT, hfb⟩ := hleaseI
      have hnT' : (appliedTableM γr A').ids.Nodup := appliedTableM_nodup γr A'
      have hmodes : E.lm = .mono ∨ E.lm = .revocable := by
        have hc := hlgE
        rw [apply.AEnv.lg_eq] at hc
        revert hc
        cases E.lm
        · intro hc; simp at hc
        · intro _; exact Or.inl rfl
        · intro _; exact Or.inr rfl
      have hpl := Hpl0.1
      have hnd' := Hpl0.2
      -- (S2, F7) a record whose id the lessor had is the applied table's lease, its request the table's
      have hUq : (decide (E.lm = .mono) = true → ∀ u ∈ U, u ∈ srvIds E (appliedTableM γr A).ids) →
          ∀ x ∈ recs, x.1 ∈ U → ∃ q ∈ appliedTableM γr A, q.1 = x.1 ∧
            q.2 = tableReq (appliedTableM γr A') x.1 := by
        intro hmU x hx hxU
        have hxT' : x.1 ∈ (appliedTableM γr A').ids := hperm'.mem_iff.1 (List.mem_map.2 ⟨x, hx, rfl⟩)
        obtain ⟨q, hq, hq1⟩ := List.mem_map.1 hxT'
        refine ⟨q, ?_, hq1, ?_⟩
        · rcases hmodes with hm | hm
          · have hxT : x.1 ∈ (appliedTableM γr A).ids := by
              have := hmU (by simp [hm]) x.1 hxU; rwa [hsI] at this
            obtain ⟨q0, hq0, hq01⟩ := List.mem_map.1 hxT
            have hq0' := appliedTableM_mono_mem γr hAA' (hpl hm) q0 hq0
            have heq := table_eq_of_id hnT' hq0' hq (hq01.trans hq1.symm)
            rw [← heq]; exact hq0
          · exact appliedTableM_rev_mem γr hAA' (hnd' hm) q
              (by rw [hq1]; exact HUok.2 hm x.1 hxU) hq
        · rw [← hq1, tableReq_of_mem hnT' hq]
      have hrmono : decide (E.lm = .mono) = true →
          ∀ id ∈ srvIds E (appliedTableM γr A).ids, id ∈ recs.map (·.1) := by
        intro hm id hid
        rw [hsI] at hid
        exact hperm'.mem_iff.2 (appliedTableM_mono_sub γr hAA' (hpl (of_decide_eq_true hm)) id hid)
      have hrUL : decide (E.lm = .mono) = false →
          ∀ id ∈ recs.map (·.1), id ∈ U → id ∈ srvIds E (appliedTableM γr A).ids := by
        intro hm id hid hU
        rw [hsI]
        have hr : E.lm = .revocable := by
          rcases hmodes with h | h
          · simp [h] at hm
          · exact h
        exact appliedTableM_granted_live γr hAA' (hnd' hr) id (HUok.2 hr id hU) (hperm'.mem_iff.1 hid)
      have hreq : ∀ x ∈ recs, sint.Z (tableReq (appliedTableM γr A') x.1) ≤ sint.Z x.2.1 := by
        intro x hx
        obtain ⟨q, hq, hq1⟩ := List.mem_map.1 (hperm'.mem_iff.1 (List.mem_map.2 ⟨x, hx, rfl⟩))
        rw [← hq1, tableReq_of_mem hnT' hq]
        exact hge x hx q hq hq1
      have hperm : (srvIds E (appliedTableM γr A').ids).Perm (recs.map (·.1)) := by
        rw [hsI]; exact hperm'.symm
      -- the walk's lessor premises
      ihave #HRqs : □ (⌜decide (E.lm = .mono) = true → ∀ u ∈ U, u ∈ srvIds E (appliedTableM γr A).ids⌝ -∗
          [∗list] x ∈ recs, ⌜x.1 ∉ U⌝ ∨
            lease.leaseReqIs (mvcc.api.mvccLeases E.γ) x.1 (tableReq (appliedTableM γr A') x.1)) $$ []
      · iintro !> %hmU
        have key : □ (∀ p : w64 × w64, ⌜p ∈ appliedTableM γr A⌝ -∗
            lease.leaseReqIs (mvcc.api.mvccLeases E.γ) p.1 p.2) ⊢
            [∗list] x ∈ recs, (⌜x.1 ∉ U⌝ ∨
              lease.leaseReqIs (GF := GF) (mvcc.api.mvccLeases E.γ) x.1 (tableReq (appliedTableM γr A') x.1)) := by
          apply BigSepL.bigSepL_intro
          intro k x hk
          refine intuitionistically_elim.trans ?_
          iintro #H
          by_cases hxU : x.1 ∈ U
          · obtain ⟨q, hq, hq1, hq2⟩ := hUq hmU x (List.mem_of_getElem? hk) hxU
            iright
            rw [← hq2, ← hq1]
            iapply H; ipureintro; exact hq
          · ileft; ipureintro; exact hxU
        iapply key
        iexact HRq2
      ihave #HGrs : □ ([∗list] id ∈ recs.map (·.1), lease.leaseGranted (mvcc.api.mvccLeases E.γ) id) $$ []
      · iintro !>
        have key : □ (∀ id : w64, lease.leaseGranted (GF := GF) (mvcc.api.mvccLeases E.γ) id) ⊢
            [∗list] id ∈ recs.map (·.1), lease.leaseGranted (mvcc.api.mvccLeases E.γ) id := by
          apply BigSepL.bigSepL_intro
          intro k x hk
          refine intuitionistically_elim.trans ?_
          iintro #H; iapply H
        iapply key; iexact HGall
      iapply wp_fupd
      iapply (applySnapshot_walk hIES hLg hInfo hLLC hLD hRTx hrRL hrRU hrUR hU64 hGI hGT hOSB hOn hSave hPut hBUR hID hName hSafe Hp hsh hWA hOpen hRest hj s ep ap sn sv γ ci TM E ρ γr ai at0 dsi nc cfg ss hk hi d D lgh hkb hdbo hsop hP hmmap hdd tI hmeta hSB st b hle hp hLR al ast lp cl x A hRO hany hon (fun _ => authRecoverOn_glue hRec) (decide (E.lm = .mono)) recs U
        (tableReq (appliedTableM γr A')) (srvIds E (appliedTableM γr A').ids)
        (srvIds E (appliedTableM γr A).ids) hbe hrmono hrUL (fun _ => hlgE) hreq hperm hrem0 hrecB
        (fun h => by rw [hlgE] at h; cases h)
        (apply.restLeasesWith f0 (srvIds E (appliedTableM γr A).ids) r0) u hxA hbr hGTP hSTP hCIg γp hrbw stp γd γt img nt hnt hNAB hAR halarm halbi hmbP hlp hNAuB A' hauthI hAA' (by intro _ id; rw [hsI]) hiA hst (fun k id h => by rw [hsI]; exact hnlW k id h) hNMB hCSB hmemb hClose hCRec memI himg
        hurl hmsz hvoters (fun h => hverk ((apply.clusterVerIn_restLeasesWith _ _ _).1 h)) hRAP hAP hMID hMem γn t c rs dir ps idm hdir hdok hps hlid hNUA msi cs0 fg quota wad hbuq γnc γw q hAG hTODO hns rt hrt _ hiA hcl rfl (CIP := CIPc γr.raft.raft.cl) (HkS := HkS)
        (TMo := TMt γr.raft.raft.cl tag0) (TMn := (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index'))))
        (RtC := RtC γr.raft.raft.cl) (hHk := hHk _ _) (hHks := hHks _ _) (hRl := hRl _ _ _ _) (hCr := hCr _ _)) $$ [Htag Hclh Hrtm Hrcv HwT Hai Hat Hdsi Hlr Hbr Hfile Hpath Hst Hab HKV HRO HL0 HEvU HCp Htlive Hmsi Hcs0 Hboot HoOh Htk HauR]
      · iframe #
        iframe Htag Hclh Hrtm Hrcv HwT Hai Hat Hdsi Hlr Hbr Hfile Hpath Hst Hab HKV HRO HL0 HEvU HCp Htlive Hmsi Hcs0 Hboot HoOh Htk HauR
        -- (D1 (b)) the walk's raft-term certificate, the spec's
        all_goals first | iexact HrtC | (iintro !>; iexact HrtC)
      iintro !> ⟨Hw, Hrcv, Htk, Hboot, HwT, Hrtm, Hclh⟩
      have hUok' : srvEverOk E A' (U ++ recs.map (·.1)) := by
        refine ⟨fun h => (by rw [hlgE] at h; cases h), fun hr u hu => ?_⟩
        rcases List.mem_append.1 hu with h | h
        · exact srvGrantLog_prefix hAA' u (HUok.2 hr u h)
        · exact appliedTableM_ids_granted γr hpre0 A' u (hperm'.mem_iff.1 h)
      have hbkG := snap_bkG E.authMode γr d.P D A' hany hon hA'.1 f (srvIds E (appliedTableM γr A').ids)
        (by rw [hsI]; exact hfb)
      have hreqT : E.lg = true → ∀ p ∈ appliedTableM γr A', ∃ x ∈ recs, x.1 = p.1 ∧
          tableReq (appliedTableM γr A') x.1 = p.2 := by
        intro _ p hp
        obtain ⟨x, hx, hx1⟩ := List.mem_map.1 (hperm'.mem_iff.2 (List.mem_map.2 ⟨p, hp, rfl⟩))
        exact ⟨x, hx, hx1, by rw [hx1, tableReq_of_mem hnT' hp]⟩
      -- (#90 pg64) the server's minimum lease TTL its KV names' (`isServerM_mt`)
      ihave %hmtE := isServerM_mt s γ ci TM E ρ γr (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMs := TMt γr.raft.raft.cl tag0) $$ Hsrv
      ihave Hpost := (srvSnapApplied_of_walk hAG hGL hAt hDt hSRD hLk hGrant hCk hTTL hRv hMID hLead hTerm hFS hCIg Hp Hr s ep sv hcsz γ ci TM E ρ γr cfg ss hk d D ⟨hP.2.2.1, hP.2.2.2⟩ hmbP.1 halbi.1 hmbP.2.2 al ast lp cl x A hlp γp γt memI γn t c rs idm quota wad A' hxA.1 hAA' (fun k id h => by rw [hsI]; exact hnlW k id h) hA'.2 hcatch hany hon hcl (srvIds E (appliedTableM γr A').ids) recs U
        (tableReq (appliedTableM γr A')) f rfl hUok' hbkG (fun _ => by rw [hmtE]; exact hfT) hreqT (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMo := TMt γr.raft.raft.cl tag0)
        (TMn := (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')))) (hTMc := hTMc _ _)) $$ [Hw Hclh]
      · iframe #
        iframe Hw Hclh
      imod Hpost
      imodintro
      iapply HΦ
      iframe Hrtm Hrcv Htk Hboot HwT
      iapply (srvSnapAppliedM_of_G s ep sv γ ci E ρ γr d A' ss (config.backendPathOf cfg.DataDir') γt γn t c rs idm lp al ast cl hany
        (CIPc γr.raft.raft.cl) HkS (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index'))))
      iexact Hpost
    -- a cluster that grants none (`specSnapM`'s premise until S2–S4): the image's lease bucket
    -- empty, the lessor revocable
    have Hlg0 := hlgE
    -- (review r2 S1) the image's log grants none: its committed log is plain in the mode (auth
    -- off: `kv_log_plain` at the lease mode `.none`; on: `kv_log_plainOn`)
    have hlm0 : γr.kv.lm = .none := by rw [← hlmk]; exact apply.AEnv.lm_of_lg_false hlgE
    ihave #Hsrv4 := Hsrv
    iunfold isServerM at Hsrv4
    icases Hsrv4 with ⟨-, -, -, -, #Hat4, -, -, -⟩
    iunfold srvAtomicsM at Hat4
    icases Hat4 with ⟨-, -, #HkM⟩
    ihave Hnil : |={⊤}=> ⌜(appliedTable γr A').ids = [] ∧ (appliedTableM γr A').ids = [] ∧
        mvcc.LogNoLease (kvModel γr.kv A')⌝ $$ []
    · ihave #HkO := HkM
      iunfold srvKVInvsU at HkO
      icases HkO with ⟨#HkO, -⟩
      iunfold srvKVInvs at HkO
      icases HkO with ⟨#HkI, -, #HrI, -⟩
      imod kv_log_plainOn γr.raft γr.kv A' $$ HkI HrI HAlb with %Hpl
      -- (auth-lease S3a) the lease mode `none` (`E.lg = false`): no leased key
      imod (kvInvOn_log0 γr.raft γr.kv) $$ HkI with %Hl0
      imodintro; ipureintro
      refine ⟨?_, ?_, ?_⟩
      · unfold appliedTable
        rw [hpre0, List.nil_append, kvTableOf_plainOn _ _ _
          (claimMaskFrom_forall (hlm0 ▸ Hpl) (fun _ _ _ hd => absurd rfl hd))]; rfl
      · rw [appliedTableM_true, hpre0, List.nil_append, kvLeasesOn_none _ A' (hlm0 ▸ Hpl)]; rfl
      · unfold kvModel kvFold claimMask
        exact (kvRaftOfOn_restorable _ _ (srvAuthSt0, γr.kv.log0, []) _
          (claimMaskFrom_forall (hlm0 ▸ Hpl) (fun _ _ _ hd => absurd rfl hd)) Hl0).1
    imod Hnil with %Hnil3
    obtain ⟨hTnil, hTnilM, hnl⟩ := Hnil3
    have hleaseI : imageLeasesAt γr d.P D A' := by
      obtain ⟨f, hf, hb⟩ := hleaseI
      refine ⟨f, ?_, ?_⟩
      · exact ⟨leaseTTLsGeReq_of_ids_nil hTnil f, leaseTTLsMt_of_ids_nil hTnil f⟩
      · rw [hb, hTnilM, hTnil]
    have hlease : ((backend.rbData d.P D).lookup go!"lease").getD ∅ = ∅ :=
      imageLeasesAt_nil hTnil hleaseI
    ihave #Hlrev2 : lease.lessorRevocable (mvcc.api.mvccLeases E.γ) $$ []
    · have heq : lease.lessorModeIs (GF := GF) (mvcc.api.mvccLeases E.γ) (decide (E.lm = .mono)) =
          lease.lessorRevocable (mvcc.api.mvccLeases E.γ) := by
        rw [apply.AEnv.lm_of_lg_false hlgE]; rfl
      rw [← heq]; iexact Hlrev
    ihave HRS : E.RO r0 $$ [HRS]
    · rw [← srvRestRpB_false E γr A r0 Hlg0, ← srvRestRpMB_lg_false E γr A r0 Hlg0]; iexact HRS
    have hbe0 : backend.bktEnts (((backend.rbData d.P D).lookup go!"lease").getD ∅) =
        ([] : List (w64 × w64 × w64)).map lease.leaseRecEnc := by
      rw [hlease]
      exact List.eq_nil_of_length_eq_zero ((mvcc.bktEnts_length ∅).trans GMap.map_size_empty)
    have hids : srvIds E (appliedTableM γr A').ids = [] := by simp [srvIds, hlgE]
    have hLr : ([] : List w64) = srvIds E (appliedTableM γr A').ids := hids.symm
    have hnlE : ∀ (k : GoString) (id : w64), mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γr.kv A'))
        !! ⟨k⟩ = some id → id ∈ ([] : List w64) := by
      intro k id h
      rw [mvcc.leaseItemsOf_zero _ (mvcc.stateAfter_leaseZero _ hnl)] at h; simp at h
    have hUok : srvEverOk E A' (([] : List w64) ++ ([] : List (w64 × w64 × w64)).map (·.1)) :=
      ⟨fun _ => rfl, fun _ u hu => by simp at hu⟩
    have hbkG : ∀ n, membership.clusterBkts n ∨ restSet E.authMode n →
        (apply.restLeasesWith (fun _ => 0) (srvIds E (appliedTableM γr A').ids)
          (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A'))).bk.lookup n =
        (<[go!"alarm" := ∅]> (<[go!"lease" := ((backend.rbData d.P D).lookup go!"lease").getD ∅]>
          (backend.rbData d.P D))).lookup n := by
      intro n hn
      rw [hids, apply.restLeasesWith_nil, hlease]
      exact snapRestImgM_bk E.authMode γr d.P D A' hany hon hA'.1 n hn
    -- (#90 pg66) no record: the walk's TTL wand holds vacuously
    ihave #HWltR0 : □ (∀ (γl : GName) (id tr : w64),
        ⌜(id, tr) ∈ ([] : List (w64 × w64 × w64)).map (fun x => (x.1, x.2.1))⌝ -∗
        srvWlt ρ.kv γl id (sint.Z (lease.grantTTL ρ.kv.lt.mt tr))) $$ []
    · iintro !> %_ %_ %_ %hm
      exfalso; simp at hm
    iapply wp_fupd
    iapply (applySnapshot_walk hIES hLg hInfo hLLC hLD hRTx hrRL hrRU hrUR hU64 hGI hGT hOSB hOn hSave hPut hBUR hID hName hSafe Hp hsh hWA hOpen hRest hj s ep ap sn sv γ ci TM E ρ γr ai at0 dsi nc cfg ss hk hi d D lgh hkb hdbo hsop hP hmmap hdd tI hmeta hSB st b hle hp hLR al ast lp cl x A hRO hany hon (fun _ => authRecoverOn_glue hRec) false [] [] (fun _ => 0) [] []
      hbe0 (fun h => by cases h) (by simp) (fun h => by cases h) (by simp) List.Perm.nil (by simp) (by simp)
      (fun _ => ⟨rfl, rfl⟩) r0 u hxA hbr hGTP hSTP hCIg γp hrbw stp γd γt img nt hnt hNAB hAR halarm halbi hmbP hlp hNAuB A' hauthI hAA' (by intro h; rw [hlgE] at h; contradiction) hiA hst hnlE hNMB hCSB hmemb hClose hCRec memI himg hurl hmsz hvoters hverk hRAP hAP hMID hMem γn t c rs dir ps idm hdir hdok hps hlid hNUA msi cs0 fg quota wad hbuq γnc γw q hAG hTODO hns rt hrt _ hiA hcl rfl (CIP := CIPc γr.raft.raft.cl) (HkS := HkS)
        (TMo := TMt γr.raft.raft.cl tag0) (TMn := (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index'))))
        (RtC := RtC γr.raft.raft.cl) (hHk := hHk _ _) (hHks := hHks _ _) (hRl := hRl _ _ _ _) (hCr := hCr _ _)) $$ [Htag Hclh Hrtm Hrcv HwT Hai Hat Hdsi Hlr Hbr Hfile Hpath Hst Hab HKV HRS HCp Htlive Hmsi Hcs0 Hboot HoOh Htk HauR]
    · iframe #
      iframe Htag Hclh Hrtm Hrcv HwT Hai Hat Hdsi Hlr Hbr Hfile Hpath Hst Hab HKV HRS HCp Htlive Hmsi Hcs0 Hboot HoOh Htk HauR
      rw [apply.ltHalf_false E [] hlgE, apply.everOwn_false E [] hlgE]
      simp only [List.map_nil]
      -- (D1 (b)) the walk's raft-term certificate, the spec's (when `iframe #` left it)
      try (isplitr; · first | iexact HrtC | (iintro !>; iexact HrtC))
      isplitr; · itrivial
      isplitr; · itrivial
      isplitr; · iintro !> -; iapply BigSepL.bigSepL_nil; iempintro
      iintro !>; iapply BigSepL.bigSepL_nil; iempintro
    iintro !> ⟨Hw, Hrcv, Htk, Hboot, HwT, Hrtm, Hclh⟩
    ihave Hpost := (srvSnapApplied_of_walk hAG hGL hAt hDt hSRD hLk hGrant hCk hTTL hRv hMID hLead hTerm hFS hCIg Hp Hr s ep sv hcsz γ ci TM E ρ γr cfg ss hk d D ⟨hP.2.2.1, hP.2.2.2⟩ hmbP.1 halbi.1 hmbP.2.2 al ast lp cl x A hlp γp γt memI γn t c rs idm quota wad A' hxA.1 hAA' (fun k id h => by rw [hids]; exact hnlE k id h) hA'.2 hcatch hany hon hcl [] [] [] (fun _ => 0) (fun _ => 0) hLr hUok hbkG
      (fun h => by rw [hlgE] at h; cases h) (fun h => by rw [hlgE] at h; cases h) (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMo := TMt γr.raft.raft.cl tag0)
        (TMn := (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')))) (hTMc := hTMc _ _)) $$ [Hw Hclh]
    · iframe #
      iframe Hw Hclh
      unfold srvGrantIf; rw [hlgE]; simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    imod Hpost
    imodintro
    iapply HΦ
    iframe Hrtm Hrcv Htk Hboot HwT
    iapply (srvSnapAppliedM_of_G s ep sv γ ci E ρ γr d A' ss (config.backendPathOf cfg.DataDir') γt γn t c rs idm lp al ast cl hany
        (CIPc γr.raft.raft.cl) HkS (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index'))))
    iexact Hpost

/-- **`applySnapshot.spec`** (J8b, 2026-11-01): `wp_proofEmpty`, `wp_proof_snapM` (since
2026-11-03; until then the mode-off `wp_proof_snap`). (From 2026-11-24 to 2026-11-27 also
`wp_proofKeep`, the fork's keep guard, since reverted.) -/
theorem EtcdServer.applySnapshot.wp_proof
    (hIES : IsEmptySnap.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hLLC : EtcdServer.loadLeaseClaim.spec (GF := GF) (hG := hG))
    (hLD : EtcdServer.leaseDemote.spec (GF := GF) (hG := hG))
    (hRTx : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hrRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hrRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hrUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hGI : raftpb.SnapshotMetadata.GetIndex.spec (GF := GF) (hG := hG))
    (hGT : raftpb.SnapshotMetadata.GetTerm.spec (GF := GF) (hG := hG))
    (hOSB : storage.OpenSnapshotBackend.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hBUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hLR : lease.lessor.Recover.applyDomain (GF := GF) (hG := hG))
    (hGTP : EtcdServer.getTxPostLockInsideApplyHook.spec (GF := GF) (hG := hG))
    (hSTP : backend.backend.SetTxPostLockInsideApplyHook.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hNAB : schema.NewAlarmBackend.spec (GF := GF) (hG := hG))
    (hAR : v3alarm.AlarmStore.Recover.spec (GF := GF) (hG := hG))
    (hNAuB : schema.NewAuthBackend.spec (GF := GF) (hG := hG))
    (hNMB : schema.NewMembershipBackend.spec (GF := GF) (hG := hG))
    (hCSB : membership.RaftCluster.SetBackend.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG))
    (hCRec : membership.RaftCluster.Recover.spec (GF := GF) (hG := hG))
    (hRAP : rafthttp.Transport.RemoveAllPeers.spec (GF := GF) (hG := hG))
    (hAP : rafthttp.Transport.AddPeer.spec (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hMem : membership.RaftCluster.Members.specMem (GF := GF) (hG := hG))
    (hNUA : EtcdServer.NewUberApplier.spec (GF := GF) (hG := hG))
    (hGL : lease.lessor.GetLease.spec (GF := GF) (hG := hG))
    (hAt : lease.lessor.Attach.spec (GF := GF) (hG := hG))
    (hDt : lease.lessor.Detach.spec (GF := GF) (hG := hG))
    (hSRD : lease.lessor.SetRangeDeleter.spec (GF := GF) (hG := hG))
    (hLk : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (hGrant : lease.lessor.Grant.specDomain (GF := GF) (hG := hG))
    (hCk : lease.lessor.Checkpoint.spec (GF := GF) (hG := hG))
    (hTTL : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (hRv : lease.lessor.Revoke.specDomain (GF := GF) (hG := hG))
    (hLead : EtcdServer.Leader.spec (GF := GF) (hG := hG))
    (hTerm : EtcdServer.Term.spec (GF := GF) (hG := hG))
    (hFS : EtcdServer.ForceSnapshot.spec (GF := GF) (hG := hG))
    (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG))
    (hRec : auth.authStore.Recover.spec (GF := GF) (hG := hG))
    (hTODO : traceutil.TODO.spec (GF := GF) (hG := hG))
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    (Hp : mvcc.api.persistent.law (GF := GF)) (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF)) (hOpen : mvcc.api.etcdStorage_open.law (GF := GF))
    (hRest : mvcc.api.backendRest_open.law (GF := GF))
    (hj : mvcc.api.mvccBackend_join.law (GF := GF))
    (Hr : mvcc.api.mvccState_reachable.law (GF := GF)) :
    EtcdServer.applySnapshot.spec (GF := GF) (hG := hG) :=
  ⟨EtcdServer.applySnapshot.wp_proofEmpty hIES,
    EtcdServer.applySnapshot.wp_proof_snapM hIES hLg hInfo hLLC hLD hRTx hrRL hrRU hrUR hU64 hGI hGT hOSB hOn hSave hPut hBUR hID hName hSafe hSB hLR hGTP hSTP hCIg hNAB hAR hNAuB hNMB hCSB hClose hCRec hRAP hAP hMID hMem hNUA hGL hAt hDt hSRD hLk hGrant hCk hTTL hRv hLead hTerm hFS hAG hRec hTODO Hp hsh hWA hOpen hRest hj Hr⟩

end proof

end EtcdGrove
end Perennial
