/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__revokeExpiredLease.lean` (lease timing S5
stage B, #90, 2026-12-06; the first slice, safety): the own claim's `Load` (`ErrNotPrimary` at 0), the
lessor's `Lookup(lid)` and the lease's `Remaining()`, through the real lessor `lessorOk` exposes (its
reader pool's slot and the lease's, at a thread token's level 0), then the tagged revocation's
`raftRequest`, through `reqPropOk`'s revocation form (`revokePropOk`, which admits any claim: ledger
2026-12-07). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__revokeExpiredLease
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Lookup
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__Remaining
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposerLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOpsB

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option maxHeartbeats 1600000 in
theorem EtcdServer.revokeExpiredLease.wp_proof [HasExt clockExt]
    (hLk : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (hRem : lease.Lease.Remaining.spec (GF := GF) (hG := hG))
    (hRR0 : EtcdServer.raftRequest.spec (GF := GF) (hG := hG)) :
    EtcdServer.revokeExpiredLease.spec (GF := GF) (hG := hG) := by
  intro s E ρ lg on l ctx cd tok lid
  have hRR := hRR0 s E ρ
  wp_start as ⟨%Hpre, #Hreq, #Hci, #Hla, #Hlok, Hltr, HRD, #Hid, Htok, Hctx, Hlib, Htk, Hspan, Hst⟩
  ihave #Hlp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave ⟨⟨%eNP, #HNP, #HNPe, -⟩, -⟩ := leaseErrsB $$ Hlp
  iunfold lessorOk at Hlok
  icases Hlok with ⟨%li, %Hli, -, -, -, %lp, %γl, %Hlp', #Hinv, #Hpool, %Hbound⟩
  subst Hli Hlp'
  -- a later credit, for the reader slot's borrow below
  -- (#90, ledger 2026-12-08) and one for the expiry revocation's commit, which fires the lease's deposit
  wp_auto_lc 2
  -- `claim := s.leaseClaimMine.Load()`
  wp_apply (srvClaimMine_wp_load s) $$ [] as %claim -
  · iframe #
  (try wp_auto)
  wp_if_destruct
  · -- `if claim == 0 { return lease.ErrNotPrimary }`
    (try wp_auto)
    iapply HΦ
    iframe Hltr HRD Htok
    iright
    iframe HNPe
    ipureintro; intro h; cases h
  -- (#90) the claim is not 0: the revocation is an expiry one (`reqPropOkL`'s second form)
  have Hclaim0 : claim ≠ W64 0 := by
    intro h; apply Hif; first | exact h | (subst h; rfl) | simp [h]
  -- `if l := s.lessor.Lookup(lease.LeaseID(lid)); l == nil || l.Remaining() > 0 { return nil }`:
  -- a reader of the lessor at a lower bound `m`, its slot borrowed from the pool with the thread's
  -- level 0 for the call, the borrow's later stripped by the credit
  icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨H0, Htt⟩
  ihave #Hinv' := Hinv
  iunfold lease.lessorInv at Hinv'
  icases Hinv' with ⟨-, #Hpin, -, #Hrdi⟩
  iapply fupd_wp
  imod lease.lessorLb_get γl ⊤ (fun _ _ => CoPset.mem_full) $$ Hrdi with ⟨%m, #Hmlb⟩
  imod lease.lessorRdPool_borrow γl ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpool H0]
    with ⟨Hrdo, Hback⟩
  · iframe #; iframe
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 Hrdo with Hrdo
  imodintro
  iunfold lease.lessorRdOf at Hrdo
  icases Hrdo with ⟨%lp', #Hpin', Hrd⟩
  ihave %Heq := lease.lessorPin_agree γl lp lp' $$ [$Hpin $Hpin']
  subst Heq
  (try wp_auto)
  wp_apply (hLk lp γl lid m none none) $$ [$Hrd] as %le ⟨Hrd, Hl, -⟩
  · iframe Hinv Hmlb
    rw [show lease.lookupViewW (GF := GF) γl none none = iprop(True) from rfl]; itrivial
  -- the slot back, for the level token
  iapply fupd_wp
  imod Hback $$ [Hrd] with H0
  · iunfold lease.lessorRdOf; iexists lp; iframe Hpin Hrd
  imodintro
  icases Hl with (⟨%Hnull, -⟩ | ⟨#Hlo, -⟩)
  · -- no lease: `return nil`
    subst Hnull
    (try wp_auto)
    iapply HΦ
    ihave Htok := (threadTok_level0 (GF := GF)).2 $$ [$H0 $Htt]
    iframe Hltr HRD Htok
    ileft; ipureintro; rfl
  ihave #Hlo' := Hlo
  iunfold lease.isLeaseObj at Hlo'
  icases Hlo' with ⟨%Hnn, -, -, -⟩
  simp only [Hnn, decide_false]
  (try wp_auto)
  -- `l.Remaining()`, the lease's reader slot at the same level
  wp_apply (hRem γl le none none) $$ [$H0] as %d ⟨H0, -, -⟩
  · iframe #
    isplitr
    · ipureintro; exact Hbound
    isplitl <;> (simp only [lease.expiryFrag, lease.leaseAnchor]; itrivial)
  ihave Htok := (threadTok_level0 (GF := GF)).2 $$ [$H0 $Htt]
  (try wp_auto)
  wp_if_destruct
  · -- `Remaining() > 0`: not expired, `return nil`
    (try wp_auto)
    iapply HΦ
    iframe Hltr HRD Htok
    ileft; ipureintro; rfl
  -- expired: `_, err := s.raftRequest(ctx, &pb.InternalRaftRequest{LeaseRevoke: ..., LeaseRevokeClaim: claim})`,
  -- through `reqPropOk`'s revocation form (auth off: the premise), at any claim (ledger 2026-12-07)
  obtain ⟨hlm, hoff⟩ := Hpre
  (try wp_auto)
  ihave ⟨Hv0, %Hv0nn⟩ := typedPointsto_not_null_dup _ _ _ $$ «$v0»
  iStructNamedSuffix Hv0 "A"
  ipersist IDA
  ihave ⟨Hirr, %Hirrn⟩ := typedPointsto_not_null_dup _ _ _ $$ «$a1»
  iStructNamed Hirr
  ipersist ID
  ipersist Range
  ipersist Put
  ipersist DeleteRange
  ipersist Txn
  ipersist Compaction
  ipersist LeaseGrant
  ipersist LeaseRevoke
  ipersist Alarm
  ipersist LeaseCheckpoint
  ipersist LeaseRevokeClaim
  ipersist LeasePrimary
  ipersist AuthEnable
  ipersist AuthDisable
  ipersist AuthStatus
  ipersist Authenticate
  ipersist AuthUserAdd
  ipersist AuthUserDelete
  ipersist AuthUserGet
  ipersist AuthUserChangePassword
  ipersist AuthUserGrantRole
  ipersist AuthUserRevokeRole
  ipersist AuthUserList
  ipersist AuthRoleList
  ipersist AuthRoleAdd
  ipersist AuthRoleDelete
  ipersist AuthRoleGet
  ipersist AuthRoleGrantPermission
  ipersist AuthRoleRevokePermission
  ipersist ClusterVersionSet
  ipersist ClusterMemberAttrSet
  ipersist DowngradeInfoSet
  ipersist DowngradeVersionTest
  let rq : apply.IRRModel := { irrLeaseRevoke lid with leaseRevokeClaim := claim }
  have Hk : apply.dispatchKind rq = .leaseRevoke := by
    simp [rq, irrLeaseRevoke, apply.dispatchKind, apply.irrEmpty]
  have Hrk : apply.revokeKindOk rq :=
    ⟨Hk, by simp [rq, irrLeaseRevoke, apply.needAdminPermission, apply.irrEmpty],
      by simp [rq, irrLeaseRevoke, apply.noSideEffect, apply.irrEmpty]⟩
  have Hshape : rqShape ρ.kv.lm rq := by
    refine ⟨fun on => ⟨by rw [Hk]; decide, by rw [Hk]; intro h; cases h⟩, fun log hs => ?_⟩
    have hput : apply.putOk log ∧ (mvcc.stateAfter log).length ≤ 2 ^ 62 := by
      unfold rqSmall at hs; rw [Hk] at hs; exact hs
    exact (apply.rqOk_leaseRevoke _ _ _ Hk).2 ⟨hlm, Hrk, hput.1, hput.2⟩
  ihave #HirrNo : irrNoHdrIs «$a1_ptr» rq $$ []
  · iunfold irrNoHdrIs
    simp only [rq, irrLeaseRevoke, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField, apply.leaseRevokeIs]
    isplitr
    · ipureintro; exact Hirrn
    isplitr
    · have h0 : (W64 0 : w64) = 0 := by decide
      rw [h0]; iexact ID
    repeat (isplitr; · first | (iexists _; iframe #; try (ipureintro; first | exact Hv0nn | simp)) | iexact LeaseRevokeClaim)
    iexists _; iframe #; try (ipureintro; first | exact Hv0nn | simp)
  imod monoListLbOwn_nil (GF := GF) E.γs.slog with #HF0
  ihave #HF : srvApi.kvLogLb E.γs [] $$ []
  · iunfold srvApi.kvLogLb; iexact HF0
  imod Hid with Hc
  -- (#90, ledger 2026-12-08) what the commit needs to fire the lease's deposit: the second credit and the
  -- expiry evidence (§10: real time past the lease's promises, from `Remaining() ≤ 0`'s clock reading)
  have hx : rqExpiryId rq = some lid := by
    unfold rqExpiryId
    rw [if_pos (show apply.dispatchKind rq = .leaseRevoke ∧ rq.leaseRevokeClaim ≠ W64 0 from ⟨Hk, Hclaim0⟩)]
    rfl
  ihave #HGe : expiryEvK ρ.kv lid $$ []
  · sorry -- KV-DEP: §10 expiry evidence
  ihave Hev : revokeEvOwn ρ.kv rq $$ [Hlc2]
  · iapply (revokeEvOwn_some ρ.kv rq lid hx).2
    iframe Hlc2 HGe
  wp_apply hRR ctx cd tok «$a1_ptr» rq (fun _ _ => iprop(True)) [] rfl
      (apply.irrDepthOk_of_txnW_none rfl)
      $$ [Hltr HRD Hc Hctx Hlib Htk Hspan Hst Header Hev] as %resp %err ⟨Hltr, HRD, Hres⟩
  · iframe # Hltr HRD Hc Hctx Hlib Htk Hspan Hst
    isplitl [Hev]
    · rw [hoff]
      iunfold reqPropOkM
      try dsimp only
      isplitl
      rotate_left
      · ipureintro; exact attrIdOk_of_kind _ rq (by rw [Hk]; intro hk; cases hk)
      iexists (fun _ => iprop(True))
      isplitl
      · iunfold reqPropOk
        iright; iright; ileft
        iunfold reqPropOkL
        iright
        iframe Hev
        ipureintro; exact ⟨⟨hlm, Hrk⟩, Hclaim0, Hshape, rfl⟩
      ipureintro; rfl
    iexists _; iexact Header
  (try wp_auto)
  icases Hres with (⟨%Herr, -⟩ | ⟨%Hre, #HaE, -⟩)
  · iapply HΦ
    iframe Hltr HRD Htok
    ileft; ipureintro; exact Herr
  · iapply HΦ
    iframe Hltr HRD Htok
    iright
    iframe HaE
    ipureintro; exact Hre.2

end proof

end EtcdGrove
end Perennial
