/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__revokeExpiredLease.lean` (lease timing S5
stage B, #90, 2026-12-06; the first slice, safety): the own claim's `Load` (`ErrNotPrimary` at 0), the
lessor's `Lookup(lid)` and the lease's `Remaining()`, through the real lessor `lessorOk` exposes (its
reader pool's slot and the lease's, at a thread token's level 0), then the tagged revocation's
`raftRequest`, which is not proved yet: it is blocked on the KV model's claim (ledger 2026-12-06,
"`revokeExpiredLease`: the claim-tagged revocation"). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__revokeExpiredLease
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Lookup
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__Remaining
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
    (hRem : lease.Lease.Remaining.spec (GF := GF) (hG := hG)) :
    EtcdServer.revokeExpiredLease.spec (GF := GF) (hG := hG) := by
  intro s E ρ lg on l ctx cd tok lid
  wp_start as ⟨#Hreq, #Hci, #Hla, #Hlok, Hltr, HRD, #Hid, Htok, Hctx, Hlib, Htk, Hspan, Hst⟩
  ihave #Hlp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave ⟨⟨%eNP, #HNP, #HNPe, -⟩, -⟩ := leaseErrsB $$ Hlp
  iunfold lessorOk at Hlok
  icases Hlok with ⟨%li, %Hli, -, -, -, %lp, %γl, %Hlp', #Hinv, #Hpool, %Hbound⟩
  subst Hli Hlp'
  -- a later credit, for the reader slot's borrow below
  wp_auto_lc 1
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
  -- expired: `_, err := s.raftRequest(ctx, &pb.InternalRaftRequest{LeaseRevoke: ..., LeaseRevokeClaim: claim})`
  sorry -- blocked on the KV model's claim, ledger 2026-12-06

end proof

end EtcdGrove
end Perennial
