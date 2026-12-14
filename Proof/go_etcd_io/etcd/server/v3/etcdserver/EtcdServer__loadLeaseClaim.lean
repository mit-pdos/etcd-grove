/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__loadLeaseClaim.lean` (lease timing S5
stage B, #90, 2026-12-06; the first slice, safety): the backend's claim record
(`schema.ReadLeasePrimaryClaim`, over `claimReadTxV`: `srvClaimLoad_tie`, claim tie step 4 A3), stored into
`leaseClaimLatest` as a fresh read-only `leaseClaim` (or nil), then `leaseDemote` when this member's
claim is not the record's. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__loadLeaseClaim
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseDemote
public import Spec.encoding.binary.bigEndian__Uint64
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClaimKeyTie

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option hygiene false in
/-- The demotion check's leaves: `leaseDemote()`, or nothing; then the return. -/
local macro "load_demote" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply (hD s γk γcl lg on l none γl0 _) $$ [] as -
  all_goals try (first | (iframe #; done) | (iframe #; simp only [lessorEpochO]; itrivial) | (simp only [lessorEpochO]; itrivial))
  (try wp_auto)
  iapply HΦ
  iframe HRT
  rw [← Hcl']
  iexact Hch))

set_option hygiene false in
local macro "load_ret" : tactic => `(tactic| (
  (try wp_auto)
  iapply HΦ
  iframe HRT
  rw [← Hcl']
  iexact Hch))

set_option hygiene false in
/-- After the store: `if mine := s.leaseClaimMine.Load(); mine != 0 && (!ok || index != mine)`. -/
local macro "load_tail" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply (srvClaimMine_wp_load s γcl) $$ [] as %m -
  · iframe #
  (try wp_auto)
  (try wp_if_destruct) <;> (try wp_auto) <;> (try wp_if_destruct) <;> (try wp_auto) <;>
    (try wp_if_destruct) <;> (try wp_auto) <;> (try wp_if_destruct)
  all_goals first | load_demote | load_ret))

set_option maxHeartbeats 2000000 in
theorem EtcdServer.loadLeaseClaim.wp_proof
    (hU : binary.bigEndian.Uint64.spec (GF := GF) (hG := hG))
    (hD : EtcdServer.leaseDemote.spec (GF := GF) (hG := hG)) :
    EtcdServer.loadLeaseClaim.spec (GF := GF) (hG := hG) := by
  intro NX inst s γk γcl lg on l bi RT c γr A₀ v γl0 hv
  -- (`wp_start`'s final `wp_call` would try to unfold `be.ReadTx()`'s method at the interface)
  wp_start_folded as ⟨#Hci, Hch, #Hl, #Hlok, HRT, #HReadTx⟩
  rw [method_unfold (t := go.GoType.PointerType EtcdServer.ty) (m := go!"loadLeaseClaim")]
  wp_call
  ihave #Psch : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  (try wp_auto)
  (try dsimp only)
  wp_apply HReadTx as %rt #Hrt
  (try wp_auto)
  -- (the claim tie's ghost) the record's claim is `A₀`'s (`srvClaimLoad_tie`, claim tie step 4: `v`'s number)
  wp_apply (srvClaimLoad_tie hU rt RT v _ hv) $$ [$HRT] as %index %member %ok ⟨%Hcl, HRT⟩
  · iframe #
  (try wp_auto)
  cases ok with
  | true =>
    -- `wp_auto` allocates the claim (`«$a0_ptr»`)
    (try wp_auto)
    ipersist «$a0»
    have Hcl' : index = srvClaimM γr A₀ := by simpa [claimOf] using Hcl
    cases inst with
    | none =>
      ihave Hch : dghostVar γcl (DFrac.own (1 : Qp).half) c $$ [Hch]
      · iexact Hch
      wp_apply (srvClaimLatest_wp_store s γcl «$a0_ptr» c index) $$ [Hch] as Hch
      · iframe #; iframe Hch; iunfold claimPtrAt; iright; iexists _; iframe «$a0»; ipureintro; rfl
      load_tail
    | some E =>
      -- (#90 S7b, pg36) the install: T3′'s floor raised with the claim (`srvClaimLatest_wp_storeF`)
      ihave ⟨%hE, Hch, #Hainv⟩ : iprop(⌜γcl = E.γcl ∧ uint.Z c ≤ uint.Z (srvClaimM γr A₀)⌝ ∗
          dghostVar γcl (DFrac.own (1 : Qp).half.half) c ∗ srvAppliedInvM s E γr) $$ [Hch]
      · iexact Hch
      ihave #HciE : srvLeaseClaimInv (GF := GF) s E.γcl γk γl0 $$ []
      · rw [← hE.1]; iexact Hci
      ihave HchE : dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c $$ [Hch]
      · rw [← hE.1]; iexact Hch
      wp_apply (srvClaimLatest_wp_storeF s E γr «$a0_ptr» c index (by rw [Hcl']; exact hE.2)) $$ [HchE] as HchE
      · iframe #; iframe HchE; iunfold claimPtrAt; iright; iexists _; iframe «$a0»; ipureintro; rfl
      ihave Hch : dghostVar γcl (DFrac.own (1 : Qp).half.half) index $$ [HchE]
      · rw [hE.1]; iexact HchE
      load_tail
  | false =>
    (try wp_auto)
    have Hcl' : W64 0 = srvClaimM γr A₀ := by simpa [claimOf] using Hcl
    cases inst with
    | none =>
      ihave Hch : dghostVar γcl (DFrac.own (1 : Qp).half) c $$ [Hch]
      · iexact Hch
      wp_apply (srvClaimLatest_wp_store s γcl null c (W64 0)) $$ [Hch] as Hch
      · iframe #; iframe Hch; iunfold claimPtrAt; ileft; ipureintro; exact ⟨rfl, rfl⟩
      load_tail
    | some E =>
      ihave ⟨%hE, Hch, #Hainv⟩ : iprop(⌜γcl = E.γcl ∧ uint.Z c ≤ uint.Z (srvClaimM γr A₀)⌝ ∗
          dghostVar γcl (DFrac.own (1 : Qp).half.half) c ∗ srvAppliedInvM s E γr) $$ [Hch]
      · iexact Hch
      ihave #HciE : srvLeaseClaimInv (GF := GF) s E.γcl γk γl0 $$ []
      · rw [← hE.1]; iexact Hci
      ihave HchE : dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c $$ [Hch]
      · rw [← hE.1]; iexact Hch
      wp_apply (srvClaimLatest_wp_storeF s E γr null c (W64 0) (by rw [Hcl']; exact hE.2)) $$ [HchE] as HchE
      · iframe #; iframe HchE; iunfold claimPtrAt; ileft; ipureintro; exact ⟨rfl, rfl⟩
      ihave Hch : dghostVar γcl (DFrac.own (1 : Qp).half.half) (W64 0) $$ [HchE]
      · rw [hE.1]; iexact HchE
      load_tail

end proof

end EtcdGrove
end Perennial
