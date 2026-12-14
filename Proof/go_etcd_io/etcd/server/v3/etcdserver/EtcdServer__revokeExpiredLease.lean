/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__revokeExpiredLease.lean` (lease timing S5
stage B, #90, 2026-12-06; the first slice, safety): the own claim's `Load` (`ErrNotPrimary` at 0), the
lessor's `Expired(lid)` (lease-fix5, 2026-12-08: until then `Lookup(lid)` and the lease's `Remaining()`
outside the lock), through the real lessor `lessorOk` exposes (its reader pool's slot, at a thread
token's level 0, and the pool's loan, which `Expired` also takes for the lease's expiry slot:
`notes/lease-fix5-race.md`, "Levels"), then the tagged revocation's
`raftRequest`, through `reqPropOk`'s revocation form (`revokePropOk`, which admits any claim: ledger
2026-12-07). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__revokeExpiredLease
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Expired
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposerLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOpsB
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeTie
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseCloseLemmas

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
theorem EtcdServer.revokeExpiredLease.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hExp : lease.lessor.Expired.spec (GF := GF) (hG := hG))
    (hRR0 : EtcdServer.raftRequest.spec (GF := GF) (hG := hG)) :
    EtcdServer.revokeExpiredLease.spec (GF := GF) (hG := hG) := by
  intro s E ρ lg on l ctx cd tok lid NX
  have hRR := hRR0 s E ρ
  wp_start as ⟨%Hpre, #Hreq, #Hci, #Hla, #Hlok, Hltr, HRD, #Hid, Htok, Hctx, Hlib, Htk, Hspan, Hst⟩
  ihave #Hlp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave ⟨⟨%eNP, #HNP, #HNPe, -⟩, -⟩ := leaseErrsB $$ Hlp
  iunfold lessorOk at Hlok
  icases Hlok with ⟨%li, %Hli, -, -, -, %lp, %γl0, %Hlp', -, -, %Hbound⟩
  subst Hli Hlp'
  -- a later credit, for the reader slot's borrow below
  -- (#90, ledger 2026-12-08) and one for the expiry revocation's commit, which fires the lease's deposit;
  -- (#90 r44) and one for `Expired`'s seal mint; (#90 pg102) and two for the close (`promisesPast_of_seal`: the
  -- epoch start's pin read, and `promisesPastUpTo_mint`)
  wp_auto_lc 5
  -- `claim := s.leaseClaimMine.Load()`
  wp_apply (srvClaimMine_wp_load s E.γcl) $$ [] as %claim #Htie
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
  -- (#90, from `lease-kvswitch`) the claim is not 0: the revocation is an expiry one (`reqPropOkL`'s second form)
  have Hclaim0 : claim ≠ W64 0 := by
    intro h; apply Hif; first | exact h | (subst h; rfl) | simp [h]
  -- (#90 r46, ledger 2026-12-09 r46) the own claim's tie: the server's lessor (`lessorOk`'s, by the field), at the
  -- tie's name `γl`, with its reader pool, its epoch at least the claim
  iunfold claimMineTie at Htie
  icases Htie with (%Hz | ⟨%lpT, %γl, %Hγl0, #HlT, #Hinv, #Hpool, #HcLb, #Hpins, #Hlnx⟩)
  · exact absurd Hz Hclaim0
  ihave %HlEq := typedPointsto_agree_wand _ _ _ _ _ $$ Hla HlT
  have hlpT : lp = lpT := by
    simp only [lease.lessorIface, interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq] at HlEq
    exact go.intoVal_inj HlEq.2
  subst hlpT
  -- `if !s.lessor.Expired(lease.LeaseID(lid)) { return nil }` (lease-fix5): a reader of the lessor at
  -- a lower bound `m`, its slot borrowed from the pool with the thread's level 0 (`levelTok 0`, the
  -- spec's) for the call, the borrow's later stripped by the credit
  irename Htok => H0
  ihave #Hinv' := Hinv
  iunfold lease.lessorInv at Hinv'
  icases Hinv' with ⟨-, #Hpin, -, #Hrdi⟩
  iapply fupd_wp
  imod lease.lessorLb_get γl ⊤ (fun _ _ => CoPset.mem_full) $$ Hrdi with ⟨%m, #Hmlb⟩
  imod lease.lessorRdPool_borrowLoan γl ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpool H0]
    with ⟨Hrdo, Hloan⟩
  · iframe #; iframe
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 Hrdo with Hrdo
  imodintro
  iunfold lease.lessorRdOf at Hrdo
  icases Hrdo with ⟨%lp', #Hpin', Hrd⟩
  ihave %Heq := lease.lessorPin_agree γl lp lp' $$ [$Hpin $Hpin']
  subst Heq
  -- `Expired` takes the loan too: its `expired()` borrows the lease's expiry slot with it (the thread's
  -- one level-0 token is the lessor pool's; `notes/lease-fix5-race.md`, "Levels")
  (try wp_auto)
  -- (#90 r46) `Expired`'s epoch bound: the claim (the tie's `epochLb`)
  -- (nx, D1) at the lessor's no-expiry bit (the tie's), `false` in a revocable deployment with auth off
  have hNxF : lease.nxOf ρ.kv.lm ρ.kv.au = false := by
    have h1 : ρ.kv.lm = .revocable := Hpre.1
    (rw [h1, Hpre.2]) <;> rfl
  have hnx0 : lease.lessorNx (GF := GF) γl (lease.nxOf ρ.kv.lm ρ.kv.au) ⊢ lease.lessorNx γl false := by
    rw [hNxF]; (try exact .rfl)
  ihave #Hlnx0 := hnx0 $$ Hlnx
  wp_apply (hExp lp γl lid m (uint.nat claim))
    $$ [$Hrd $Hloan $Hlc3] as %ex ⟨Hrd, Hloan, Hpost⟩
  · iframe Hinv Hmlb HcLb Hlnx0
    ipureintro; exact Hbound
  -- the slot back, for the level token
  iapply fupd_wp
  imod lease.lessorRdPool_giveBackLoan γl ⊤ (fun _ _ => CoPset.mem_full) $$ [Hloan Hrd] with H0
  · iframe Hloan; iunfold lease.lessorRdOf; iexists lp; iframe Hpin Hrd
  imodintro
  irename H0 => Htok
  (try wp_auto)
  -- `if !expired`: on the Boolean `Expired` returned (its negation is no variable `wp_if_destruct` sees)
  cases ex <;> (try simp only [Bool.not_false, Bool.not_true]) <;> (try wp_auto)
  · -- not expired: `return nil`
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
  ipersist unknownFields
  ihave #Hpu0 := apply.ufRoIs_of_eq_nil go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftRequest _ _ rfl $$ unknownFields
  ipersist unknownFieldsA
  ihave #HpuA := apply.ufRoIs_of_eq_nil go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest _ _ rfl $$ unknownFieldsA
  ihave #HirrNo : irrNoHdrIs «$a1_ptr» rq $$ []
  · iunfold irrNoHdrIs
    isplitr
    · simp only [rq, irrLeaseRevoke, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField, apply.leaseRevokeIs]
      isplitr
      · ipureintro; exact Hirrn
      isplitr
      · have h0 : (W64 0 : w64) = 0 := by decide
        rw [h0]; iexact ID
      repeat (isplitr; · first | (iexists _; iframe #; try (ipureintro; first | exact Hv0nn | simp)) | iexact LeaseRevokeClaim)
      iexists _; iframe #; try (ipureintro; first | exact Hv0nn | simp)
    -- every `unknownFields` (F1's fix): the request's own, then each field's
    iunfold apply.irrUfNoHdrIs
    simp only [rq, irrLeaseRevoke, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField, apply.leaseRevokeIs]
    isplitr
    · iexact Hpu0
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
  -- (#90 S9, pg82's T1) the proposal's half: every promise of the lease under the revocation's claim is past, under
  -- S3 (ruling (A)); the commit finishes it (`expiryEvK_of_commit`, `kv_prop_au_expiry_off`)
  -- (#90 pg102, pg101's plan) from `Expired`'s seal, through `promisesPast_of_seal` (`closeOkK_of_seal`, then
  -- `promisesPastUpTo_mint`): the KV invariant (its start log, its clock mirror) and the tie's pins
  ihave #Hkv := isServerReqM_kvInv _ s E ρ $$ Hreq
  iapply fupd_wp
  imod (kvInvOn_log0 ρ.raft ρ.kv) $$ Hkv with %h0
  ihave HGe0 : iprop(|={⊤}=> (⌜lease.xS3⌝ -∗ promisesPastUpTo ρ.kv lid rq.leaseRevokeClaim)) $$ [Hlc4 Hlc5 Hpost]
  · by_cases hS3 : lease.xS3
    rotate_left
    · imodintro; iintro %h; exact absurd h hS3
    icases Hpost with (%hF | ⟨%l, -, -, %τn, %e, %oa, Hτ, -, Hs⟩)
    · cases hF
    icases Hs with (%hn | ⟨%ε, %x, %h, %hcε, #Hsl, #Hlb, %hl, %hE, #Htr, -, Hx0⟩)
    · exact absurd hS3 hn
    ihave #Hck := kvInv_clockTieX ρ.raft ρ.kv $$ Hkv %hlm
    imod (leasetiming.clockTieX_raiseH ρ.kv ⊤ (fun _ _ => CoPset.mem_full) τn) $$ Hck Hτ with #HτK
    ihave #Hinc : iprop(□ ∀ n' : Nat, ∀ x' : lease.XEntry, ⌜n' ≠ lease.segIdx h ε⌝ -∗
        lease.renewTok γl lid ε n' x' -∗ |={(⊤ : CoPset) \ ↑promiseN}=> False) $$ []
    · have hxs : x ∈ lease.segAt h ε (lease.segIdx h ε) := by
        rw [lease.segAt_cur]; exact lease.lastInEpoch_mem_segIn hl
      imodintro
      iintro %n' %x' %hn' #Htok
      iapply (lease.renewTok_other_seg_false γl lid ε (lease.segIdx h ε) n' h x x' _
        lessorTimeN_sub_promise hxs (Ne.symm hn'))
      iframe Hrdi Hlb Htok
    imod (promisesPast_of_seal ρ.raft ρ.kv γl lid claim ε x h (τn : Rat) hlm h0 hS3 _ hNxF hcε hE) $$
      Hkv Hpins Hlnx Hrdi Hlc4 Hlc5 HτK Hsl Hlb Htr Hinc Hx0 with #Hpp
    imodintro
    iintro -
    iexact Hpp
  imod HGe0 with HGe
  imodintro
  ihave Hev : revokeEvOwn ρ.kv rq $$ [Hlc2 HGe]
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
