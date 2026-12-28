/-
**The new applier's options after `applySnapshot`** (D22 receiver epochs, S8d, step 3 of
`srvSnapApplied_of_walk`, `notes/snapshot-s8-plan.md`): `apply.backendOptsOk` at the snapshot's
environment, what the walk's `NewUberApplier` post (`Hube`) takes.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyNames
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyOptsLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.LessorDerive
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Leader
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Term
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ForceSnapshot
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__ConsistentIndex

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

/-- (#90 pg89, ledger pg88 T4) **The server's clock mirror** (its KV invariant's, `kvInv_clockTieX`), for `srvLeLend`. -/
theorem isServerM_clockTieX (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (Lk : TLink GF)
    (PrOld : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    -- (D1, 2026-12-14) the server's CI predicate, hook predicate and batch-lock data family (`isServerM`'s)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)]
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs) :
    isServerM (GF := GF) s γ ci TM E ρ γr (Lk := Lk) (PrW := PrOld) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) ⊢ ⌜ρ.kv.lm = .revocable⌝ -∗ leasetiming.clockTieX ρ.kv := by
  iintro #H
  iunfold isServerM at H
  icases H with ⟨%hρ, -, -, -, #Hat, -⟩
  iunfold srvAtomicsM at Hat
  icases Hat with ⟨-, -, #Hki⟩
  iunfold srvKVInvsU at Hki
  icases Hki with ⟨#Hki, -⟩
  iunfold srvKVInvs at Hki
  icases Hki with ⟨#Hkv, -⟩
  subst hρ
  iapply kvInv_clockTieX
  iexact Hkv

/-- **Step 3: the new applier's options' contracts** at `E' = snapE …` (persistent).

The logger, raft and clock projections use the old server. The restored lease, auth and
cluster contracts use the new backend at its installed predicate. Lease grants through
the installed writer get their update from the grant call itself. -/
theorem snap_backendOptsOk [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] {γL : GName}
    (hGL : lease.lessor.GetLease.spec (GF := GF) (hG := hG))
    (hAt : lease.lessor.Attach.spec (GF := GF) (hG := hG))
    (hDt : lease.lessor.Detach.spec (GF := GF) (hG := hG))
    (hSRD : lease.lessor.SetRangeDeleter.spec (GF := GF) (hG := hG))
    (hLk : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (hGrant : lease.lessor.Grant.specDomain (GF := GF) (hG := hG))
    (hCk : lease.lessor.Checkpoint.spec (GF := GF) (hG := hG))
    (hTTL : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (hRv : lease.lessor.Revoke.specDomain (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hLead : EtcdServer.Leader.spec (GF := GF) (hG := hG))
    (hTerm : EtcdServer.Term.spec (GF := GF) (hG := hG))
    (hFS : EtcdServer.ForceSnapshot.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (π0 : ApplyPhys) (γB : backend.BNames) (P : backend.BParams)
    (d' : mvcc.KBReal) (W : IProp GF) (g : GoFunc)
    (opts' : apply.ApplierOptions) (lg : Loc) (al ast lp cl : Loc)
    (hγB : d'.γB = γB) (hgnn : g ≠ func.nil)
    (hlp : mvcc.leaseParams d'.P)
    (hclb : d'.P.has mvcc.membersBI ∧ d'.P.has mvcc.clusterBI)
    (hopts : opts'.Logger' = lg ∧ opts'.KV' = E.kv ∧
      opts'.AlarmStore' = al ∧ opts'.AuthStore' = auth.authIface ast ∧
      opts'.Lessor' = lease.lessorIface lp ∧ opts'.Cluster' = cl ∧
      opts'.ConsistentIndex' = ciIface ci ∧
      opts'.RaftStatus' = interface.mkOk EtcdServer.ty.PointerType #s ∧
      opts'.SnapshotServer' = interface.mkOk EtcdServer.ty.PointerType #s)
    (PrNew : GMap GoString backend.BktData → IProp GF)
    -- (D1, 2026-12-14) the new generation's batch-lock data family (default `metaTMR`)
    (TMn : TMFam GF) {secured : Bool}
    (hfix : srvLpFix s ρ.kv (snapE E (snapγ γ π0 γB) (TMn (futPhys π0 γB) γB P iprop(True) (fun _ => iprop(True))) ci d' g γB al ast lp cl
      d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew secured))
    (Lk : TLink GF) (hMove : lkMoveK (snapγ γ π0 γB) Lk iprop(True))
    (PrOld : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    -- (D1, 2026-12-14) the server's CI predicate, hook predicate and batch-lock data family (`isServerM`'s)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)]
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs)
    (hsec : PrNew = (fun _ => iprop(True)) → secured = false := by intro; rfl) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerM s γ ci TM E ρ γr (Lk := Lk) (PrW := PrOld) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) ∗ srvLgAddr s ↦□ lg ∗
      isServerCI s (snapγ γ π0 γB) ci γr.raft.raft.cl TRow.triv Lk CIP ∗
      backend.isBackend d'.γB d'.P W (batchLockInv (snapγ γ π0 γB) (TMn (futPhys π0 γB) γB P iprop(True) (fun _ => iprop(True)))) d'.be PrNew ∗
      backend.plHookRO γB g ∗
      □ mvcc.api.isMvcc E.kv E.γ ∗ apply.envAus E Ch ∗
      apply.isAlarmStore al (fun _ => batchLockInv (snapγ γ π0 γB)
        (TMn (futPhys π0 γB) γB P iprop(True) (fun _ => iprop(True)))) g (srvBkTie d')
        (srvRestOwnAtH secured E.authMode γB cl
          (srvObjsOn al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)))) (fun _ => PrNew) ∗
      authApplyOkM E.authMode ast E.RD ∗ lessorApplyOk lp ∗ clusterApplyOk cl ∗
      lease.lessorCfg lp ∗ (∃ n : Loc, membership.rcVersionChangedAddr cl ↦□ n) ∗
      lease.lessorInv lp (mvcc.api.mvccLeases E.γ) ∗
      -- (#90 pg57 (3)) the lessor's minimum TTL, the cluster's
      lease.lF go!"minLeaseTTL" lp ↦□ ρ.kv.lt.mt ∗
      -- (#90 S8c, ledger pg70 reading 2) the lessor's TTL pin, for `leLend`'s TTL conjunct
      lease.lessorTtlPin (mvcc.api.mvccLeases E.γ) (srvWlt ρ.kv) ⊢
    apply.backendOptsOk (snapE E (snapγ γ π0 γB) (TMn (futPhys π0 γB) γB P iprop(True) (fun _ => iprop(True))) ci d' g γB al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew secured) Ch
      opts' := by
  subst hγB
  obtain ⟨Hu1, Hu2, Hu3, Hu4, Hu5, Hu6, Hu7, Hu8, Hu9⟩ := hopts
  iintro ⟨#Hpkg, #HS, #Hlg, #HCI, #HB, #Hhook, #HisM, #Haus, #HalA, #HauA, #HleA, #HclA, #Hlcfg,
    #Hvcn, #Hlinv, #Hmtc, #HtPin⟩
  iunfold apply.backendOptsOk
  simp only [snapE, apply.AEnv.onBe]
  rw [Hu1, Hu2, Hu3, Hu4, Hu5, Hu6, Hu7, Hu8, Hu9]
  isplitr
  · iapply snap_lg_nn s γ ci TM E ρ γr lg Lk PrOld CIP HkS TMs TMh $$ [$HS $Hlg]
  isplitr
  · iunfold apply.isApplyKV; iexact HisM
  isplitr
  · ipureintro; rfl
  isplitr
  · iunfold apply.envAus
    iunfold apply.envAus at Haus
    iexact Haus
  isplitr
  · have hmt : E.mt = ρ.kv.lt.mt := srvLpFix.mt hfix
    isimp only [← hmt] at Hmtc
    let En := snapE E (snapγ γ π0 d'.γB)
      (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True))) ci d' g d'.γB al ast lp cl
      d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew secured
    have hro : En.PrB = (fun _ _ => iprop(True)) → En.RO =
        srvRestOwnH E.authMode d'.γB cl (srvObjsOn al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot))) := by
      intro he
      have hs := hsec (congrFun he d')
      unfold En
      rw [hs]; rfl
    ihave #Hless := snap_isApplyLessorLegacy En (mt := E.mt) (U := membership.memUrls (memBoot γr.raft.raft.boot)) hGL hAt hDt hSRD hLk hGrant hCk hTTL hRv
      E.authMode al ast lp cl d' E.γ W _ g hgnn hlp PrNew hro $$ [$Hpkg $HleA $Hlcfg $Hmtc $Hlinv $HB $Hhook]
    isimp only [En, snapE, apply.AEnv.onBe] at Hless
    iexact Hless
  isplitr
  · iapply snap_isAuthStoreNoRW E.authMode ast E.RD d' W _ g hgnn PrNew
    iframe HauA HB Hhook
  isplitr
  · iexact HalA
  isplitr
  · iapply snap_isClusterP (U := membership.memUrls (memBoot γr.raft.raft.boot)) E.authMode al ast lp cl d' W _ PrNew g hgnn hclb secured
    iframe HclA HB Hhook Hvcn
  isplitr
  · iapply snap_isRaftStatus hMID hLead hTerm s γ ci TM E ρ γr Lk PrOld CIP HkS TMs TMh $$ [$Hpkg $HS]
  isplitr
  · iapply snap_isSnapshotServer hFS s γ ci TM E ρ γr Lk PrOld CIP HkS TMs TMh $$ [$Hpkg $HS]
  isplitr
  · iapply snap_isConsistentIndexer hCIg s _ ci _ Lk hMove CIP $$ [$Hpkg $HCI]
  · -- (lease stage B, ruling 1 (b)) `E.LE`'s lending, the server's (`srvLpFix`)
    have hle := srvLpFix.leLend (GF := GF) hfix
    simp only [snapE, apply.AEnv.onBe] at hle
    iapply hle
    isplitr
    · iexact HtPin
    · iapply isServerM_clockTieX s γ ci TM E ρ γr Lk PrOld CIP HkS TMs TMh $$ HS

end proof
end EtcdGrove
end Perennial
