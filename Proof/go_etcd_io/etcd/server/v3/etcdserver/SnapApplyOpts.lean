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
theorem isServerM_ltPin (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) :
    isServerM (GF := GF) s γ ci TM E ρ γr ⊢ lease.ltPsiPin (mvcc.api.mvccLeases E.γ) (ltPsi ρ.rd) := by
  iintro #H
  iunfold isServerM at H
  icases H with ⟨-, -, -, #Hv, -⟩
  icases Hv with ⟨%v, #Hf⟩
  iapply srvFieldsAtM_ltPin
  iexact Hf

/-- (#90 LT, ledger Session 29) **`isServerM_ltPin` at the server's read names** (`isServerM`'s `ρ.rd = γr`). -/
theorem isServerM_ltPinR (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) :
    isServerM (GF := GF) s γ ci TM E ρ γr ⊢ lease.ltPsiPin (mvcc.api.mvccLeases E.γ) (ltPsi γr) := by
  iintro #H
  ihave #H2 := H
  iunfold isServerM at H2
  icases H2 with ⟨%h, -⟩
  subst h
  iapply isServerM_ltPin
  iexact H

theorem isServerM_clockTieX (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) :
    isServerM (GF := GF) s γ ci TM E ρ γr ⊢ ⌜ρ.kv.lm = .revocable⌝ -∗ leasetiming.clockTieX ρ.kv := by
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

Brief for the prover: as `NewServer.lean:1040-1110` (the lessor's and the auth store's) and
`NewServer.lean:1415-1530` (`Hbo`, the rest) do at boot, with the boot's `d`, `γA`, `#hook`,
`srvRestRWH d.γB (srvObjsOn …)` replaced by `d'`, `γ'`, `#g`, `E'.RW`. Unfold
`apply.backendOptsOk`, `simp only [snapE_…]`, rewrite the options' fields (`hopts`).
- `zapLoggerOk opts'.Logger'` (premise-fixes-6: until then `opts'.Logger' ≠ null`): `lg` is the old
  `srvFieldsAt`'s `v.lg` (agreement of the two `↦□` of `srvLgAddr s`), `zapLoggerOk v.lg` (`snap_lg_nn`).
- `isApplyKV`: `txn.isKV` by its right disjunct at `{ γw with st := γw.st.withPhys p' }`
  (`mvcc.isWatchableStore_withPhys`, `RestorePre.lean`, rewrites the walk's `isWatchableStore ws E.s
  γw`; `hγw`); the `ReadView` field and `isReadView` from unfolding `isWatchableStore` (as
  `BuildLemmas.lean`'s `iunfold mvcc.isWatchableStore at Hws'`, `Hrv`, `Hrvkv`, `Hs`, `Hst`).
- `mvcc.hookOk E'.γ E'.P #g`: `hookP` the hypothesis (`hγw`: `E'.γ = γw.st.withPhys p'`); `hookFn`
  unfolds to `kbHookIs (some d')` (`hkb'`) `= bkHookIs d'.γB #g`: `g`, `hgnn` and `plHookRO`
  (`hγB`). (`mvcc.hookOk_of_init` is the boot's form, for the `none`-hook case.)
- `isApplyLessor`: `apply.isApplyLessor_of_lessorInv` (the eight lease specs; `iPkgInit` for the
  lease package) with `lessorApplyOk lp`
  applied at `d'`, `W := mvcc.lateWD d'`, `Pk := E'.P`, `g`, `RW := E'.RW`, its `rwLens` as at
  boot (`srvRestRWH`, `srvObjsOn` taken apart and put back); `mvcc.storeWT`/`storeRT` of `E'.γ`
  are `backend.wbTok d'.γB`/`bkRTx d'.γB d'.P d'.be` (`hkb'`, `rfl`).
- `isAuthStore … E'.RD E'.authMode E'.RW`: `authApplyOkM E.authMode ast E.RD` at `d'` (P6.2: in
  either mode; until then `.off`, `hoff`).
- `isAlarmStore`, `isCluster`: `alarmApplyOk al`, `clusterApplyOk cl` at `d'` (`roLens`/`rwLens`
  as at boot; `rcVersionChangedAddr` the hypothesis).
- `isRaftStatus`, `isSnapshotServer`, `isConsistentIndexer`: as at boot, `hMID` (with the old
  `srvFieldsAt`'s `srvMemberIDAddr s ↦□ v.memberID`), `hLead` (`srvLeadInv s`), `hTerm` (the old
  `srvAtomics`' term invariant), `hFS` (`E'.FS = E.FS = srvFS s`, the old `srvEnvOk`), and
  `wp_ci_get hCIg` at `γ'` (`isServerCI s γ' ci`'s `isCI`, `consInv`; `iPkgInit` for `cindex`). -/
theorem snap_backendOptsOk {γL : GName}
    (hGL : lease.lessor.GetLease.spec (GF := GF) (hG := hG))
    (hAt : lease.lessor.Attach.spec (GF := GF) (hG := hG))
    (hDt : lease.lessor.Detach.spec (GF := GF) (hG := hG))
    (hSRD : lease.lessor.SetRangeDeleter.spec (GF := GF) (hG := hG))
    (hLk : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (hGrant : lease.lessor.Grant.spec (GF := GF) (hG := hG))
    (hCk : lease.lessor.Checkpoint.spec (GF := GF) (hG := hG))
    (hTTL : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (hRv : lease.lessor.Revoke.spec (GF := GF) (hG := hG))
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
    (hlp : mvcc.leaseParams d'.P) (halb : d'.P.has mvcc.alarmBI)
    (hclb : d'.P.has mvcc.membersBI ∧ d'.P.has mvcc.clusterBI)
    (hopts : opts'.Logger' = lg ∧ opts'.KV' = E.kv ∧
      opts'.AlarmStore' = al ∧ opts'.AuthStore' = auth.authIface ast ∧
      opts'.Lessor' = lease.lessorIface lp ∧ opts'.Cluster' = cl ∧
      opts'.ConsistentIndex' = ciIface ci ∧
      opts'.RaftStatus' = interface.mkOk EtcdServer.ty.PointerType #s ∧
      opts'.SnapshotServer' = interface.mkOk EtcdServer.ty.PointerType #s)
    (hfix : srvLpFix s ρ.kv (snapE E (snapγ γ π0 γB) (metaTMR γr.raft.raft.cl (futPhys π0 γB) γB P) ci d' g γB al ast lp cl
      d'.be γL))
    (hlt : srvLtFix ρ.rd (snapE E (snapγ γ π0 γB) (metaTMR γr.raft.raft.cl (futPhys π0 γB) γB P) ci d' g γB al ast lp cl
      d'.be γL)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerM s γ ci TM E ρ γr ∗ srvLgAddr s ↦□ lg ∗
      isServerCI s (snapγ γ π0 γB) ci γr.raft.raft.cl TRow.triv (srvLink γr.raft.raft ρ.lw) ∗
      backend.isBackend d'.γB d'.P W (batchLockInv (snapγ γ π0 γB) (metaTMR γr.raft.raft.cl (futPhys π0 γB) γB P)) d'.be ∗
      backend.plHookRO γB g ∗
      □ mvcc.api.isMvcc E.kv E.γ ∗ apply.envAus E Ch ∗
      alarmApplyOk al ∗ authApplyOkM E.authMode ast E.RD ∗ lessorApplyOk lp ∗ clusterApplyOk cl ∗
      lease.lessorCfg lp ∗ (∃ n : Loc, membership.rcVersionChangedAddr cl ↦□ n) ∗
      lease.lessorInv lp (mvcc.api.mvccLeases E.γ) ∗
      -- (#90 pg57 (3)) the lessor's minimum TTL, the cluster's
      lease.lF go!"minLeaseTTL" lp ↦□ ρ.kv.lt.mt ∗
      -- (#90 S8c, ledger pg70 reading 2) the lessor's TTL pin, for `leLend`'s TTL conjunct
      lease.lessorTtlPin (mvcc.api.mvccLeases E.γ) (srvWlt ρ.kv) ⊢
    apply.backendOptsOk (snapE E (snapγ γ π0 γB) (metaTMR γr.raft.raft.cl (futPhys π0 γB) γB P) ci d' g γB al ast lp cl d'.be γL) Ch
      opts' := by
  subst hγB
  obtain ⟨Hu1, Hu2, Hu3, Hu4, Hu5, Hu6, Hu7, Hu8, Hu9⟩ := hopts
  iintro ⟨#Hpkg, #HS, #Hlg, #HCI, #HB, #Hhook, #HisM, #Haus, #HalA, #HauA, #HleA, #HclA, #Hlcfg,
    #Hvcn, #Hlinv, #Hmtc, #HtPin⟩
  iunfold apply.backendOptsOk
  simp only [snapE_kv, snapE_γ, snapE_Pk, snapE_f, snapE_BkTie, snapE_RD, snapE_authMode, snapE_FS,
    snapE_ciC, snapE_RO, snapE_RW]
  rw [Hu1, Hu2, Hu3, Hu4, Hu5, Hu6, Hu7, Hu8, Hu9]
  isplitr
  · iapply snap_lg_nn s γ ci TM E ρ γr lg $$ [$HS $Hlg]
  isplitr
  · iunfold apply.isApplyKV; iexact HisM
  isplitr
  · ipureintro; rfl
  isplitr
  · iunfold apply.envAus
    simp only [snapE_γ, snapE_γs, snapE_Nx, snapE_Cp, snapE_Wt, snapE_stq, snapE_NxT]
    iunfold apply.envAus at Haus
    iexact Haus
  isplitr
  · rw [srvLpFix.mt hfix]
    iapply snap_isApplyLessor hGL hAt hDt hSRD hLk hGrant hCk hTTL hRv _ al ast lp cl d' E.γ W _ g
      hgnn hlp
    iframe Hpkg HleA Hlcfg Hmtc Hlinv HB Hhook
  isplitr
  · iapply snap_isAuthStore E.authMode al ast lp cl E.RD d' W _ g hgnn
    iframe HauA HB Hhook
  isplitr
  · iapply snap_isAlarmStore al ast lp cl d' W _ g hgnn halb
    iframe HalA HB Hhook
  isplitr
  · iapply snap_isCluster _ al ast lp cl d' W _ g hgnn hclb
    iframe HclA HB Hhook Hvcn
  isplitr
  · iapply snap_isRaftStatus hMID hLead hTerm s γ ci TM E ρ γr $$ [$Hpkg $HS]
  isplitr
  · iapply snap_isSnapshotServer hFS s γ ci TM E ρ γr $$ [$Hpkg $HS]
  isplitr
  · iapply snap_isConsistentIndexer hCIg s _ ci _ γr.raft.raft ρ.lw $$ [$Hpkg $HCI]
  · -- (lease stage B, ruling 1 (b)) `E.LE`'s lending, the server's (`srvLpFix`)
    isplitl []
    · iapply (srvLpFix.leLend hfix hlt rfl)
      simp only [snapE_γ]
      isplitr
      · iexact HtPin
      · iapply isServerM_clockTieX $$ HS
    · -- (#90 LT, Part 14) `ltLaw` from the lessor's certificate handle (`srvFieldsAtM`'s)
      iapply (srvLtFix.ltLaw hlt)
      simp only [snapE_γ]
      iapply isServerM_ltPin $$ HS

end proof
end EtcdGrove
end Perennial
