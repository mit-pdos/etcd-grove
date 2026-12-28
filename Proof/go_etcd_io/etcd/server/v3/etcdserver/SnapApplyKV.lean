/-
**The apply thread's applier state after `applySnapshot`** (D22 receiver epochs, S8d, step 4 of
`srvSnapApplied_of_walk`, `notes/snapshot-s8-plan.md`): `srvApplyKV` at the snapshot's environment
and the restored log.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyKVLemmas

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

/-- Reassemble the apply thread after Restore. Keep the caller's backend
resource intact, and use the compaction fraction of the new channel. -/
theorem snap_applyKV_at (B : IProp GF) (C : apply.KChan GF) {γL : GName}
    (s : Loc) (γ : ApplyNames) (ci : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (π0 : ApplyPhys) (P : backend.BParams) (d' : mvcc.KBReal) (g : GoFunc)
    (up' : Loc) (opts' : apply.ApplierOptions) (w0 : GoInterface) (RD0 : IProp GF)
    (al ast lp cl : Loc) (x : apply.ApplyKV) (A' : List EntryModel) (L : List w64)
    (st : auth.AuthState) (hxl : x.log.length ≤ (kvModel γr.kv A').length)
    (hnl : ∀ (k : GoString) (id : w64),
      mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γr.kv A')) !! ⟨k⟩ = some id → id ∈ L)
    (hEw : E.win = none ∧ E.stq = (1 : Qp).half.half.half) (PrNew : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    -- (D1, 2026-12-14) the new generation's batch-lock data family (default `metaTMR`)
    (TMn : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (secured : Bool := false) :
    let E' := snapE E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True)))
      ci d' g d'.γB al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew secured;
    apply.uberIs E' C up' opts' ∗
      apply.uberOwn E' C up' (apply.alarmChain E'.authOn (alarmHas (kvAlarms γr.kv.c0 A') alarmTyNoSpace) false) ∗
      srvUberApplyAddr s ↦ (interface.mkOk apply.uberApplier.ty.PointerType #up' : GoInterface) ∗
      srvApi.wStQ E.γs E.stq (kvModel γr.kv A') (crevOf γr.kv A') ∗ apply.cmpRight C.loan E (crevOf γr.kv A') ∗
      E.Wt none ∗
      mvcc.api.mvccOpen E.γ ∗
      mvcc.api.mvccBackend E.γ (1 : Qp).half d' (batchLockInv (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True)))) ∗
      token γL ∗ B ∗
      backend.plHookRO d'.γB g ∗
      lease.leaseOwn (mvcc.api.mvccLeases E.γ) L (mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γr.kv A'))) ∗
      lease.lessorRdOf (mvcc.api.mvccLeases E.γ) ∗
      lease.leaseHandles (mvcc.api.mvccLeases E.γ) L ∗ apply.ltHalf E L ∗ apply.domainGateAt E' L ∗
      (∃ rd : GoFunc, lease.rdOwn (mvcc.api.mvccLeases E.γ) rd ∗ mvcc.api.mvccDeleter rd E.γ) ∗ E.RD ∗
      revAuth E x.log ∗
      kvAuthM s E' C (interface.mkOk apply.uberApplier.ty.PointerType #up' : GoInterface) st ∗
      srvWAddr s ↦□ w0 ∗
      waitOk w0 RD0 (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ∗
      RD0 ⊢
    |={⊤}=> ∃ x' : apply.ApplyKV,
      ⌜x'.log = kvModel γr.kv A' ∧ x'.chain = apply.alarmChain E.authOn (alarmHas (kvAlarms γr.kv.c0 A') alarmTyNoSpace) false ∧
        x'.crev = crevOf γr.kv A'⌝ ∗
      srvApplyKVM s E' ρ.wait γA lw x' st B C := by
  dsimp only
  iintro ⟨#Hub, Huo, Hua, HwSt, HcrO, HWtn, HmO, HmB, HtkL, Hbe, #Hhk, Hlo, Hlr, Hrv, HLt, Hdom, Hrdat, HRD, Hra, Hauar, #Hw, #Hwok, HRD0⟩
  ihave #Hlk := leasesKnown_of_items (GF := GF) L _ hnl
  imodintro
  iexists ⟨kvModel γr.kv A', apply.alarmChain E.authOn (alarmHas (kvAlarms γr.kv.c0 A') alarmTyNoSpace) false, crevOf γr.kv A'⟩
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl⟩
  iapply (srvApplyKVM_open _ _ _ _ _ B C).2
  iexists _
  iframe Hua
  isplitr
  · iunfold apply.applierFor
    iexists up', opts'
    iframe Hub
    ipureintro; rfl
  isplitl [Huo HwSt HcrO HWtn HmO HmB HtkL Hlo Hlr Hrv HRD HLt Hdom]
  · iapply srvApplyKVW_of_none _ _ _ (by simp only [snapE_win]; exact hEw.1)
    iunfold apply.applyKV
    iexists up'
    isplitr
    · ipureintro; rfl
    simp only [snapE_authOn]
    iframe Huo
    isplitl [HwSt HWtn HmB HtkL Hlo Hlr Hrv HRD HLt Hdom]
    · iunfold apply.kvOwn
      simp only [snapE_γs, snapE_RD]
      isplitl [HwSt]
      · iexists crevOf γr.kv A'; simp only [snapE_stq]; iexact HwSt
      isplitl [HmB HtkL]
      · iunfold apply.kvBk
        iexists d'
        dsimp only [snapE_γ, snapE_Pk, snapE_f, snapE_BkTie, snapE_γl]
        iframe HmB HtkL
        rw [mvcc.api.etcdStorage_hookIs]
        iframe Hhk
        iunfold srvBkTie
        ipureintro; rfl
      iframe HRD
      iunfold apply.leasesLive
      iexists L
      iframe Hlk
      simp only [snapE_win, snapE_Wt]
      rw [hEw.1]
      iframe HWtn
      iunfold lease.lessorUserW
      simp only [snapE_γ]
      iframe Hlo Hlr Hrv
      iunfold apply.liveHalf
      iframe Hdom
      rw [show apply.ltHalf (snapE E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True))) ci d' g d'.γB al ast lp cl
        d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew secured) L = apply.ltHalf E L from rfl]
      iframe HLt
    iunfold apply.cmpOwn
    simp only [snapE_γ]
    iframe HmO
    iExactEq HcrO
    unfold apply.cmpRight
    rfl
  isplitl [Hbe]
  · iexact Hbe
  isplitl [Hra]
  · rw [revAuth_snapE]
    iunfold revAuth at Hra
    unfold revAuth
    icases Hra with ⟨%m, Hm, %hm⟩
    iexists m
    iframe Hm
    ipureintro
    intro k hk
    have h1 := hm k hk
    simp only at hxl ⊢
    omega
  isplitl [Hauar]
  · iexact Hauar
  isplitr [Hrdat]
  · iexists w0, RD0
    iframe Hw Hwok HRD0
  iExactEq Hrdat; simp

/-- **Step 4: the applier state at the snapshot's environment** `E'` and the image's committed log
`A'` (strict M1, 2026-11-06: the store restored in place by `KV.Restore.contract`): the apply
thread's halves at the model's `(kvModel A', crevOf A')`, the store's open token and its
backend's whole share at the new backend `d'` (with its hook frozen at `g`, `hookIs`), the new
backend's facts, pool and reader token (`srvBeOwn`), the revisions' authority at a log no shorter
(`hxl`); with the new applier at `E'` (P6.2, 2026-11-03: `NewUberApplier`'s `uberIs`, until then the
wand with `E'`'s options) and the auth part by the mode at `E'` (`kvAuthM`; until then
`srvAuthApplyRes` at `E`); (the lease-expiry plan's S2–S4) the lessor's live set `L` with the apply
thread's half (`ltHalf`), and (step 2) the lessor's range deleter. Until strict M1 the watchable
store's sole writer at the restored physical names. (The mvcc merge, 2026-11-06: `lean`'s mode
and live set over strict M1's store; the deleter `lease.rdAt (mvcc.api.mvccLeases E.γ) E.s` restated at the API's
`mvccDeleter`.)
(R4, 2026-11-07; auth-lease S3a §5) The image's history attaches a key only to a lease of
`Recover`'s live set `L` (`hnl`), so the KV's `leasesLive` holds at `L` and the image's lease items
(`leasesKnown_of_items`; R4 had no leased key, strict M1 `L = []`). -/
theorem snap_applyKV {γL : GName} (s : Loc) (γ : ApplyNames) (ci : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (π0 : ApplyPhys) (P : backend.BParams) (d' : mvcc.KBReal) (g : GoFunc)
    (up' : Loc) (opts' : apply.ApplierOptions) (w0 : GoInterface) (RD0 : IProp GF)
    (al ast lp cl : Loc) (x : apply.ApplyKV) (A' : List EntryModel) (L : List w64)
    (st : auth.AuthState) (hxl : x.log.length ≤ (kvModel γr.kv A').length)
    (hnl : ∀ (k : GoString) (id : w64),
      mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γr.kv A')) !! ⟨k⟩ = some id → id ∈ L)
    (hEw : E.win = none ∧ E.stq = (1 : Qp).half.half.half) (PrNew : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    -- (D1, 2026-12-14) the new generation's batch-lock data family (default `metaTMR`)
    (TMn : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) :
    apply.uberIs (snapE E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True))) ci d' g d'.γB al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew) (srvApi.srvChan γA lw) up' opts' ∗
      apply.uberOwn (snapE E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True))) ci d' g d'.γB al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew) (srvApi.srvChan γA lw) up' (apply.alarmChain (snapE E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True))) ci d' g d'.γB al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew).authOn (alarmHas (kvAlarms γr.kv.c0 A') alarmTyNoSpace) false) ∗
      srvUberApplyAddr s ↦ (interface.mkOk apply.uberApplier.ty.PointerType #up' : GoInterface) ∗
      srvApi.wStQ E.γs E.stq (kvModel γr.kv A') (crevOf γr.kv A') ∗ srvApi.crOwn E.γs (crevOf γr.kv A') ∗
      E.Wt none ∗
      mvcc.api.mvccOpen E.γ ∗
      mvcc.api.mvccBackend E.γ (1 : Qp).half d' (batchLockInv (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True)))) ∗
      token γL ∗ inv shareN (srvShare E.γ d' γL) ∗ srvShareQ E.γ d' ∗ lendHalf lw false ∗ unbumpWit lw ∗
      backend.plHookRO d'.γB g ∗
      lease.leaseOwn (mvcc.api.mvccLeases E.γ) L (mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γr.kv A'))) ∗
      lease.lessorRdOf (mvcc.api.mvccLeases E.γ) ∗
      (lease.leaseHandles (mvcc.api.mvccLeases E.γ) L ∗
        apply.domainGateAt E L ∗ ⌜apply.rawDomain E⌝) ∗ apply.ltHalf E L ∗
      (∃ rd : GoFunc, lease.rdOwn (mvcc.api.mvccLeases E.γ) rd ∗ mvcc.api.mvccDeleter rd E.γ) ∗ E.RD ∗
      srvBeAddr s ↦{DFrac.own (1 : Qp).half} srvBeIface d'.be ∗
      dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d') ∗
      srvBeRO d' ∗ backend.bkRPool d'.γB d'.P d'.be ∗ apply.bkRT d' ∗ dghostVar E.γlv (DFrac.own (1 : Qp).half) false ∗
      revAuth E x.log ∗
      kvAuthM s (snapE E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True))) ci d' g d'.γB al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew) (srvApi.srvChan γA lw) (interface.mkOk apply.uberApplier.ty.PointerType #up' : GoInterface) st ∗
      srvWAddr s ↦□ w0 ∗
      waitOk w0 RD0 (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ∗
      RD0 ⊢
    |={⊤}=> ∃ x' : apply.ApplyKV,
      ⌜x'.log = kvModel γr.kv A' ∧ x'.chain = apply.alarmChain E.authOn (alarmHas (kvAlarms γr.kv.c0 A') alarmTyNoSpace) false ∧
        x'.crev = crevOf γr.kv A'⌝ ∗
      srvApplyKVM s (snapE E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True))) ci d' g d'.γB al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew) ρ.wait γA lw x' st := by
  iintro ⟨#Hub, Huo, Hua, HwSt, HcrO, HWtn, HmO, HmB, HtkL, #HshL, HrQL, HlhK, HubK, #Hhk,
    Hlo, Hlr, Hrv, HLt, Hrdat, HRD, Hbe, Hγbe, #Hro, Hpl, Hrt, Hlv, Hra, Hauar, #Hw, #Hwok, HRD0⟩
  icases Hrv with ⟨Hrv,Hdom,%hraw⟩
  iapply snap_applyKV_at (γL := γL) _ (srvApi.srvChan γA lw) s γ ci E ρ γr π0 P d' g up' opts'
    w0 RD0 al ast lp cl x A' L st hxl hnl hEw PrNew TMn
  iframe Hub Huo Hua HwSt HWtn HmO HmB HtkL Hhk Hlo Hlr Hrv HLt Hrdat HRD Hra Hauar Hw Hwok HRD0
  isplitl [HcrO]
  · iExactEq HcrO; rfl
  isplitr [Hdom]; rotate_left
  · iapply domainGateAt_cast E
      (snapE E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True)))
        ci d' g d'.γB al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew) L
      rfl rfl (fun _ => hraw) $$ Hdom
  iunfold srvBeOwn
  iexists d'
  simp only [snapE_γbe, snapE_γlv, snapE_BkTie, snapE_γ, snapE_γl]
  iframe Hbe Hγbe Hro Hpl Hrt Hlv HshL HrQL HlhK HubK

/-- **The auth part of the applier row at the snapshot's environment** (P6.2, 2026-11-03, F9):
from the walk's auth row (`snapAuthRowM`): off, the auth resource (it does not name the backend);
on, the base applier's auth layer at the new applier (`NewUberApplier`'s `uberIs`, its options'
auth store and lessor the server's) and the auth resource on the new backend at the image's state,
with the new environment's lenses of the store's half (`rwLens_authBeOn`, `roLends_authBeOn`). -/
theorem kvAuthM_snap_at (C : apply.KChan GF) {γL : GName}
    (s : Loc) (γ : ApplyNames) (ci : Loc) (E : apply.AEnv GF) (π0 : ApplyPhys)
    (P : backend.BParams) (d' : mvcc.KBReal) (g : GoFunc) (up' : Loc) (opts' : apply.ApplierOptions) (al ast lp cl : Loc)
    (ua : GoInterface) (γr : ReadNames) (A' : List EntryModel) (hany : E.authMode ≠ .any) (hon : E.authMode.isOn = true)
    (hopts : opts'.AuthStore' = auth.authIface ast ∧ opts'.Lessor' = lease.lessorIface lp) (PrNew : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    -- (D1, 2026-12-14) the new generation's batch-lock data family (default `metaTMR`)
    (TMn : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (secured : Bool := false) :
    let E' := snapE E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True)))
      ci d' g d'.γB al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew secured;
    apply.uberIs E' C up' opts' ∗
      srvAuthStoreAddr s ↦□ auth.authIface ast ∗ srvLessorAddr s ↦□ lease.lessorIface lp ∗
      snapAuthRowM E.authMode s E Ch ua ast γr A' d' (batchLockInv (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True)))) g ⊢
    kvAuthM s E'
      C
      (interface.mkOk apply.uberApplier.ty.PointerType #up' : GoInterface)
      (kvAuth γr.kv A') := by
  dsimp only
  iintro ⟨#Hub, #Hauf, #Hlef, Hrow⟩
  cases hM : E.authMode with
  | any => exact absurd hM hany
  | offN γo => simp [hM, auth.AuthMode.isOn] at hon
  | on γa =>
    have hon' : E.authOn = true := by simp [apply.AEnv.authOn, hM, auth.AuthMode.isOn]
    try rw [hon']
    simp only [snapAuthRowM, kvAuthM]
    icases Hrow with ⟨#Hub0, Hrow⟩
    iunfold srvUberBase at Hub0
    icases Hub0 with ⟨%au, %le, #Hauf0, #Hlef0, -, #Hlb, %stl, %Hau, #Hpub, #Hlat, #Hbd⟩
    icombine Hauf Hauf0 gives %e1
    icombine Hlef Hlef0 gives %e2
    subst e1 e2
    isplitr
    · iunfold srvUberBase
      iexists auth.authIface ast, lease.lessorIface lp
      iframe Hauf Hlef
      isplitr
      · iunfold apply.uberBaseAuth
        iexists up', opts'
        iframe Hub
        ipureintro; exact ⟨rfl, hopts.1, hopts.2⟩
      simp only [snapE_authMode, snapE_RD]
      try rw [hM]
      iframe Hlb
      iexists stl
      iframe Hpub Hlat Hbd
      ipureintro; exact Hau
    iunfold srvAuthApplyResB
    iexists ast, d', batchLockInv (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True)))
    simp only [snapE_authMode, snapE_Pk, snapE_f, snapE_RD, snapE_RW, snapE_RO, snapE_BkTie, snapE_adminGate]
    try rw [hM]
    iframe Hauf Hrow
    isplitr
    · ipureintro; first | exact ⟨rfl, rfl⟩ | trivial
    isplitr
    · iapply rwLens_false
    iapply roLends_authBeOnAt secured

theorem kvAuthM_snap {γL : GName} (s : Loc) (γ : ApplyNames) (ci : Loc) (E : apply.AEnv GF) (π0 : ApplyPhys)
    (P : backend.BParams) (d' : mvcc.KBReal) (g : GoFunc) (up' : Loc) (opts' : apply.ApplierOptions) (al ast lp cl : Loc)
    (ua : GoInterface) (γr : ReadNames) (A' : List EntryModel) (hany : E.authMode ≠ .any) (hon : E.authMode.isOn = true)
    (hopts : opts'.AuthStore' = auth.authIface ast ∧ opts'.Lessor' = lease.lessorIface lp) (PrNew : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    -- (D1, 2026-12-14) the new generation's batch-lock data family (default `metaTMR`)
    (TMn : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) :
    apply.uberIs (snapE E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True))) ci d' g d'.γB al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew) (srvApi.srvChan γA lw) up' opts' ∗
      srvAuthStoreAddr s ↦□ auth.authIface ast ∗ srvLessorAddr s ↦□ lease.lessorIface lp ∗
      snapAuthRowM E.authMode s E Ch ua ast γr A' d' (batchLockInv (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True)))) g ⊢
    kvAuthM s (snapE E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True))) ci d' g d'.γB al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew)
      (srvApi.srvChan γA lw)
      (interface.mkOk apply.uberApplier.ty.PointerType #up' : GoInterface)
      (kvAuth γr.kv A') := by
  exact kvAuthM_snap_at (γL := γL) (srvApi.srvChan γA lw) s γ ci E π0 P d' g up' opts'
    al ast lp cl ua γr A' hany hon hopts PrNew TMn

end proof
end EtcdGrove
end Perennial
