/-
**The new applier's options after `applySnapshot`, piece by piece** (D22 receiver epochs, S8d,
step 3's lemmas, `SnapApplyOpts.lean`): the lenses of the server's write right and rest resource
onto each object's backend part, the stores' contracts at the snapshot's backend, the KV, the hook,
and the server's own interfaces (`isRaftStatus`, `isSnapshotServer`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyNames
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.LessorDerive
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Leader
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Term
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ForceSnapshot
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__ConsistentIndex

public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Revoke
public import Proof.go_etcd_io.etcd.server.v3.lease.GuardLaws
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__Get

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

/-! ## The server's write right and rest resource lend each object's backend part -/

theorem srvRestRWH_lens_alarm (γB : backend.BNames) (al ast lp cl be : Loc) {U : w64 → Option (List GoString)} :
    ⊢ rwLens (GF := GF) (srvRestRWH γB (srvObjsOn al ast lp cl be U))
      iprop(srvRestRW γB ∗ alarmBeOn al be) := by
  iunfold rwLens
  iintro !> Hrw
  iunfold srvRestRWH at Hrw
  iunfold srvObjsOn at Hrw
  icases Hrw with ⟨Hrw, Hal, Hau, Hle, Hcb⟩
  isplitl [Hrw Hal]
  · iframe Hrw Hal
  iintro ⟨Hrw, Hal⟩
  iunfold srvRestRWH
  iunfold srvObjsOn
  iframe Hrw Hal Hau Hle Hcb

theorem srvRestRWH_lens_auth (γB : backend.BNames) (al ast lp cl be : Loc) {U : w64 → Option (List GoString)} :
    ⊢ rwLens (GF := GF) (srvRestRWH γB (srvObjsOn al ast lp cl be U))
      iprop(srvRestRW γB ∗ authBeOn ast be) := by
  iunfold rwLens
  iintro !> Hrw
  iunfold srvRestRWH at Hrw
  iunfold srvObjsOn at Hrw
  icases Hrw with ⟨Hrw, Hal, Hau, Hle, Hcb⟩
  isplitl [Hrw Hau]
  · iframe Hrw Hau
  iintro ⟨Hrw, Hau⟩
  iunfold srvRestRWH
  iunfold srvObjsOn
  iframe Hrw Hal Hau Hle Hcb

/-- The cluster's buckets as a list (`srvRestRWH_lens_cluster`). -/
theorem clusterBkts_iff_mem (n : GoString) :
    membership.clusterBkts n ↔ n ∈ [go!"members", go!"members_removed", go!"cluster"] := by
  simp only [membership.clusterBkts, membership.memberBkts, List.mem_cons, List.not_mem_nil,
    or_false, or_assoc]

/-- (#89 step 1c-A, 2026-12-05) The write right lends the cluster's buckets only (`srvClusterRW`),
the auth buckets kept idle (`srvRestRW_lend`); until then the whole `srvRestRW`. -/
theorem srvRestRWH_lens_cluster (γB : backend.BNames) (al ast lp cl be : Loc) {U : w64 → Option (List GoString)} :
    ⊢ rwLens (GF := GF) (srvRestRWH γB (srvObjsOn al ast lp cl be U))
      iprop(srvClusterRW γB ∗ clusterBeOnU cl be U) := by
  have hA : ∀ n, membership.clusterBkts n → ¬ auth.authBkts n := by
    intro n hn
    rw [clusterBkts_iff_mem] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    unfold auth.authBkts
    rcases hn with rfl | rfl | rfl <;> decide
  iunfold rwLens
  iintro !> Hrw
  iunfold srvRestRWH at Hrw
  iunfold srvObjsOn at Hrw
  icases Hrw with ⟨Hrw, Hal, Hau, Hle, Hcb⟩
  ihave ⟨%r, Hc, %Hpr, Hback⟩ := srvRestRW_lend (GF := GF) γB membership.clusterBkts
    [go!"members", go!"members_removed", go!"cluster"] clusterBkts_iff_mem hA $$ Hrw
  isplitl [Hc Hcb]
  · iframe Hcb
    iunfold srvClusterRW
    iexists r
    iframe Hc
    ipureintro
    intro n hn
    refine Hpr n ?_
    rw [clusterBkts_iff_mem] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> simp [restBootBk]
  iintro ⟨Hc, Hcb⟩
  iunfold srvClusterRW at Hc
  icases Hc with ⟨%r', Hc, %hr'⟩
  iunfold srvRestRWH
  iunfold srvObjsOn
  iframe Hal Hau Hle Hcb
  iapply Hback $$ %r' [] Hc
  ipureintro; exact hr'

theorem srvRestOwnAtH_lens_cluster (secured : Bool) (M : auth.AuthMode) (γB : backend.BNames) (al ast lp cl be : Loc)
    {U : w64 → Option (List GoString)} :
    ⊢ roLens (GF := GF) (srvRestOwnAtH secured M γB cl (srvObjsOn al ast lp cl be U))
      (fun r => iprop(srvRestOwnAt secured M γB cl r ∗ clusterBeOnU cl be U)) := by
  iunfold roLens
  iintro !> %r Hro
  iunfold srvRestOwnAtH at Hro
  iunfold srvObjsOn at Hro
  icases Hro with ⟨Hro, Hal, Hau, Hle, Hcb⟩
  dsimp only
  isplitl [Hro Hcb]
  · iframe Hro Hcb
  iintro %r' ⟨Hro, Hcb⟩
  iunfold srvRestOwnAtH
  iunfold srvObjsOn
  iframe Hro Hal Hau Hle Hcb

/-! ## The logger -/

/-- The new options' logger is the server's, a zap logger (`srvFieldsAt`'s; premise-fixes-6: until
then only not `nil`). -/
theorem snap_lg_nn (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (lg : Loc) (Lk : TLink GF)
    (PrOld : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    -- (D1, 2026-12-14) the server's CI predicate, hook predicate and batch-lock data family (`isServerM`'s)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)]
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs) :
    isServerM s γ ci TM E ρ γr (Lk := Lk) (PrW := PrOld) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) ∗ srvLgAddr s ↦□ lg ⊢ zapLoggerOk lg := by
  iintro ⟨#HS, #Hlg⟩
  iunfold isServerM at HS
  icases HS with ⟨-, -, -, ⟨%v, #Hf⟩, -⟩
  iunfold srvFieldsAtM at Hf
  icases Hf with ⟨#Hlg', #Hnn, -⟩
  icombine Hlg Hlg' gives %Heq
  rw [Heq]; iexact Hnn

/-! ## The stores' contracts at the new backend -/

/-- (Strict M1, 2026-11-06) the restated contracts at the new backend `d'`, its write invariant
`W` (the store's `mvccW d'.gx`) and batch lock's `Pk`, its frozen hook `g`: the epoch's
`fun _ => Pk`, `g`, `srvBkTie d'` (`snapE`'s). (The mvcc merge, 2026-11-06: the auth store's and the
cluster's at any auth mode `M`, as `lean`'s P5/P6.2.) -/
theorem snap_isAlarmStore (al ast lp cl : Loc) (d' : mvcc.KBReal) (W Pk : IProp GF) (g : GoFunc) {U : w64 → Option (List GoString)}
    (hgnn : g ≠ func.nil) (halb : d'.P.has mvcc.alarmBI) :
    alarmApplyOk al ∗ backend.isBackend d'.γB d'.P W Pk d'.be ∗ backend.plHookRO d'.γB g ⊢
    apply.isAlarmStore al (fun _ => Pk) g (srvBkTie d')
      (srvRestRWH d'.γB (srvObjsOn al ast lp cl d'.be U)) := by
  iintro ⟨#HalA, #HB, #Hhook⟩
  iunfold alarmApplyOk at HalA
  icases HalA with ⟨-, #HalA⟩
  iapply HalA $$ %d' %W %Pk %g %(srvRestRWH d'.γB (srvObjsOn al ast lp cl d'.be U)) HB Hhook [] [] []
  · ipureintro; exact hgnn
  · ipureintro; exact halb
  · iapply srvRestRWH_lens_alarm

/-- (I-R; G1, D67 lead 21, codex-1 #92 7682774174) **The alarm store at the unissued write right** (`RW := False`, the
server's `srvEnvOk`): its writes vacuous, so at any batch lock, hook, tie and backend `Pr`, from the proved `Get` alone
(the alarm reads kept). -/
theorem snap_isAlarmStoreNoRW
    (hGet : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG)) (a : Loc) (hann : a ≠ null)
    (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm ∗
      EtcdGrove.isAlarmStore a ⊢ apply.isAlarmStore a Pk f BT iprop(False) := by
  iintro ⟨#Hpkg, #Hst⟩
  iunfold apply.isAlarmStore
  isplitr
  · ipureintro; exact hann
  isplitr
  · iintro !> %at' %Φ !> - HΦ
    iapply hGet a at' none $$ [] [HΦ]
    · iframe #
      (try itrivial)
    inext
    iintro %sl -
    iapply HΦ
    (try itrivial)
  isplitr
  · iintro !> %id %at' %B %Pre %Q %Post %Φ !> ⟨%Hat, Hcs, Hwt, Hrt, HBt, HRW⟩ HΦ
    iexfalso; iexact HRW
  · iintro !> %id %at' %B %Pre %Q %Post %Φ !> ⟨Hcs, Hwt, Hrt, HBt, HRW⟩ HΦ
    iexfalso; iexact HRW

theorem snap_isAuthStore (M : auth.AuthMode) (al ast lp cl : Loc) (RD : IProp GF) (d' : mvcc.KBReal)
    {U : w64 → Option (List GoString)}
    (W Pk : IProp GF) (g : GoFunc) (hgnn : g ≠ func.nil)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) :
    authApplyOkM M ast RD ∗ backend.isBackend d'.γB d'.P W Pk d'.be Pr ∗ backend.plHookRO d'.γB g ⊢
    apply.isAuthStore (auth.authIface ast) (fun _ => Pk) g (srvBkTie d') RD M
      (srvRestRWH d'.γB (srvObjsOn al ast lp cl d'.be U)) := by
  iintro ⟨#HisAuth, #HB, #Hhook⟩
  iunfold authApplyOkM at HisAuth
  iapply HisAuth $$ %d' %W %Pk %g %(srvRestRWH d'.γB (srvObjsOn al ast lp cl d'.be U)) %Pr HB Hhook [] []
  · ipureintro; exact hgnn
  · iapply srvRestRWH_lens_auth

theorem snap_isCluster (M : auth.AuthMode) (al ast lp cl : Loc) (d' : mvcc.KBReal) (W Pk : IProp GF)
    {U : w64 → Option (List GoString)}
    (g : GoFunc) (hgnn : g ≠ func.nil) (hclb : d'.P.has mvcc.membersBI ∧ d'.P.has mvcc.clusterBI) :
    clusterApplyOk cl ∗ backend.isBackend d'.γB d'.P W Pk d'.be ∗
      backend.plHookRO d'.γB g ∗ (∃ n : Loc, membership.rcVersionChangedAddr cl ↦□ n) ⊢
    apply.isCluster cl (fun _ => Pk) g (srvBkTie d')
      (srvRestOwnH M d'.γB cl (srvObjsOn al ast lp cl d'.be U))
      (srvRestRWH d'.γB (srvObjsOn al ast lp cl d'.be U)) := by
  iintro ⟨#Hisc, #HB, #Hhook, #Hvcn⟩
  iunfold clusterApplyOk at Hisc
  iapply Hisc $$ %false %M %d' %W %Pk %g %(srvRestOwnH M d'.γB cl (srvObjsOn al ast lp cl d'.be U))
    %(srvRestRWH d'.γB (srvObjsOn al ast lp cl d'.be U)) %U %(fun _ => iprop(True)) HB Hhook [] [] [] [] [] []
  · ipureintro; exact hgnn
  · ipureintro; exact hclb
  · iexact Hvcn
  · rw [← srvRestOwnAtH_false]; iapply srvRestOwnAtH_lens_cluster false
  · iapply srvRestRWH_lens_cluster
  · iintro !> H; iframe H; iintro !> %S %bk %bk'; iapply backend.rbUpdS_true

/-- I-L. (D67 lead 24) **`snap_isCluster` at the backend contract's `Pr`**, the write right unissued (`RW := False`,
the server's `srvEnvOk`): the rows' saves spend the installed writer's close at `Pr`. -/
theorem snap_isClusterP (M : auth.AuthMode) (al ast lp cl : Loc) (d' : mvcc.KBReal) (W Pk : IProp GF)
    {U : w64 → Option (List GoString)} (Pr : GMap GoString backend.BktData → IProp GF)
    (g : GoFunc) (hgnn : g ≠ func.nil) (hclb : d'.P.has mvcc.membersBI ∧ d'.P.has mvcc.clusterBI)
    (secured : Bool := false) :
    clusterApplyOk cl ∗ backend.isBackend d'.γB d'.P W Pk d'.be Pr ∗
      backend.plHookRO d'.γB g ∗ (∃ n : Loc, membership.rcVersionChangedAddr cl ↦□ n) ⊢
    apply.isCluster cl (fun _ => Pk) g (srvBkTie d')
      (srvRestOwnAtH secured M d'.γB cl (srvObjsOn al ast lp cl d'.be U)) iprop(False) (fun _ => Pr) := by
  iintro ⟨#Hisc, #HB, #Hhook, #Hvcn⟩
  iunfold clusterApplyOk at Hisc
  iapply Hisc $$ %secured %M %d' %W %Pk %g %(srvRestOwnAtH secured M d'.γB cl (srvObjsOn al ast lp cl d'.be U))
    %(iprop(False)) %U %Pr HB Hhook [] [] [] [] [] []
  · ipureintro; exact hgnn
  · ipureintro; exact hclb
  · iexact Hvcn
  · iapply srvRestOwnAtH_lens_cluster secured
  · iapply rwLens_false
  · iintro !> H; iexfalso; iexact H

theorem snap_isClusterPRaw (M : auth.AuthMode) (al ast lp cl : Loc) (d' : mvcc.KBReal) (W Pk : IProp GF)
    {U : w64 → Option (List GoString)} (Pr : GMap GoString backend.BktData → IProp GF)
    (g : GoFunc) (hgnn : g ≠ func.nil) (hclb : d'.P.has mvcc.membersBI ∧ d'.P.has mvcc.clusterBI) :
    clusterApplyOk cl ∗ backend.isBackend d'.γB d'.P W Pk d'.be Pr ∗
      backend.plHookRO d'.γB g ∗ (∃ n : Loc, membership.rcVersionChangedAddr cl ↦□ n) ⊢
    apply.isCluster cl (fun _ => Pk) g (srvBkTie d')
      (srvRestOwnH M d'.γB cl (srvObjsOn al ast lp cl d'.be U)) iprop(False) (fun _ => Pr) :=
  snap_isClusterP (U := U) M al ast lp cl d' W Pk Pr g hgnn hclb false

/-- **The server's write right lends the lessor's checkpoint its put right** (`apply.isApplyLessor_of_lessorInv`'s
`RW` premise): the lessor's half of `le.b` and the `Lease` bucket's part of the write right's
buckets, given back at any buckets keeping `lease` present (the write right's buckets stay present,
`restPresent`; R4, 2026-11-07: until then `srvRestRWH_lessor`, without the give-back). -/
theorem srvRestRWH_lessorLens [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] {U : w64 → Option (List GoString)}
    (γB : backend.BNames) (al ast lp cl be : Loc) :
    ⊢ □ (srvRestRWH (GF := GF) γB (srvObjsOn al ast lp cl be U) -∗
      lease.lessorBeOn lp be ∗ ∃ r, backend.rbPart γB (· = mvcc.leaseName) r ∗
        (∀ r', ⌜(r.lookup mvcc.leaseName).isSome → (r'.lookup mvcc.leaseName).isSome⌝ -∗
          lease.lessorBeOn lp be -∗ backend.rbPart γB (· = mvcc.leaseName) r' -∗
          srvRestRWH γB (srvObjsOn al ast lp cl be U))) := by
  iintro !> Hrw
  iunfold srvRestRWH at Hrw
  iunfold srvObjsOn at Hrw
  icases Hrw with ⟨Hrw, Hal, Hau, Hle, Hcb⟩
  ihave ⟨%r, Hl, %Hpr, Hback⟩ := srvRestRW_lend (GF := GF) γB (· = mvcc.leaseName) [mvcc.leaseName]
    (fun n => by simp)
    (fun n hn => by
      subst hn
      simp [auth.authBkts, mvcc.leaseName, go_etcd_io.etcd.server.v3.storage.schema.leaseName]) $$ Hrw
  have hlr : (r.lookup mvcc.leaseName).isSome = true :=
    Hpr _ (by simp [restBootBk, mvcc.leaseName, go_etcd_io.etcd.server.v3.storage.schema.leaseName])
  iframe Hle
  iexists r
  iframe Hl
  iintro %r' %hr' Hle Hl'
  iunfold srvRestRWH
  iunfold srvObjsOn
  iframe Hal Hau Hle Hcb
  iapply Hback $$ %r' [] Hl'
  ipureintro
  intro n hn; subst hn; exact hr' hlr

/-- (I-L; G1, D67 lead 20, codex-1's #92 7682680713 test) **At a cluster that grants no lease, a granted lease's put
keeps any `Pr`**: the lessor's guard is `srvGrantGuard false on` (`NewLessor`'s `lessorGuard`), so a lease granted
(`leaseGranted`, `Grant`'s precondition in `isApplyLessor`) gives `▷ False` (`guard_of_granted`), and `rbUpdS`'s update
is under a fancy update, which takes the later off the pure fact. What `Grant`'s put right at the server's `srvPr` needs
in place of `rbUpdS_true`. -/
theorem rbUpdS_of_granted_noGrant (γl : GName) (on : Bool) (id : w64)
    (Pr : GMap GoString backend.BktData → IProp GF) (S : GoString → Prop) (r r' : GMap GoString backend.BktData) :
    lease.lessorGuard γl (srvGrantGuard false on) ∗ lease.leaseGranted γl id ⊢ backend.rbUpdS Pr S r r' := by
  iintro ⟨#Hg, #Hgr⟩
  ihave Hl := lease.guard_of_granted γl _ id $$ [$Hg $Hgr]
  iunfold srvGrantGuard at Hl
  iunfold backend.rbUpdS
  iintro %v0 %v1 %_ %_ %_ -
  imod Hl with %h
  exact absurd h.1 (by decide)

/-- **The new options' lessor** (R4, 2026-11-07: over mvcc's API, `apply.isApplyLessor_of_lessorInv`
as restated by R2, at the store's name `γ`, the tie `srvBkTie d'`, the batch lock `Pk` and hook `g`;
until then at mvcc's internal store names, `hookOk`, `storeWT`/`storeRT`): the revocation's lens
from the rest resource (`srvRestOwnH_lens_revoke`), the lessor's backend contract on `d'`
(`lessorApplyOk`, its `le.b` half lent by itself, `lessorBeOn_lens`), the checkpoint's put right
from the write right (`srvRestRWH_lessorLens`). -/
theorem snap_isApplyLessor [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] {U : w64 → Option (List GoString)}
    (hGL : lease.lessor.GetLease.spec (GF := GF) (hG := hG))
    (hAt : lease.lessor.Attach.spec (GF := GF) (hG := hG))
    (hDt : lease.lessor.Detach.spec (GF := GF) (hG := hG))
    (hSRD : lease.lessor.SetRangeDeleter.spec (GF := GF) (hG := hG))
    (hLk : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (hGrant : lease.lessor.Grant.specDomain (GF := GF) (hG := hG))
    (hCk : lease.lessor.Checkpoint.spec (GF := GF) (hG := hG))
    (hTTL : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (hRv : lease.lessor.Revoke.specDomain (GF := GF) (hG := hG))
    (M : auth.AuthMode) (al ast lp cl : Loc) (d' : mvcc.KBReal) (γ : mvcc.api.MvccName)
    (W Pk : IProp GF) (g : GoFunc) (hgnn : g ≠ func.nil) (hlp : mvcc.leaseParams d'.P) {mt : w64} :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      lessorApplyOk lp ∗ lease.lessorCfg lp ∗
      -- (#90 pg57 (2)) the lessor's minimum TTL
      lease.lF go!"minLeaseTTL" lp ↦□ mt ∗
      lease.lessorInv lp (mvcc.api.mvccLeases γ) ∗
      backend.isBackend d'.γB d'.P W Pk d'.be ∗ backend.plHookRO d'.γB g ⊢
    apply.isApplyLessor (lease.lessorIface lp) γ mt (fun _ => Pk) g (srvBkTie d')
      (srvRestOwnH M d'.γB cl (srvObjsOn al ast lp cl d'.be U))
      (srvRestRWH d'.γB (srvObjsOn al ast lp cl d'.be U)) := by
  iintro ⟨#Hpkg, #Hlbe, #Hlcfg, #Hmtc, #Hlinv, #HB, #Hhook⟩
  ihave #Hlspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave #Hmvpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  iapply apply.isApplyLessor_of_lessorInv hGL hAt hDt hSRD hLk hGrant hCk hTTL hRv lp γ mt
    (fun _ => Pk) g (srvBkTie d') (srvRestOwnH M d'.γB cl (srvObjsOn al ast lp cl d'.be U))
    (srvRestRWH d'.γB (srvObjsOn al ast lp cl d'.be U))
  iframe Hmvpkg Hlspkg Hlinv Hlcfg Hmtc
  isplitr
  · -- the revocation's lens, at the tie's backend
    iunfold apply.revokeLens
    iintro !> %B %rs HBT HRO
    iunfold srvBkTie at HBT
    icases HBT with %hB
    subst hB
    ihave #Hl := srvRestOwnH_lens_revoke (GF := GF) B hlp M al ast lp cl
    icases Hl $$ %rs HRO with ⟨Hrb, %hlp', Hbe, Hcl⟩
    iframe Hrb Hbe Hcl
    isplitr
    · iunfold srvBkTie; ipureintro; rfl
    ipureintro; exact hlp'
  isplitr
  · -- the lessor's backend contract on the tie's backend
    iintro !> %B HBT
    iunfold srvBkTie at HBT
    icases HBT with %hB
    subst hB
    isplitr
    · iunfold srvBkTie; ipureintro; rfl
    unfold apply.bkWT
    rw [show mvcc.leaseName = go!"lease" from rfl]
    iunfold lessorApplyOk at Hlbe
    -- (D11 (b) slice 4) at the default client resource, whose put right is `True`
    iapply lease.lessorBackend_RbP_mono
    isplitl
    · iapply Hlbe $$ %B %W %Pk %g %(lease.lessorBeOn lp B.be) %(fun _ => iprop(True)) %hlp HB Hhook [] []
      · ipureintro; exact hgnn
      · iapply lessorBeOn_lens
    iintro !> %r %kb %vb -
    iapply backend.rbUpdS_true
  · -- the checkpoint's put right, from the write right
    iintro !> %B HBT Hrw
    iunfold srvBkTie at HBT
    icases HBT with %hB
    subst hB
    isplitr
    · iunfold srvBkTie; ipureintro; rfl
    ihave #Hl := srvRestRWH_lessorLens (GF := GF) B.γB al ast lp cl B.be
    iapply Hl $$ Hrw

/-- The installed writer can build the ordinary lessor contracts without
authorizing arbitrary lease updates. A call of the ordinary grant method
carries its own backend proof. The guarded method uses its writer close. -/
theorem snap_isApplyLessorAt [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] {U : w64 → Option (List GoString)}
    (hGL : lease.lessor.GetLease.spec (GF := GF) (hG := hG))
    (hAt : lease.lessor.Attach.spec (GF := GF) (hG := hG))
    (hDt : lease.lessor.Detach.spec (GF := GF) (hG := hG))
    (hSRD : lease.lessor.SetRangeDeleter.spec (GF := GF) (hG := hG))
    (hLk : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (hGrant : lease.lessor.Grant.specDomain (GF := GF) (hG := hG))
    (hCk : lease.lessor.Checkpoint.spec (GF := GF) (hG := hG))
    (hTTL : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (hRv : lease.lessor.Revoke.specDomain (GF := GF) (hG := hG))
    (M : auth.AuthMode) (al ast lp cl : Loc) (d' : mvcc.KBReal) (γ : mvcc.api.MvccName)
    (W Pk : IProp GF) (g : GoFunc) (hgnn : g ≠ func.nil) (hlp : mvcc.leaseParams d'.P) {mt : w64}
    (Pr : GMap GoString backend.BktData → IProp GF) (RO : apply.RestM → IProp GF)
    (hro : RO = (srvRestOwnH M d'.γB cl (srvObjsOn al ast lp cl d'.be U)) ∨ RO = (fun _ => iprop(False))) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      lessorApplyOk lp ∗ lease.lessorCfg lp ∗
      lease.lF go!"minLeaseTTL" lp ↦□ mt ∗
      lease.lessorInv lp (mvcc.api.mvccLeases γ) ∗
      backend.isBackend d'.γB d'.P W Pk d'.be Pr ∗ backend.plHookRO d'.γB g ⊢
    apply.isApplyLessor (lease.lessorIface lp) γ mt (fun _ => Pk) g (srvBkTie d')
      RO iprop(False) := by
  iintro ⟨#Hpkg, #Hlbe, #Hlcfg, #Hmtc, #Hlinv, -, #Hhook⟩
  ihave #Hlspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave #Hmvpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  iapply apply.isApplyLessor_of_lessorInvP hGL hAt hDt hSRD hLk hGrant hCk hTTL hRv lp γ mt
    (fun _ => Pk) g (srvBkTie d') RO iprop(False)
    (fun _ r kb vb => backend.rbUpdS (fun _ => iprop(True)) (· = go!"lease") r (mvcc.rbSet r go!"lease" kb vb))
  iframe Hmvpkg Hlspkg Hlinv Hlcfg Hmtc
  isplitr
  · -- the revocation's lens, at the tie's backend
    iunfold apply.revokeLens
    iintro !> %B %rs HBT HRO
    rcases hro with hro | hro
    case inr => rw [hro]; iexfalso; iexact HRO
    rw [hro]
    iunfold srvBkTie at HBT
    icases HBT with %hB
    subst hB
    ihave #Hl := srvRestOwnH_lens_revoke (GF := GF) B hlp M al ast lp cl
    icases Hl $$ %rs HRO with ⟨Hrb, %hlp', Hbe, Hcl⟩
    iframe Hrb Hbe Hcl
    isplitr
    · iunfold srvBkTie; ipureintro; rfl
    ipureintro; exact hlp'
  isplitr
  · -- The ordinary caller supplies this exact backend at the default invariant.
    iintro !> %B HBT #Hgb
    iunfold apply.grantBackend at Hgb
    icases Hgb with ⟨%W0, #HB⟩
    iunfold srvBkTie at HBT
    icases HBT with %hB
    subst hB
    isplitr
    · iunfold srvBkTie; ipureintro; rfl
    unfold apply.bkWT
    rw [show mvcc.leaseName = go!"lease" from rfl]
    iunfold lessorApplyOk at Hlbe
    iapply Hlbe $$ %B %W0 %Pk %g %(lease.lessorBeOn lp B.be) %(fun _ => iprop(True)) %hlp HB Hhook [] []
    · ipureintro; exact hgnn
    · iapply lessorBeOn_lens
  isplitr
  · iintro !> %B %id %r %kb %vb -
    iapply backend.rbUpdS_true
  · -- `Checkpoint`: the write right is never issued
    iintro !> %B HBT Hf
    iexfalso; iexact Hf

theorem snap_isApplyLessorInstalled [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] {U : w64 → Option (List GoString)}
    (hGL : lease.lessor.GetLease.spec (GF := GF) (hG := hG))
    (hAt : lease.lessor.Attach.spec (GF := GF) (hG := hG))
    (hDt : lease.lessor.Detach.spec (GF := GF) (hG := hG))
    (hSRD : lease.lessor.SetRangeDeleter.spec (GF := GF) (hG := hG))
    (hLk : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (hGrant : lease.lessor.Grant.specDomain (GF := GF) (hG := hG))
    (hCk : lease.lessor.Checkpoint.spec (GF := GF) (hG := hG))
    (hTTL : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (hRv : lease.lessor.Revoke.specDomain (GF := GF) (hG := hG))
    (M : auth.AuthMode) (al ast lp cl : Loc) (d' : mvcc.KBReal) (γ : mvcc.api.MvccName)
    (W Pk : IProp GF) (g : GoFunc) (hgnn : g ≠ func.nil) (hlp : mvcc.leaseParams d'.P) {mt : w64}
    (Pr : GMap GoString backend.BktData → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      lessorApplyOk lp ∗ lease.lessorCfg lp ∗
      lease.lF go!"minLeaseTTL" lp ↦□ mt ∗
      lease.lessorInv lp (mvcc.api.mvccLeases γ) ∗
      backend.isBackend d'.γB d'.P W Pk d'.be Pr ∗ backend.plHookRO d'.γB g ⊢
    apply.isApplyLessor (lease.lessorIface lp) γ mt (fun _ => Pk) g (srvBkTie d')
      (srvRestOwnH M d'.γB cl (srvObjsOn al ast lp cl d'.be U)) iprop(False) :=
  snap_isApplyLessorAt (U := U) hGL hAt hDt hSRD hLk hGrant hCk hTTL hRv
    M al ast lp cl d' γ W Pk g hgnn hlp Pr _ (Or.inl rfl)

theorem snap_isApplyLessorLegacy (E : apply.AEnv GF) [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] {U : w64 → Option (List GoString)}
    (hGL : lease.lessor.GetLease.spec (GF := GF) (hG := hG))
    (hAt : lease.lessor.Attach.spec (GF := GF) (hG := hG))
    (hDt : lease.lessor.Detach.spec (GF := GF) (hG := hG))
    (hSRD : lease.lessor.SetRangeDeleter.spec (GF := GF) (hG := hG))
    (hLk : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (hGrant : lease.lessor.Grant.specDomain (GF := GF) (hG := hG))
    (hCk : lease.lessor.Checkpoint.spec (GF := GF) (hG := hG))
    (hTTL : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (hRv : lease.lessor.Revoke.specDomain (GF := GF) (hG := hG))
    (M : auth.AuthMode) (al ast lp cl : Loc) (d' : mvcc.KBReal) (γ : mvcc.api.MvccName)
    (W Pk : IProp GF) (g : GoFunc) (hgnn : g ≠ func.nil) (hlp : mvcc.leaseParams d'.P) {mt : w64}
    (Pr : GMap GoString backend.BktData → IProp GF)
    (hro : E.PrB = (fun _ _ => iprop(True)) → E.RO = (srvRestOwnH M d'.γB cl (srvObjsOn al ast lp cl d'.be U))) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      lessorApplyOk lp ∗ lease.lessorCfg lp ∗
      lease.lF go!"minLeaseTTL" lp ↦□ mt ∗
      lease.lessorInv lp (mvcc.api.mvccLeases γ) ∗
      backend.isBackend d'.γB d'.P W Pk d'.be Pr ∗ backend.plHookRO d'.γB g ⊢
    apply.isApplyLessor (lease.lessorIface lp) γ mt (fun _ => Pk) g (srvBkTie d')
      E.legacyRO iprop(False) := by
  refine snap_isApplyLessorAt (U := U) hGL hAt hDt hSRD hLk hGrant hCk hTTL hRv
    M al ast lp cl d' γ W Pk g hgnn hlp Pr E.legacyRO ?_
  by_cases h : E.PrB = (fun _ _ => iprop(True))
  · exact Or.inl ((E.legacyRO_eq h).trans (hro h))
  · exact Or.inr (E.legacyRO_installed h)

/-- Compatibility with callers that still supply a separate grant right. -/
theorem snap_isApplyLessorP [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] {U : w64 → Option (List GoString)}
    (hGL : lease.lessor.GetLease.spec (GF := GF) (hG := hG))
    (hAt : lease.lessor.Attach.spec (GF := GF) (hG := hG))
    (hDt : lease.lessor.Detach.spec (GF := GF) (hG := hG))
    (hSRD : lease.lessor.SetRangeDeleter.spec (GF := GF) (hG := hG))
    (hLk : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (hGrant : lease.lessor.Grant.specDomain (GF := GF) (hG := hG))
    (hCk : lease.lessor.Checkpoint.spec (GF := GF) (hG := hG))
    (hTTL : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (hRv : lease.lessor.Revoke.specDomain (GF := GF) (hG := hG))
    (M : auth.AuthMode) (al ast lp cl : Loc) (d' : mvcc.KBReal) (γ : mvcc.api.MvccName)
    (W Pk : IProp GF) (g : GoFunc) (hgnn : g ≠ func.nil) (hlp : mvcc.leaseParams d'.P) {mt : w64}
    (Pr : GMap GoString backend.BktData → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      lessorApplyOk lp ∗ lease.lessorCfg lp ∗
      lease.lF go!"minLeaseTTL" lp ↦□ mt ∗
      lease.lessorInv lp (mvcc.api.mvccLeases γ) ∗
      □ (∀ (id : w64) (r r' : GMap GoString backend.BktData),
        lease.leaseGranted (mvcc.api.mvccLeases γ) id -∗ backend.rbUpdS Pr (· = go!"lease") r r') ∗
      backend.isBackend d'.γB d'.P W Pk d'.be Pr ∗ backend.plHookRO d'.γB g ⊢
    apply.isApplyLessor (lease.lessorIface lp) γ mt (fun _ => Pk) g (srvBkTie d')
      (srvRestOwnH M d'.γB cl (srvObjsOn al ast lp cl d'.be U)) iprop(False) := by
  iintro ⟨#Hpkg, #Hlbe, #Hlcfg, #Hmtc, #Hlinv, -, #HB, #Hhook⟩
  iapply snap_isApplyLessorInstalled (U := U) hGL hAt hDt hSRD hLk hGrant hCk hTTL hRv
    M al ast lp cl d' γ W Pk g hgnn hlp Pr
  iframe Hpkg Hlbe Hlcfg Hmtc Hlinv HB Hhook

/-! (I-R; G1, D67 lead 21, codex-1 #92 7682774174) **The stores' contracts at the unissued write right** (`RW := False`,
the server's `srvEnvOk`): each clause that takes `RW` is vacuous, the others do not name it. -/

/-- An ordinary constructor can keep its original lessor contract.
At an installed backend the ordinary lease writes are unavailable, and
reads and checkpoint still have the same contracts. -/
theorem isApplyLessor_legacy (E : apply.AEnv GF) (le : GoInterface) (γ : mvcc.api.MvccName)
    (mt : w64) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF)
    (RW : IProp GF) :
    apply.isApplyLessor le γ mt Pk f BT E.RO RW ⊢
      apply.isApplyLessor le γ mt Pk f BT E.legacyRO RW := by
  by_cases h : E.PrB = (fun _ _ => iprop(True))
  · rw [E.legacyRO_eq h]
  rw [E.legacyRO_installed h]
  iintro #H
  iunfold apply.isApplyLessor at H
  icases H with ⟨#Htxn, %li, %Hli, -, -, #Hck⟩
  iunfold apply.isApplyLessor
  iframe Htxn
  iexists li
  iframe Hck
  isplitr
  · ipureintro; exact Hli
  isplitr
  · iintro !> %id %ttl %L %I %B %rs %Pre %Q %Post %U %w %ε %τ %D %Φ !>
      ⟨-, -, -, -, -, -, -, -, Hf, -⟩ -
    iexfalso; iexact Hf
  iunfold apply.revokeClause
  iintro !> %D !> %id %σ %L %rs %q %B %Pre %Q %Y %w %Φ !>
    ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, Hf⟩ -
  iexfalso; iexact Hf

theorem isApplyLessor_noRW (le : GoInterface) (γ : mvcc.api.MvccName) (mt : w64) (Pk : mvcc.KBReal → IProp GF)
    (f : GoFunc) (BT : mvcc.KBReal → IProp GF) (RO : apply.RestM → IProp GF) (RW : IProp GF) :
    apply.isApplyLessor (GF := GF) le γ mt Pk f BT RO RW ⊢ apply.isApplyLessor le γ mt Pk f BT RO iprop(False) := by
  iintro #H
  iunfold apply.isApplyLessor at H
  icases H with ⟨#Htxn, %li, %Hli, #Hg, #Hrv, -⟩
  iunfold apply.isApplyLessor
  iframe Htxn
  iexists li
  iframe Hg Hrv
  isplitr
  · ipureintro; exact Hli
  iintro !> %id %rem %B %Pre %Q %Post %Φ !> ⟨Hcs, Hwt, Hrt, HBT, Hf, %_⟩ HΦ
  iexfalso; iexact Hf

theorem isAlarmStore_noRW (st : Loc) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF)
    (RW : IProp GF) : apply.isAlarmStore (GF := GF) st Pk f BT RW ⊢ apply.isAlarmStore st Pk f BT iprop(False) := by
  iintro #H
  iunfold apply.isAlarmStore at H
  icases H with ⟨%Hn, #Hget, -, -⟩
  iunfold apply.isAlarmStore
  iframe Hget
  isplitr
  · ipureintro; exact Hn
  isplitr
  · iintro !> %id %at' %B %Pre %Q %Post %Φ !> ⟨%Hat, Hcs, Hwt, Hrt, HBt, HRW⟩ HΦ
    iexfalso; iexact HRW
  · iintro !> %id %at' %B %Pre %Q %Post %Φ !> ⟨Hcs, Hwt, Hrt, HBt, HRW⟩ HΦ
    iexfalso; iexact HRW

theorem isCluster_noRW (c : Loc) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF)
    (RO : apply.RestM → IProp GF) (RW : IProp GF)
    (Pr : mvcc.KBReal → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True)) :
    apply.isCluster (GF := GF) c Pk f BT RO RW Pr ⊢ apply.isCluster c Pk f BT RO iprop(False) Pr := by
  iintro #H
  iunfold apply.isCluster at H
  icases H with ⟨%Hn, #Hv, #Hid, #Hsv, #Hua, -⟩
  iunfold apply.isCluster
  iframe Hv Hid Hsv Hua
  isplitr
  · ipureintro; exact Hn
  iintro !> %d %di %b %B %Pre %Q %Post %Φ !> ⟨Hcs, Hwt, Hrt, HBt, Hd, HRW⟩ HΦ
  iexfalso; iexact HRW

/-- The auth store's contract at the unissued write right, at any backend `Pr` (`authApplyOkM` quantifies over it). -/
theorem snap_isAuthStoreNoRW (M : auth.AuthMode) (ast : Loc) (RD : IProp GF) (d' : mvcc.KBReal)
    (W Pk : IProp GF) (g : GoFunc) (hgnn : g ≠ func.nil)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) :
    authApplyOkM M ast RD ∗ backend.isBackend d'.γB d'.P W Pk d'.be Pr ∗ backend.plHookRO d'.γB g ⊢
    apply.isAuthStore (auth.authIface ast) (fun _ => Pk) g (srvBkTie d') RD M iprop(False) := by
  iintro ⟨#HisAuth, #HB, #Hhook⟩
  iunfold authApplyOkM at HisAuth
  iapply HisAuth $$ %d' %W %Pk %g %(iprop(False)) %Pr HB Hhook [] []
  · ipureintro; exact hgnn
  · iapply rwLens_false

/-! (R4, 2026-11-07) `snap_isApplyKV` and `snap_hookOk` deleted: the options' KV is `isApplyKV`'s
`□ isMvcc` of the store's handle, kept by the restore; the hook is the environment's `f`. -/

/-! ## The server's own interfaces -/

/-- The server as the new options' `RaftStatusGetter`: from `srvFieldsAt`'s `memberID` and
`srvLeadInv`, and `srvAtomics`' term invariant. -/
theorem snap_isRaftStatus
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hLead : EtcdServer.Leader.spec (GF := GF) (hG := hG))
    (hTerm : EtcdServer.Term.spec (GF := GF) (hG := hG))
    (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (Lk : TLink GF)
    (PrOld : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    -- (D1, 2026-12-14) the server's CI predicate, hook predicate and batch-lock data family (`isServerM`'s)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)]
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerM s γ ci TM E ρ γr (Lk := Lk) (PrW := PrOld) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) ⊢
    apply.isRaftStatus (interface.mkOk EtcdServer.ty.PointerType #s) := by
  iintro ⟨#Hpkg, #HS⟩
  iunfold isServerM at HS
  icases HS with ⟨-, -, -, ⟨%v, #Hf⟩, #Hat, -⟩
  iunfold srvFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hmid, #Hlead, -⟩
  iunfold srvAtomicsM at Hat
  icases Hat with ⟨-, #Hti, -⟩
  iunfold apply.isRaftStatus
  iexists ⟨go.GoType.PointerType EtcdServer.ty, #s⟩
  isplitr
  · ipureintro; rfl
  isplitr
  · iintro !> !> %Φ' - HΦ'
    iapply (hMID s v.memberID) $$ [] [HΦ']
    · iframe Hpkg Hmid
    inext; iintro -; iapply HΦ'; itrivial
  isplitr
  · iintro !> !> %Φ' - HΦ'
    iapply (hLead s) $$ [] [HΦ']
    · iframe Hpkg; iapply leadCell_read s _ _ $$ Hlead
    inext; iintro %l -; iapply HΦ'; itrivial
  · iintro !> !> %Φ' - HΦ'
    iapply (hTerm s) $$ [] [HΦ']
    · iframe Hti Hpkg
    inext; iintro %t' -; iapply HΦ'; itrivial

/-- The server as the new options' `SnapshotServer`, under the environment's `FS` (`srvEnvOk`'s
`E.FS = srvFS s`). -/
theorem snap_isSnapshotServer
    (hFS : EtcdServer.ForceSnapshot.spec (GF := GF) (hG := hG))
    (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (Lk : TLink GF)
    (PrOld : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    -- (D1, 2026-12-14) the server's CI predicate, hook predicate and batch-lock data family (`isServerM`'s)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)]
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerM s γ ci TM E ρ γr (Lk := Lk) (PrW := PrOld) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) ⊢
    apply.isSnapshotServer (interface.mkOk EtcdServer.ty.PointerType #s) E.FS := by
  iintro ⟨#Hpkg, #HS⟩
  iunfold isServerM at HS
  icases HS with ⟨-, -, -, ⟨%v, #Hf⟩, -⟩
  iunfold srvFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, %Henv, -⟩
  rw [Henv.1]
  iunfold apply.isSnapshotServer
  iexists ⟨go.GoType.PointerType EtcdServer.ty, #s⟩
  isplitr
  · ipureintro; rfl
  iintro !> !> %Φ' Hfs HΦ'
  iapply (hFS s) $$ [Hfs] [HΦ']
  · iframe Hpkg; iframe Hfs
  inext; iintro Hfs; iapply HΦ'; iexact Hfs

/-! ## The consistent indexer -/

/-- The consistent index as the new options' indexer, over `srvCiC`'s loaded states (`wp_ci_get`
returns `stLoaded γ st`, which is `st` for them; D22 receiver epochs, S8d, 2026-10-26: `srvCiC`
admitted unloaded states until then, over which the contract is false once `γ.m0.1 ≠ 0`, after a
snapshot). -/
theorem snap_isConsistentIndexer
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (Lk : TLink GF) (hMove : lkMoveK γ Lk iprop(True))
    -- (D1, 2026-12-14) the server's CI pair predicate (`isServerCI`'s)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP cl) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerCI s γ ci cl TRow.triv Lk CIP ⊢
    apply.isConsistentIndexer (ciIface ci) (srvCiC γ ci) := by
  iintro ⟨#Hpkg, #HCI⟩
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex
    $$ []
  · iPkgInit
  iunfold isServerCI at HCI
  icases HCI with ⟨-, #HisCI, #Hcons, -⟩
  iunfold apply.isConsistentIndexer
  iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩
  isplitr
  · ipureintro; rfl
  iintro !> %C %x %HC
  obtain ⟨cq, cst, cb, crt, hC, hcp, hld, hx⟩ := HC
  subst hC hx
  iintro %Φ' !> Hpre HΦ'
  iapply (wp_wand (Φ := fun w => iprop((
      iprop(applyThreadQ γ cq cst ∗ applyBackend γ ci cb ∗ ciRaftTerm γ.ci crt) -∗ Φ' #(ciEff γ cst.k)) ∗
      (⌜w = #(ciEff γ cst.k)⌝ ∗ applyThreadQ γ cq cst ∗ applyBackend γ ci cb ∗ ciRaftTerm γ.ci crt))))
    $$ [Hpre HΦ']
  · iapply (wp_frame_step_l' (by rfl) Std.LawfulSet.subset_refl)
    iframe HΦ'
    icases Hpre with ⟨Hcst, Hcb, Hcrt⟩
    iapply (wp_ci_getQ (Rw := TRow.triv) hCIg (CIP γ.reg γ.dn) γ cq ci cb crt cst hcp Lk
      hMove) $$ [Hcst Hcb Hcrt]
    · iframe Hcipkg Hcons HisCI; iframe Hcst Hcb Hcrt
      ileft; ipureintro; exact stLoaded_self_k0 γ cst hld
    iintro ⟨Hcst, Hcb, Hcrt⟩
    rw [hld]
    iframe Hcst Hcb Hcrt
    ipureintro; rfl
  · iintro %w ⟨HΦ', %Hw, HP⟩
    subst Hw
    iapply HΦ' $$ HP

end proof
end EtcdGrove
end Perennial
