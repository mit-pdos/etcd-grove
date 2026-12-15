/- The KV part of the successful applySnapshot return. The timer is
already armed before NewUberApplier is used to rebuild the apply row. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingShareLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyKV
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyDefs
@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3 mvcc.api

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- Physical replacement leaves the logical apply state and the writer
name unchanged. The store builders can be read from the old applier. -/
theorem incomingEnvAus (ua : GoInterface) (E : apply.AEnv GF) (γ : ApplyNames)
    (π : ApplyPhys) (lw : GName) :
    apply.applierFor ua E {srvApi.srvChan γ lw with loan := true} ⊢
      apply.envAus E {srvApi.srvChan (γ.withPh π) lw with loan := true} := by
  exact applierFor_envAus_chan {srvApi.srvChan γ lw with loan := true} ua E

/-- The old backend is retired at SetBackend. The withdrawn quarter,
the apply thread's half and the invariant's quarter now suffice for
Restore. Keep the loaned compaction right at the old revision until
Restore itself exchanges it. -/
theorem incomingReleaseKV (hj : mvccBackend_join.law (GF := GF))
    (s : Loc) (γ : ApplyNames) (π : ApplyPhys) (E : apply.AEnv GF) (γr : ReadNames)
    (lw : GName) (ua : GoInterface) (x : apply.ApplyKV) (d : mvcc.KBReal)
    (L₀ Lr : List w64) (hkb : E.BkTie = srvBkTie d)
    (hwin : E.win = none) (hq : E.stq = (1 : Qp).half.half.half)
    (hns : ¬ clusterNoSnap γr.raft.raft.cl) :
    let C := {srvApi.srvChan (GF := GF) γ lw with loan := true}
    let C' := {srvApi.srvChan (GF := GF) (γ.withPh π) lw with loan := true}
    let Fr := clusterNoSnap γr.raft.raft.cl → E.lg = false;
    srvKVInvsU s E γr ∗ apply.applierFor ua E C ∗ srvApplyKVW E C ua x ∗
      inv shareN (srvShare E.γ d E.γl) ∗ srvShareQ E.γ d ∗ apply.ltHalf E L₀ ={⊤}=∗
      apply.envAus E C' ∗ mvccOpen E.γ ∗ mvccBackend E.γ 1 (etcdStorage d) (E.Pk d) ∗
      srvApi.wStQ E.γs (1 : Qp).half.half.half x.log x.crev ∗ apply.cmpRight true E x.crev ∗
      E.RD ∗ apply.ltHalf E Lr ∗ apply.ltHalf E Lr ∗ apply.domainGate E ∗
      (∃ up : Loc, ⌜ua = interface.mkOk (go.GoType.PointerType apply.uberApplier.ty) #up⌝ ∗
        apply.uberOwn E C up x.chain) ∗
      (∃ L : List w64, ⌜E.lg = true → L = L₀⌝ ∗ txn.leasesKnown L (mvcc.stateAfter x.log) ∗
        lease.lessorUserW (mvccLeases E.γ) L (mvcc.leaseItemsOf (mvcc.stateAfter x.log)) none) ∗
      (∃ γt : srvApi.WTNames, ⌜E.Wt = srvApi.winTok γt⌝ ∗
        srvApi.winTieInv (srvApi.kvNx γr) Fr (mvccLeases E.γ) E.γs γt ∗ srvApi.winTok γt none) := by
  intro C C' Fr
  iintro ⟨#Hkv,#Hfor,Ha,#Hsh,Hq,HL⟩
  ihave #Haus := incomingEnvAus ua E γ π lw $$ Hfor
  ihave ⟨#Htie,%hw⟩ := srvKVInvsM_winTie s E γr $$ Hkv
  ihave ⟨-,%hm⟩ := srvKVInvsM_kvStoreInvW s E γr $$ Hkv
  iunfold srvApplyKVW at Ha
  icases Ha with ⟨%wn,-,Ha⟩
  imod (haveI := hw.1; haveI := hw.2.1;
    srvApi.applyKV_free (Ch := C) E Fr (fun h => absurd h hns) wn ua x) $$ [$Htie $Ha] with Ha
  ihave Ha : apply.applyKV E C ua x $$ [Ha]
  · iExactEq Ha; rw [← hwin]
  iunfold apply.applyKV at Ha
  icases Ha with ⟨%up,%hup,Hup,Hown,Hco⟩
  iunfold apply.cmpOwn at Hco
  icases Hco with ⟨Ho,Hcr⟩
  iunfold apply.kvOwn at Hown
  icases Hown with ⟨⟨%c,Hw⟩,Hbk,Hlive,HRD⟩
  iunfold apply.kvBk at Hbk
  icases Hbk with ⟨%b,Hmv,Htok,-,Hb⟩
  ihave %hb : ⌜b = d⌝ $$ [Hb]
  · rw [hkb]; iunfold srvBkTie at Hb; iexact Hb
  subst b
  imod srvShare_lend hj E.γ d E.γl (E.Pk d) $$ Hsh Hmv Hq Htok with Hmv
  icases apply.cmpRight_agree true E x.log c x.crev $$ [$Hw $Hcr] with ⟨%hc,Hw,Hcr⟩
  subst c
  iunfold apply.leasesLive at Hlive
  icases Hlive with ⟨%L,#Hknown,Hu,Hlt,Hwt⟩
  iunfold apply.liveHalf at Hlt
  icases Hlt with ⟨Hlt,Hdom⟩
  imod ltHalf_agree_upd E L L₀ Lr $$ Hlt HL with ⟨%heq,Hl1,Hl2⟩
  iunfold srvApi.winTieRes at Htie
  icases Htie with ⟨%γt,%hwt,#Hinv,-⟩
  imodintro
  iframe Haus Ho Hmv Hcr HRD Hl1 Hl2 Hdom
  isplitl [Hw]; · rw [← hq]; iexact Hw
  isplitl [Hup]
  · iexists up; iframe Hup; ipureintro; exact hup
  isplitl [Hu]
  · iexists L; iframe Hknown
    isplitr; · ipureintro; exact heq
    rw [← hwin]; iexact Hu
  iexists γt
  isplitr; · ipureintro; exact hwt
  rw [← hm.2, ← hwt, ← hwin]
  iframe Hinv Hwt

/-- Install the new applier on the restored log. The new channel uses
the loaned compaction right. Both retirement rights remain in the
backend row, available for a subsequent snapshot replacement. -/
theorem incomingApplyKV (Hp : mvcc.api.persistent.law (GF := GF))
    (p : GName) (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (γL : GName) (s : Loc) (γ : ApplyNames) (ci : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (π : ApplyPhys) (P : backend.BParams) (d : mvcc.KBReal) (g : GoFunc)
    (up : Loc) (opts : apply.ApplierOptions) (w : GoInterface) (RD : IProp GF)
    (al ast lp cl : Loc) (ua : GoInterface) (x : apply.ApplyKV) (A : List EntryModel) (L : List w64)
    (hxl : x.log.length ≤ (kvModel γr.kv A).length)
    (hnl : ∀ (k : GoString) (id : w64),
      mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γr.kv A)) !! ⟨k⟩ = some id → id ∈ L)
    (hEw : E.win = none ∧ E.stq = (1 : Qp).half.half.half)
    (hany : E.authMode ≠ .any) (hon : E.authMode.isOn = true)
    (hopts : opts.AuthStore' = auth.authIface ast ∧ opts.Lessor' = lease.lessorIface lp)
    (Pr : GMap GoString backend.BktData → IProp GF) (TM : TMFam GF)
    (hpr : Pr ≠ fun _ => iprop(True)) :
    let α := snapγ γ π d.γB
    let T := TM α.ph d.γB P iprop(True) (fun _ => iprop(True))
    let E' := snapE E α T ci d g d.γB al ast lp cl d.be
      (membership.memUrls (memBoot γr.raft.raft.boot)) γL Pr true
    let C := {srvApi.srvChan (GF := GF) α ρ.lw with loan := true}
    let C₀ := {srvApi.srvChan (GF := GF) γ ρ.lw with loan := true}
    let log := kvModel γr.kv A
    let cp := crevOf γr.kv A
    let B := (SnapshotRow.guarded p hSnap).be s E' ρ.lw;
    (∀ (E1 : apply.AEnv GF) (γk : KVNames) (γ1 : ApplyNames) (ci1 : Loc) (cl1 : Cluster),
        apply.backendOptsOk E1 C opts -∗ srvLpCtx s γk γ1 ci1 cl1 E1 -∗
        apply.uberIs E1 C up opts ∗ apply.uberOwn E1 C up (apply.alarmChain E1.authOn false false)) ∗
      apply.backendOptsOk E' C opts ∗ srvLpCtx s ρ.kv α ci γr.raft.raft.cl E' ∗
      srvAuthStoreAddr s ↦□ auth.authIface ast ∗ srvLessorAddr s ↦□ lease.lessorIface lp ∗
      snapAuthRowM E.authMode s E C₀ ua ast γr A d (batchLockInv α T) g ∗
      srvUberApplyAddr s ↦ (interface.mkOk apply.uberApplier.ty.PointerType #up : GoInterface) ∗
      srvApi.wStQ E.γs E.stq log cp ∗ apply.cmpRight true E cp ∗ E.Wt none ∗ mvccOpen E.γ ∗
      mvccBackend E.γ TimerSlot.callerShare (etcdStorage d) (batchLockInv α T) ∗
      token γL ∗ backend.plHookRO d.γB g ∗
      lease.leaseOwn (mvccLeases E.γ) L (mvcc.leaseItemsOf (mvcc.stateAfter log)) ∗
      lease.lessorRdOf (mvccLeases E.γ) ∗ lease.leaseHandles (mvccLeases E.γ) L ∗ apply.ltHalf E L ∗ apply.domainGate E ∗
      (∃ rd : GoFunc, lease.rdOwn (mvccLeases E.γ) rd ∗ mvccDeleter rd E.γ) ∗ E.RD ∗
      srvBeAddr s ↦{DFrac.own (1 : Qp).half} srvBeIface d.be ∗
      dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d) ∗
      srvBeRO d ∗ backend.bkRPool d.γB d.P d.be ∗ apply.bkRT d ∗ dghostVar E.γlv (DFrac.own (1 : Qp).half) false ∗
      lendRead ρ.lw false ∗ unbumpWit ρ.lw ∗ SnapshotRow.lendReturn p ρ.lw ∗
      SnapshotRow.timerOwn p E.γ d (1 : Qp).half.half ∗ revAuth E x.log ∗ srvWAddr s ↦□ w ∗
      waitOk w RD (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ∗ RD ⊢
    |={⊤}=> ∃ x' : apply.ApplyKV,
      ⌜x'.log = log ∧ x'.chain = apply.alarmChain E.authOn false false ∧ x'.crev = cp⌝ ∗
      srvApplyKVM s E' ρ.wait α ρ.lw x' (kvAuth γr.kv A) B C := by
  intro α T E' C C₀ log cp B
  iintro ⟨Hnew,#Hopts,#Hlp,#Hast,#Hle,Hauth,Hua,Hst,Hcmp,Hwt,HmO,Hmv,Htok,#Hhk,Hlo,Hlr,Hrv,
    Hlt,Hdom,Hrd,HRD,Hbe,Hg,#Hro,Hpool,Hrt,Hlv,Hread,Hub,Hreturn,Htimer,Hrev,#Hw,#Hwok,HRD0⟩
  ihave ⟨#Hup,Hown⟩ := Hnew $$ %E' %ρ.kv %α %ci %γr.raft.raft.cl Hopts Hlp
  ihave Hauth := kvAuthM_snap_at (Ch := C₀) (γL := γL) C s γ ci E π P d g up opts al ast lp cl ua γr A
    hany hon hopts Pr TM true $$ [$Hup $Hast $Hle $Hauth]
  imod incomingShareGuarded Hp p hSnap s E' ρ.lw d (batchLockInv α T) rfl
    $$ [Hmv Hbe Hg Hpool Hrt Hlv Hread Hub Hreturn Htimer] with ⟨Hmv,-,HB⟩
  · simp only [E',snapE_γ,snapE_γbe,snapE_γlv]
    iframe Hmv Hbe Hg Hro Hpool Hrt Hlv Hread Hub Hreturn Htimer
  ihave Hdom : apply.domainGate E' $$ [Hdom]
  · iunfold apply.domainGate at Hdom
    iunfold apply.domainGate
    iintro %h
    have hr : apply.rawDomain E := by
      rcases h with h|h
      · exact Or.inl h
      exact absurd (congrFun h d) hpr
    ihave Hd := Hdom $$ %hr
    iExactEq Hd; rfl
  iapply snap_applyKV_at (γL := γL) (γA := α) (lw := ρ.lw) B C s γ ci E ρ γr π P d g up opts
    w RD al ast lp cl x A L (kvAuth γr.kv A) hxl hnl hEw Pr TM true
  iframe Hup Hown Hua Hst Hwt HmO Htok HB Hhk Hlo Hlr Hrv Hlt Hdom Hrd HRD Hrev Hauth Hw Hwok HRD0
  isplitl [Hcmp]; · iExactEq Hcmp; rfl
  iExactEq Hmv; rfl

/-- A snapshot can replace all leases. The writer moves to the incoming
prefix and the lessor publishes its new domain during Recover. -/
theorem incomingDomain (E : apply.AEnv GF) (r : ReadNames) (A B : List EntryModel)
    (L T : List w64) (hp : A <+: B)
    (he : E.lpRow ≠ none → ∀ id, id ∈ (appliedTableM r B).ids ↔ id ∈ T) :
    srvTag E r A ∗ srvRLogLb r.raft B ∗ apply.domainGate E ∗ lease.leaseHandles (mvccLeases E.γ) L ⊢
    ∃ D, lease.domainIn D (mvccLeases E.γ) L T True ∗
      (lease.domainOut D (mvccLeases E.γ) T -∗ lease.leaseHandles (mvccLeases E.γ) T ∗
        apply.domainGate E ∗ srvTag E r B) := by
  iintro ⟨Ht,#HB,Hg,Hh⟩
  ihave Ht := srvTag_mono E r _ _ hp $$ Ht
  by_cases h : E.lpRow = none
  · iexists none
    rw [lease.domainIn_none,lease.domainOut_none]
    iunfold lease.leaseRevokers
    iunfold apply.domainGate at Hg
    ihave Hd := Hg $$ %(Or.inl h)
    iframe Hh Hd
    iintro ⟨Hh,Hd⟩
    iframe Hh Ht
    iunfold apply.domainGate; iintro -; iexact Hd
  iunfold srvTag at Ht
  iunfold srvTag
  rw [ite_eq_left (Option.isSome_iff_ne_none.mpr h)]
  icases Ht with ⟨Hw,#Hrd⟩
  iexists some (leaseTags.writer (GF := GF) (mvccLeases E.γ) r B)
  simp only [lease.domainIn,lease.domainOut,lease.domainPre,lease.domainPost,
    Option.getD_some,ite_eq_left trivial]
  iframe Hh
  isplitl [Hw]
  · iapply leaseTags.write _ _ _ _ (he h); iframe Hw HB
  iintro ⟨Hh,Hw⟩; iframe Hh Hg Hw Hrd

end Perennial.EtcdGrove.etcd_dist.Skel
