/- Resources returned by the nonempty snapshot walk at the selected writer. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingApplyLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingHooks
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvStore

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust
open mvcc.api (mvccLeases)

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.raft.v3.Assumptions] [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- The new writer holds the received image's prefix. The timer is already
armed, so the physical swap and Restore supply the two withdrawal rights
that `incomingApplyKV` packs into the guarded row. -/
def incomingWalkPost (s ep : Loc) (sv : SnapshotM) (γ : ApplyNames) (ci : Loc) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (d : mvcc.KBReal) (D : backend.Data) (A' : List EntryModel)
    (x : apply.ApplyKV) (dd : GoString) (hk : Loc) (S : SrvStore GF) (γn : NetNames GF)
    (t : Loc) (c : TrN GF) (idm : w64) (lp al ast cl : Loc)
    (memI : GMap w64 apply.MemberM) (quota : w64) (wad : time.Duration) (Lr : List w64)
    (recs : List (w64 × w64 × w64)) (U : List w64) (reqOf : w64 → w64)
    (fresh : Bool) (k0 : Nat) (γil gCI p : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (pathAt : BNames → Fs.Ino → IProp GF := fun B J =>
      backend.bPathQ B.db (config.backendPathOf dd) srvRowShare J) : IProp GF :=
  let q := (1 : Qp).half.half
  let cls := γr.raft.raft.cl
  let tag := some (uint.nat sv.Metadata'.Index')
  let Lk := crLink (GF := GF) γr ρ.lw k0 γil
  let CIP := if fresh then ciSavedFreshAt (GF := GF) gCI ρ.lw cls else ciSavedAt gCI cls
  let Trip := if fresh then freshCITriple (GF := GF) ρ.lw else srvCITriple
  let TMn := if fresh then freshClaimRow cls tag ρ.lw Ir Q else rtClaimRow cls tag ρ.lw Ir Q
  let T := if fresh then freshRtMeta (GF := GF) cls tag ρ.lw else rtMeta cls tag
  let C := fun α : ApplyNames => {srvApi.srvChan (GF := GF) α ρ.lw with loan := true}
  let r := (backend.rbData d.P D).insert go!"lease" (((backend.rbData d.P D).lookup go!"lease").getD ∅)
  let log := kvModel γr.kv A'
  let cp := crevOf γr.kv A'
  iprop(∃ (d' : mvcc.KBReal) (π0 : ApplyPhys) (g : GoFunc) (up' : Loc)
      (opts' : apply.ApplierOptions) (L : List w64) (spc : Loc)
      (w0 : GoInterface) (RD0 : IProp GF) (lg : Loc) (ua : GoInterface) (isN J' : Fs.Ino),
    ⌜d'.P = d.P ∧ π0.bP = d.P ∧ d'.cm = true ∧ π0.m0 = (sv.Metadata'.Index', π0.m0.2) ∧ mvcc.bridgeParams d'.P ∧
      (∀ f, (netRh γn).member f → f ≠ idm → f ∈ L) ∧ g ≠ func.nil ∧
      opts'.Logger' = lg ∧ opts'.KV' = E.kv ∧
      opts'.AlarmStore' = al ∧ opts'.AuthStore' = auth.authIface ast ∧
      opts'.Lessor' = lease.lessorIface lp ∧ opts'.Cluster' = cl ∧
      opts'.ConsistentIndex' = ciIface ci ∧ opts'.Backend' = srvBeIface d'.be ∧
      opts'.QuotaBackendBytesCfg' = quota ∧ opts'.WarningApplyDuration' = wad ∧
      opts'.RaftStatus' = interface.mkOk EtcdServer.ty.PointerType #s ∧
      opts'.SnapshotServer' = interface.mkOk EtcdServer.ty.PointerType #s⌝ ∗
    mvcc.prStamp d'.gx (srvPrI γr k0 π0.ls) ∗
    -- Preserve the held writer and its certificate through the stop and freeze paths.
    backend.isBackendS d'.γB d'.P (mvcc.api.mvccW d'.gx) (incomingPk γ π0 d.P TMn d'.γB)
      (incomingHeld T γ π0 d.P ρ.lw Ir Q d'.γB) iprop(True) d'.be
      (srvPrI γr k0 π0.ls) (incomingCert γr k0 γ π0 d.P d'.γB) ∗
    srvFreezeCert (snapγ γ π0 d'.γB) d'.P (srvPrI γr k0 π0.ls) (incomingCert γr k0 γ π0 d.P d'.γB) ∗
    backend.hooksAt d'.be (storage.hooksIface hk) ∗ structFieldRef EtcdServer go!"beHooks" s ↦□ hk ∗
    backend.isStopChansM d'.γB d'.P (mvcc.api.mvccW d'.gx) (incomingPk γ π0 d.P TMn d'.γB)
      d'.be (some isN) (srvPrI γr k0 π0.ls) ∗
    isServerCI s (snapγ γ π0 d'.γB) ci cls TRow.triv Lk CIP ∗
    crHookAt Trip q (snapγ γ π0 d'.γB) ci cls
      (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True))) ρ.lw #g ∗
    applyRegd (snapγ γ π0 d'.γB) ∗ srvBeRO d' ∗
    srvWAddr s ↦□ w0 ∗ srvLgAddr s ↦□ lg ∗
    waitOk w0 RD0 (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ∗
    backend.plHookRO d'.γB g ∗
    applyThreadQ (snapγ γ π0 d'.γB) q (snapSt (snapγ γ π0 d'.γB) sv.Metadata'.Index') ∗
    applyBackend (snapγ γ π0 d'.γB) ci (srvBeIface d'.be) ∗
    dghostVar E.γbe (DFrac.own q) (bkKey d') ∗ srvBemuReaderAt s E.γbe E.γlv ∗
    dghostVar E.γlv (DFrac.own (1 : Qp).half) false ∗ srvBeAddr s ↦{DFrac.own (1 : Qp).half} srvBeIface d'.be ∗
    lendRead ρ.lw false ∗ unbumpWit ρ.lw ∗ SnapshotRow.lendReturn p ρ.lw ∗
    SnapshotRow.timerOwn p E.γ d' q ∗ S.Tk d'.γB isN J' sv.Metadata'.Index' ∗
    authBeOn ast d'.be ∗ clusterBeOnU cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) ∗
    lease.lessorBeOn lp d'.be ∗ lease.leaseOwn (mvccLeases E.γ) Lr (mvcc.leaseItemsOf (mvcc.stateAfter log)) ∗
    lease.lessorRdOf (mvccLeases E.γ) ∗ lease.leaseHandles (mvccLeases E.γ) Lr ∗
    apply.domainGateAt E Lr ∗ srvTag E γr A' ∗
    apply.ltHalf E Lr ∗ apply.ltHalf E Lr ∗ apply.everOwn E (U ++ recs.map (·.1)) ∗
    □ ([∗list] x ∈ recs, lease.leaseReqIs (mvccLeases E.γ) x.1 (reqOf x.1)) ∗
    (∃ rd : GoFunc, lease.rdOwn (mvccLeases E.γ) rd ∗ mvcc.api.mvccDeleter rd E.γ) ∗
    apply.envAus E (C (snapγ γ π0 d'.γB)) ∗ apply.bkRT d' ∗
    backend.rbOwnIn d'.γB membership.clusterBkts (r.insert go!"alarm" ∅) ∗
    srvRestPart true E.authMode d'.γB (r.insert go!"alarm" ∅) ∗
    (membership.clusterMem cl memI ∗ membership.clusterVerTie cl (r.insert go!"alarm" ∅)) ∗ backend.bOpen d'.γB (srvOpenQ E.authMode) ∗
    backend.bkRPool d'.γB d'.P d'.be ∗
    mvcc.api.mvccOpen E.γ ∗
    mvcc.api.mvccBackend E.γ mvcc.api.TimerSlot.callerShare (mvcc.api.etcdStorage d')
      (incomingPk γ π0 d.P TMn d'.γB) ∗
    srvApi.wStQ E.γs E.stq log cp ∗ apply.cmpRight true E cp ∗ E.Wt none ∗
    trLive γn t c L ∗ srvLgReader s ∗
    epAppliedIAddr ep ↦ sv.Metadata'.Index' ∗ epAppliedTAddr ep ↦ sv.Metadata'.Term' ∗
    epDiskSnapAddr ep ↦ sv.Metadata'.Index' ∗ epMemSnapAddr ep ↦ sv.Metadata'.Index' ∗
    epConfStateAddr ep ↦ spc ∗ csOptA spc DFrac.discard sv.Metadata'.ConfState' ∗
    pathAt d'.γB J' ∗
    backend.bFile d'.γB (config.backendPathOf dd) ∗ alarmEmpty al d'.be ∗ E.RD ∗
    (∀ (E1 : apply.AEnv GF) (γk1 : KVNames) (γ1 : ApplyNames) (ci1 : Loc) (cl1 : Cluster),
      apply.backendOptsOk E1 (C (snapγ γ π0 d'.γB)) opts' -∗ srvLpCtx s γk1 γ1 ci1 cl1 E1 -∗
      apply.uberIs E1 (C (snapγ γ π0 d'.γB)) up' opts' ∗
        apply.uberOwn E1 (C (snapγ γ π0 d'.γB)) up' (apply.alarmChain E1.authOn false false)) ∗
    srvUberApplyAddr s ↦ (interface.mkOk apply.uberApplier.ty.PointerType #up' : GoInterface) ∗
    revAuth E x.log ∗
    snapAuthRowM E.authMode s E (C γ) ua ast γr A' d' (incomingPk γ π0 d.P TMn d'.γB) g ∗
    dghostVar π0.ck (DFrac.own apply.claimFrac38) (claimOfP d.P D) ∗ backend.okOwn d'.γB 0 ∗ RD0)

end Perennial.EtcdGrove.etcd_dist.Skel
