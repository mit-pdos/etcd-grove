/-
**The service tables that a deployment's member can serve** (real start-up P11, group 5, 2026-12-25; Lean-first, no Rocq counterpart).

The crash theorems give a member one of three tables at its client address, and a KV floor `g` (`none`: it keeps none):

* `etcdSvcW` (`servedAs_plain`): KV, Lease, Watch, and Auth when auth is on. Every deployment with no maintenance client (`g = none` there; here any `g`).
* `etcdSvcMaintW` at the floor `kvFloorSeen g` (`servedAs_maint`): with Maintenance too, auth off. The deployments with a maintenance client.
* `withSnapshot` of it (`servedAs_snapshot`): with `Maintenance/Snapshot` too, auth off and one voter.

`Serve_dist.ServedAs … Svc` says what `embed.clientServer.law` needs of a table: the server that `v3rpc.Server` returned, over a ready member, serves it,
and it names neither the lock nor the election service. Linking tier: `servesOn_registeredOn`, `servesOff_registeredOn`, `servesOff_maintenanceOn` and
`snapshot_served_at` are linked results.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthServerLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintSnapshotMemberLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LockElectionServedLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2600000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode Net CorruptionCheck authon go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.etcd.server.v3.etcdserver.api

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt] [ExtSemantics netExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [π : NetProtoGS]

instance registrationAt_maintenance_persistent (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (wl : Option KVWl) (cs : GrpcSrvCfg GF) :
    Persistent (registrationAt maintenanceAt s E ρ wl cs) := by
  unfold registrationAt; infer_instance

/-- What the member's deployment gives it beside, if anything. -/
def Serve_dist.dfRow (df : Option (Loc → apply.AEnv GF → IProp GF)) (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  match df with
  | none => iprop(True)
  | some D => D s E

/-- **What a ready member of the cluster `c` holds to have its services served**: the server's views, its links to what the clients have seen (at the KV
floor `g`), and what its deployment gives it beside (`df`: the right to defragment, and the slots of the running backups). -/
def Serve_dist.readyRow (au : Bool) (g : Option GName) (c : ClusterNames) (mid : w64) (γn : NetNames GF)
    (df : Option (Loc → apply.AEnv GF → IProp GF)) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop(srvRunPool s E ρ.rd ∗ srvVerPool s E ∗ srvRevokeBuilt s E ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
    serveLink au g (c.view au) mid E ∗
    (bif au then iprop(srvAuthStoreOn s E.authMode E.RD ∗ server.memberRegistry E ρ.rd.raft) else iprop(True)) ∗
    kvWlIsM au (c.view au).kv none ∗ srvServeFacts s E cfg ∗ etcdstart.memberReadSlots s ρ.rd ∗ etcdstart.srvPeerCtl γn s mid ∗
    server.memberLeaseReady s E ρ.rd (c.view au).kv.lm ∗ srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
    Serve_dist.dfRow df s E)

/-- **The server that `v3rpc.Server` returned over a ready member serves the table `Svc`**; the thread's tokens (`srvGoRes`) come back. -/
abbrev Serve_dist.servesTable.law (au wr : Bool) (g : Option GName) (c : ClusterNames) (mid : w64) (γn : NetNames GF)
    (df : Option (Loc → apply.AEnv GF → IProp GF)) (Svc : GrpcSvc GF) : Prop :=
  ∀ (s : Loc) (ρ : ReqNames) (E : apply.AEnv GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γa : auth.AuthNames)
    (gs : Loc) (LP : List GoString → IProp GF) (cid mid' : w64) (R : v3rpc.WSrv GF),
  Robust.serveMemberAt c au wr ρ → ρ.kv.au = au → E.authMode = .on γa →
  (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      Serve_dist.readyRow au g c mid γn df s E ρ cfg ∗
      etcdstart.grpcUpMOn ρ.kv.au s E ρ ρ.rd none gs LP cid mid' R maintenanceAt ={⊤}=∗
    ∃ (cs : GrpcSrvCfg GF) (svcs : List GoString),
      grpcSrvNew gs cs.ics cs.sics svcs cs.regs cs.sregs ∗ LP svcs ∗ srvGoRes s ∗ registrationAt maintenanceAt s E ρ none cs ∗
      grpcServes Svc cs.ics cs.sics cs.regs cs.sregs)

/-- **The table `Svc` is one that the member serves from `embed`'s `serve`**, which registers the lock and election services beside its own. -/
structure Serve_dist.ServedAs (au wr : Bool) (g : Option GName) (c : ClusterNames) (mid : w64) (γn : NetNames GF)
    (df : Option (Loc → apply.AEnv GF → IProp GF)) (Svc : GrpcSvc GF) : Prop where
  served : Serve_dist.servesTable.law au wr g c mid γn df Svc
  noLockElection : ∀ (e l : GoInterface), ∀ x ∈ (v3electionpb.electionRegs e ++ v3lockpb.lockRegs l) ++
    (v3electionpb.electionSRegs e ++ v3lockpb.lockSRegs l), Svc x.1 = none

/-- **The table with no maintenance entry**, in each auth setting and lease mode, whatever the member's floor and `df` are. -/
theorem Serve_dist.servedAs_plain [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)] [ErrorStringLeaf]
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    (au wr : Bool) (g : Option GName) (c : ClusterNames) (mid : w64) (γn : NetNames GF) (df : Option (Loc → apply.AEnv GF → IProp GF))
    (hlp : leasePeersOk) (HL : srvLevels (GF := GF)) (Hms : v3rpc.ServerMethodSets) :
    Serve_dist.ServedAs au wr g c mid γn df (etcdSvcW (c.view au) none mid) := by
  refine ⟨?_, fun e l => etcdSvcW_lockElection (c.view au) none mid e l⟩
  intro s ρ E cfg γa gs LP cid mid' R hcg hau hM
  have hcg := Robust.serveCongrAt.basic hcg.1
  iintro ⟨#Pv3, #Psrv, Hrow, Hup⟩
  iunfold Serve_dist.readyRow at Hrow
  iunfold Serve_dist.dfRow at Hrow
  icases Hrow with ⟨#Hpool, -, #Hrev, #HreqM, #HrdM, #Hlb, Hlink, Hst, #Hpin, #Hsf, Hrr, Hpc, #Hlr, #Hcca, -⟩
  cases au with
  | true =>
    obtain ⟨hkv, hh, hai, hr, hc, hcl⟩ := hcg
    simp only [Bool.cond_true, serveLink, serveAuthLink]
    icases Hst with ⟨#Hstore, #Hreg⟩
    icases Hlink with ⟨⟨%γa', %hM', #Hhist, #Hlive⟩, -, -⟩
    obtain rfl : γa = γa' := by rw [hM] at hM'; cases hM'; rfl
    iunfold server.memberRegistry at Hreg
    ihave #Hregistry := Hreg $$ %γa %hM
    ihave #Hupd := tokRegistry_R1Upd ρ.rd.raft γa (c.view true).cl hai hcl $$ Hregistry
    ihave #Htls : iprop(□ (srvTLSId s -∗ False)) $$ []
    · iintro !> Htls
      iapply srvTLSId_false s $$ [$Htls $Hcca]
    imod Serve_dist.servesOn_registeredOn maintenanceAt s ρ E cfg mid (c.view true) γn gs LP cid mid' R γa hau hM hkv hh hr.symm hc HL Hms hlp
      $$ [Hpc Hup] with ⟨%cs, %svcs, Hnew, Hs, Hgo, -, Hreg', Hsv⟩
    · iframe Hpc Hup; iframe #
    imodintro
    iexists cs, svcs
    iframe Hnew Hs Hgo Hreg'
    have hs : etcdSvcW (GF := GF) (c.view true) none mid = etcdSvcOn (c.view true) mid := by
      funext name; simp [etcdSvcW, show (c.view true).auth = true from rfl]
    rw [hs]; iexact Hsv
  | false =>
    have hkv : kvCongr ρ.rd.kv (c.view false).kv := hcg
    simp only [Bool.cond_false, serveLink]
    icases Hlink with ⟨-, #Hlease, -⟩
    ihave Hpc := etcdstart.srvPeerCtl_procOk γn s mid $$ Hpc
    ihave #Hpin' : kvWlIs ρ.kv none $$ []
    · rw [show kvWlIs (GF := GF) ρ.kv none = kvWlIs (c.view false).kv none from kvWlIs_congr hkv.wlg none, ← kvWlIsM_false]; iexact Hpin
    imod Serve_dist.servesOff_registeredOn Serve_dist.kvNRim_law_of Hms maintenanceAt s ρ E cfg mid (c.view false) none γn gs LP cid mid' R rfl hau hkv HL
        _ (leaseEntriesAtMember s E ρ (c.view false) mid hkv hau hlp HL) (kaReadyAt_memberLeaseReady s E ρ (c.view false) mid)
      $$ [Hrr Hpc Hup] with ⟨%cs, %svcs, Hnew, Hs, Hgo, -, Hreg', Hsv, -⟩
    · iframe Hrr Hpc Hup; iframe #
    imodintro
    iexists cs, svcs
    iframe Hnew Hs Hgo Hreg' Hsv

/-- The Maintenance table and what `snapshot_served_at` still needs, over what `readyRow` holds at auth off (`servedAs_maint`, `servedAs_snapshot`). -/
private theorem servesMaint [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)] [ErrorStringLeaf]
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    (wr : Bool) (g : Option GName) (c : ClusterNames) (mid : w64) (γn : NetNames GF) (D : Loc → apply.AEnv GF → IProp GF)
    (hlp : leasePeersOk) (HL : srvLevels (GF := GF)) (Hms : v3rpc.ServerMethodSets)
    (hch : c.γk.ch0 = apply.alarmChain true false false)
    (hdef : ∀ (s : Loc) (E : apply.AEnv GF), isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ D s E ⊢
        □ v3rpc.defragCallee s (defragCall s E))
    (hget : ∀ s (E : apply.AEnv GF) (ρ : ReqNames), ρ.kv.au = false → E.authMode ≠ .any →
      ρ.kv.ch0 = apply.alarmChain true false false → alarmListProposable s E ρ ∧ alarmListApplied E ρ) :
    Serve_dist.servesTable.law false wr g c mid γn (some D)
      (etcdSvcMaintW (c.view false) none mid (hashAnswerOk ⟨c.γ, [], W64 0⟩ c.γk) (kvFloorSeen g)) := by
  intro s ρ E cfg γa gs LP cid mid' R hcg hau hM
  have hm := hcg.2
  have hk : kvCongr ρ.rd.kv c.γk := (Robust.serveCongrAt.basic hcg.1).basic
  have hany : E.authMode ≠ .any := by rw [hM]; intro h; cases h
  have hchain : ρ.rd.kv.ch0 = apply.alarmChain true false false := hk.2.2.1.trans hch
  have hc : apply.chainCompacts ρ.rd.kv.ch0 = true := by rw [hchain]; rfl
  obtain ⟨hp, hap⟩ := hget s E ρ hau hany hchain
  iintro ⟨#Pv3, #Psrv, Hrow, Hup⟩
  iunfold Serve_dist.readyRow at Hrow
  iunfold Serve_dist.dfRow at Hrow
  icases Hrow with ⟨#Hpool, #Hv, #Hrev, #HreqM, #HrdM, #Hlb, Hlink, -, #Hpin, #Hsf, Hrr, Hpc, #Hlr, #Hcca, HD⟩
  simp only [serveLink, Bool.cond_false]
  icases Hlink with ⟨-, #Hlease, #Hkvl⟩
  ihave #Hfl := rangeFloorOk_of_live g (c.view false) E $$ Hkvl
  ihave #Hdef := hdef s E $$ [$Psrv $HD]
  ihave #Hpin' : kvWlIs ρ.kv none $$ []
  · rw [show kvWlIs (GF := GF) ρ.kv none = kvWlIs (c.view false).kv none from kvWlIs_congr hk.wlg none, ← kvWlIsM_false]; iexact Hpin
  imod Serve_dist.servesOff_maintenanceOn Serve_dist.kvNRim_law_of Hms s ρ E cfg mid (c.view false) none γn gs LP cid mid' R rfl hau hk HL
      _ (leaseEntriesAtMember s E ρ (c.view false) mid hk hau hlp HL) (kaReadyAt_memberLeaseReady s E ρ (c.view false) mid)
      ⟨c.γ, [], W64 0⟩ hm hc hp hap (kvFloorSeen g)
    $$ [Hrr Hpc Hup] with ⟨%cs, %svcs, Hnew, Hs, Hgo, -, Hreg, Hsv⟩
  · iframe Hrr Hpc Hup; iframe #
  imodintro
  iexists cs, svcs
  iframe Hnew Hs Hgo Hreg
  iExactEq Hsv; rfl

/-- **The table with the Maintenance entries**, auth off: `Range` at the member's floor, `HashKV` at the cluster's committed history. -/
theorem Serve_dist.servedAs_maint [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)] [ErrorStringLeaf]
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    (wr : Bool) (g : Option GName) (c : ClusterNames) (mid : w64) (γn : NetNames GF) (D : Loc → apply.AEnv GF → IProp GF)
    (hlp : leasePeersOk) (HL : srvLevels (GF := GF)) (Hms : v3rpc.ServerMethodSets)
    (hch : c.γk.ch0 = apply.alarmChain true false false)
    (hdef : ∀ (s : Loc) (E : apply.AEnv GF), isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ D s E ⊢
        □ v3rpc.defragCallee s (defragCall s E))
    (hget : ∀ s (E : apply.AEnv GF) (ρ : ReqNames), ρ.kv.au = false → E.authMode ≠ .any →
      ρ.kv.ch0 = apply.alarmChain true false false → alarmListProposable s E ρ ∧ alarmListApplied E ρ) :
    Serve_dist.ServedAs false wr g c mid γn (some D)
      (etcdSvcMaintW (c.view false) none mid (hashAnswerOk ⟨c.γ, [], W64 0⟩ c.γk) (kvFloorSeen g)) :=
  ⟨servesMaint wr g c mid γn D hlp HL Hms hch hdef hget, fun e l => etcdSvcMaintW_lockElection (c.view false) none mid _ _ e l⟩

open backend.SnapshotPipe in
/-- **The table with the Snapshot entry too**, for a cluster whose one voter is the member (`eligible`). -/
theorem Serve_dist.servedAs_snapshot [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)] [ErrorStringLeaf]
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    (wr : Bool) (g : Option GName) (c : ClusterNames) (mid : w64) (γn : NetNames GF)
    (hlp : leasePeersOk) (HL : srvLevels (GF := GF)) (Hms : v3rpc.ServerMethodSets)
    (hch : c.γk.ch0 = apply.alarmChain true false false) (h : eligible c.γ)
    (digest : List w8 → List w8) (hashState : GoInterfaceOk → List w8 → IProp GF)
    (hNew : hashFactory hashState digest) (hdigest : ∀ bs, (digest bs).length = 32)
    (hdef : ∀ (s : Loc) (E : apply.AEnv GF), isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ server.srvLiveDf s E ⊢
        □ v3rpc.defragCallee s (defragCall s E))
    (hget : ∀ s (E : apply.AEnv GF) (ρ : ReqNames), ρ.kv.au = false → E.authMode ≠ .any →
      ρ.kv.ch0 = apply.alarmChain true false false → alarmListProposable s E ρ ∧ alarmListApplied E ρ) :
    Serve_dist.ServedAs false wr g c mid γn (some (fun s E => iprop(server.srvLiveDf s E ∗ snapshotReady c.γ E)))
      (withSnapshot (etcdSvcMaintW (c.view false) none mid (hashAnswerOk ⟨c.γ, [], W64 0⟩ c.γk) (kvFloorSeen g)) restore.bootImage digest) := by
  refine ⟨?_, fun e l => withSnapshot_lockElection (c.view false) none mid _ _ _ _ e l⟩
  haveI : ThreadBoundLe GF (2 ^ 29) := ⟨by have := ThreadBoundLe.le (GF := GF) (2 ^ 28); omega⟩
  have HT : 6 ≤ threadBound GF := by have := HL; unfold srvLevels srvLevelK srvRevokeK at this; omega
  intro s ρ E cfg γa gs LP cid mid' R hcg hau hM
  iintro ⟨#Pv3, #Psrv, Hrow, Hup⟩
  iunfold Serve_dist.readyRow at Hrow
  iunfold Serve_dist.dfRow at Hrow
  icases Hrow with ⟨#Hpool, #Hv, #Hrev, #HreqM, #HrdM, #Hlb, Hlink, Hst, #Hpin, #Hsf, Hrr, Hpc, #Hlr, #Hcca, ⟨#Hlive, #Hready⟩⟩
  imod servesMaint wr g c mid γn (fun s E => iprop(server.srvLiveDf s E ∗ snapshotReady c.γ E)) hlp HL Hms hch
      (fun s E => (sep_mono .rfl sep_elim_left).trans (hdef s E)) hget s ρ E cfg γa gs LP cid mid' R hcg hau hM
    $$ [Hlink Hst Hrr Hpc Hup] with ⟨%cs, %svcs, Hnew, Hs, Hgo, #Hreg, #Hsv⟩
  · iunfold Serve_dist.readyRow
    unfold Serve_dist.dfRow
    dsimp only
    iframe Hlink Hst Hrr Hpc Hup; iframe #
  simp only [snapshotReady, h, ↓reduceIte]
  icases Hready with ⟨%d, %N, %γslot, %q, #Hro, #Hobs, #Hslots⟩
  iunfold server.srvLiveDf at Hlive
  icases Hlive with ⟨-, %γp, #Hwt⟩
  imod snapshot_served_at s E ρ none cs d (.own (epochShare (1 : Qp).half.half.half)) γp (epochShare q) restore.bootImage digest hashState
      hNew.server hdigest N γslot HT $$ [] with #Hsnapshot
  · iframe HreqM HrdM Hreg Hro Hwt Hobs Hrev Hv Hslots
    repeat first | isplitr | iPkgInit
  imodintro
  iexists cs, svcs
  iframe Hnew Hs Hgo Hreg
  iapply serves_withSnapshot _ restore.bootImage digest cs $$ [$Hsv $Hsnapshot]

end Perennial.EtcdGrove.etcd_dist
end
