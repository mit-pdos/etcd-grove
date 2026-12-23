/- The concrete Maintenance methods run through the same registered
receiver, interceptor chain and server pools. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintAlarmDispatchLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintDefragDispatchLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintStatusDispatchLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMoveLeaderDispatchLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintDowngradeDispatchLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintStatusCalleeLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProofMode Net EtcdPb etcd_dist mvcc.api
open go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- All the Maintenance entries of the distributed workload. The hash
method gets its committed answer from the server's state. The two GET
premises concern the request and apply protocols. The backend contract
has the live reader loan for precisely the span of the defrag call. Downgrade reads
the cluster version (`etcdhttp.verSrvOk`). -/
theorem maintenance_served_at [HasExt reflectExt] [ErrorStringLeaf] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
    (γ : ServerRaftNames) (γk : KVNames) (ρ : ReqNames) (hm : v3rpc.memberOf γ γk ρ.rd)
    (hc : apply.chainCompacts ρ.rd.kv.ch0 = true)
    (s pm : Loc) (C : v3rpc.GrpcCfg GF) (E : apply.AEnv GF) (wl : Option KVWl)
    (hprop : alarmListProposable s E ρ) (happly : alarmListApplied E ρ)
    (hA : C.A = v3rpc.srvKVAnsM ρ.kv.au s E ρ ρ.rd wl (W64 0) [] .none 0 none)
    (hE : C.E = E) (il im iu : GoFunc) (sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface)) (q pw ql pc pa : Loc)
    (hregs : v3rpc.serverRegsOk q pw ql pc pa pm regs sregs) (HL : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗
      □ (|==> idCred ρ.ids 1) ∗ □ v3rpc.defragCallee s (defragCall s E) ∗ maintenanceAt s C pm ∗
      (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk il (srvLgReader s) Q) ∗
      (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk im iprop(True) Q) ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      srvRevokeBuilt s E ∗ srvRunPool s E ρ.rd ∗ srvVerPool s E ∗ etcdhttp.verSrvOk s ⊢
    grpcServes (etcdMaintSvc (hashAnswerOk γ γk)) [il, im, iu] sics regs sregs := by
  iintro ⟨#Hp, #Hreq, #Hread, #Hid, #Hcall, #Hm, #Hil, #Him, #Hiu, #Hb, #Hr, #Hv, #Hver⟩
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  -- (d4-status-srv) Status's calls on the server, from the reader's view
  ihave #Hscall := statusCalleeAt_of_read ρ.kv.au s E ρ.rd $$ [$Psrv $Hread]
  unfold grpcServes
  iintro !> %name %ent %h
  unfold etcdMaintSvc at h
  split at h
  · next hn =>
      subst name
      cases h
      ihave H := defrag_served_at ρ s pm C E wl hA hE il im iu sics regs sregs q pw ql pc pa hregs HL $$ []
      · iframe #
      iExactEq H; rfl
  split at h
  · next hn =>
      subst name
      cases h
      ihave H := hashKV_served_at γ γk ρ hm hc s pm C E wl hA hE il im iu sics regs sregs
        q pw ql pc pa hregs HL $$ []
      · iframe #
      iExactEq H; rfl
  split at h
  · next hn =>
      subst name
      cases h
      ihave H := alarm_served_at ρ s pm C E wl hprop happly hA hE il im iu sics regs sregs
        q pw ql pc pa hregs HL $$ []
      · iframe #
      iExactEq H; rfl
  split at h
  · next hn =>
      subst name
      cases h
      ihave H := status_served_at ρ s pm C E wl (fun _ => True) hA hE il im iu sics regs sregs
        q pw ql pc pa hregs HL $$ []
      · iframe #
      iExactEq H; rfl
  split at h
  · next hn =>
      subst name
      cases h
      ihave H := moveLeader_served_at ρ s pm C E wl hA hE il im iu sics regs sregs
        q pw ql pc pa hregs HL $$ []
      · iframe #
      iExactEq H; rfl
  split at h
  · next hn =>
      subst name
      cases h
      ihave H := downgrade_served_at ρ s pm C E wl hA hE il im iu sics regs sregs
        q pw ql pc pa hregs HL $$ []
      · iframe #
      iExactEq H; rfl
  cases h

end Perennial.EtcdGrove.CorruptionCheck

end
