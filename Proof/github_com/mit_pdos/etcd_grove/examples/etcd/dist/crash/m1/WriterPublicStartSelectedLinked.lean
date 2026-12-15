module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPublicStartLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterStartSelectedLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

section memberPin
open Iris.ProgramLogic Robustness Net etcdstart github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
open WalKeepR

open mvcc.api (mvccLeases)
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 6000000
variable (L : GooseLocalGS etcdDistGF)

open Perennial.EtcdGrove.Robust
open _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org
/-- Public Start at the pinned member's restart. -/
theorem wp_StartRestartPinned [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions] :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat) (π : NetProtoGS) (a : Inputs)
    (γw γd γf p γil gBoot ρw : GName) (δ : ApplyNames) (s : Loc) (c0 : Nat)
    (ρ : ReqNames) (tag0 : Option Nat) (ready : Bool) (high : Option (List EntryModel)),
    let Mpin := (memberRestartPinnedSeam cn dep bl i π a L γw γd γf δ ρw p).modeAt s c0
    let IrB : Option Nat → backend.BNames → IProp etcdDistGF := fun _ _ => iprop(True)
    let QB : Option Nat → backend.BNames → w64 → IProp etcdDistGF := fun _ _ _ => iprop(True)
    EtcdServer.Start.specF (GF := etcdDistGF) (hG := hG) (some Mpin) srvStopLeft (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) (some (1 : Qp).half.half)
      (ciSavedAt gBoot) (hookWithNames δ (crHookAt srvCITriple (1 : Qp).half.half))
      (crRestartTMt ρ.lw IrB QB) tag0
      (crRestartMSt gBoot ρ.rd ρ.lw γil ρ.rd.raft.raft.boot.length (restartBootSeed gBoot))
      crRestartChan (crRestartRow p ρ.lw backend.backend.wp_Snapshot).be (crRestartTMht ρ.lw IrB QB) ready high := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cn dep bl i π a γw γd γf p γil gBoot ρw δ s c0 ρ tag0 ready high Mpin IrB QB
  exact EtcdServer.wp_StartL_of_startF
    (wp_startRestartPinned L cn dep bl i π a γw γd γf p γil gBoot ρw δ s c0 ρ tag0) ready high

end X04
end memberPin
end Perennial.EtcdGrove.etcd_dist.Skel
