module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeasePrimaryPinnedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterSnapSelectedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RunCrFreshLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPublicStartLinked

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
/-- Start the pinned member at its initial generation. The backend families
keep the writer's live and held resources. The extra backend predicates at
boot and at each incoming snapshot are trivial. -/
theorem wp_startFreshPinned [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions] :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat) (π : NetProtoGS) (a : Inputs)
    (γw γd γf p γil gBoot : GName) (δ : ApplyNames) (s : Loc) (c0 : Nat)
    (ρ : ReqNames) (tag0 : Option Nat),
    let Mpin := (memberPinnedSeam cn dep bl i π a L γw γd γf δ p).modeAt s c0
    let IrB : Option Nat → backend.BNames → IProp etcdDistGF := fun _ _ => iprop(True)
    let QB : Option Nat → backend.BNames → w64 → IProp etcdDistGF := fun _ _ _ => iprop(True)
    EtcdServer.start.spec (GF := etcdDistGF) (hG := hG) (some Mpin) srvStopLeft (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) (some (1 : Qp).half.half)
      (ciSavedFreshAt gBoot ρ.lw) (hookWithNames δ (crHookAt (freshCITriple ρ.lw) (1 : Qp).half.half))
      (crFreshTMt ρ.lw IrB QB) tag0
      (crRestartMSt gBoot ρ.rd ρ.lw γil ρ.rd.raft.raft.boot.length (freshBootSeed gBoot ρ.lw))
      crRestartChan (crRestartRow p ρ.lw backend.backend.wp_Snapshot).be (crFreshTMht ρ.lw IrB QB) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cn dep bl i π a γw γd γf p γil gBoot δ s c0 ρ tag0 Mpin IrB QB
  have hQ : ∀ tag γ, ⊢ iprop(□ ∀ (x y : w64), ⌜uint.Z x ≤ uint.Z y⌝ -∗ QB tag γ x ==∗ QB tag γ y) := by
    intro tag γ
    iintro !> %x %y %_ -
    imodintro
    itrivial
  exact EtcdServer.wp_startCrFreshH_saved γil gBoot p ρ.lw backend.backend.wp_Snapshot
    ρ.rd ρ.rd.raft.raft.boot.length (some (1 : Qp).half.half) Mpin δ IrB QB tag0
    (memberPinned_mono cn dep bl i π a L γw γd γf δ p s c0)
    (memberPinned_primaryLaw cn dep bl i π a L γw γd γf δ p s c0)
    (fun tag => memberPinned_rmT cn dep bl i π a L γw γd γf δ p s c0
      (fun cl => crFreshTMt ρ.lw IrB QB cl tag)
      (TMfh := fun cl => crFreshTMht ρ.lw IrB QB cl tag))
    hQ
    (applyAll_snapFreshPinned L cn dep bl i π a γw γd γf p γil gBoot δ s c0
      backend.backend.wp_Snapshot ρ.lw IrB QB (fun _ => rfl) (fun _ => rfl))

/-- Public Start at the fresh pinned member. -/
theorem wp_StartFreshPinned [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions] :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat) (π : NetProtoGS) (a : Inputs)
    (γw γd γf p γil gBoot : GName) (δ : ApplyNames) (s : Loc) (c0 : Nat)
    (ρ : ReqNames) (tag0 : Option Nat) (ready : Bool) (high : Option (List EntryModel)) (pool : Bool),
    -- (#99 boot6) with the pool, `CompactHashCheck`'s spec (not linked yet)
    (pool = true → corruptionChecker.CompactHashCheck.spec (GF := etcdDistGF) (hG := hG)) →
    let Mpin := (memberPinnedSeam cn dep bl i π a L γw γd γf δ p).modeAt s c0
    let IrB : Option Nat → backend.BNames → IProp etcdDistGF := fun _ _ => iprop(True)
    let QB : Option Nat → backend.BNames → w64 → IProp etcdDistGF := fun _ _ _ => iprop(True)
    EtcdServer.Start.specF (GF := etcdDistGF) (hG := hG) (some Mpin) srvStopLeft (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) (some (1 : Qp).half.half)
      (ciSavedFreshAt gBoot ρ.lw) (hookWithNames δ (crHookAt (freshCITriple ρ.lw) (1 : Qp).half.half))
      (crFreshTMt ρ.lw IrB QB) tag0
      (crRestartMSt gBoot ρ.rd ρ.lw γil ρ.rd.raft.raft.boot.length (freshBootSeed gBoot ρ.lw))
      crRestartChan (crRestartRow p ρ.lw backend.backend.wp_Snapshot).be (crFreshTMht ρ.lw IrB QB) ready high pool := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cn dep bl i π a γw γd γf p γil gBoot δ s c0 ρ tag0 ready high pool hCHC Mpin IrB QB
  exact EtcdServer.wp_StartL_of_startF
    (wp_startFreshPinned L cn dep bl i π a γw γd γf p γil gBoot δ s c0 ρ tag0) ready high pool hCHC

end X04
end memberPin
end Perennial.EtcdGrove.etcd_dist.Skel
