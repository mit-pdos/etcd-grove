/- I-L. First-start storage registries are local to the generation. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.BootLinkLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 620000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

namespace X04
open Perennial.EtcdGrove.Robust (atCtxD)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.storage.wal.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [go_etcd_io.raft.v3.Assumptions] [G : GooseGlobalGS .hasLC etcdDistGF]

/-- I-L. Use the member's original registry for the opener's witness.
The raft-log invariant and the writer's `ilLk` ignore the storage registry,
so the server keeps its actual link at the generation's read names. -/
theorem openLinkU_writer_reg (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (img : GooseLocalGS etcdDistGF → w64 → Data → IProp etcdDistGF)
    (eqD : Data → Data → Prop) (p : BackendPU etcdDistGF) (L : GooseLocalGS etcdDistGF)
    (ρ : ReqNames) (k0 : Nat) (γl : GName) (Lk : TLink etcdDistGF) (r : GName)
    (hρ : ρ.rd.raft = ⟨{ (memberClD c d bl).γ with reg := r }, [], W64 0⟩) (hc : ρ.rd.kv.c0 = W64 0) :
    letI : GooseLocalGS etcdDistGF := atCtxD L;
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtxD L⟩;
    srvRaftLogInv (GF := etcdDistGF) ρ.rd.raft ⊢
      (FDB (memberDataNU c d bl i) img eqD p L).openLinkU (writerLink Lk ρ.rd k0 γl) := by
  let ρ₀ : ReqNames := { ρ with rd := { ρ.rd with raft :=
    { ρ.rd.raft with raft := { ρ.rd.raft.raft with reg := (memberClD c d bl).γ.reg } } } }
  have hρ₀ : ρ₀.rd.raft = ⟨(memberClD c d bl).γ, [], W64 0⟩ := by
    dsimp only [ρ₀]
    rw [hρ]
  exact openLinkU_writer c d bl i img eqD p L ρ₀ k0 γl Lk hρ₀ hc

end X04
end Perennial.EtcdGrove.etcd_dist.Skel
