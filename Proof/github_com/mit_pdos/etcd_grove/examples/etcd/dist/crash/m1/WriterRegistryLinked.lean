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

/-- I-L. The opener's link at the generation's read names, whose storage registry is the run's `r`, not the
member's: `openLinkB`'s fact ignores `reg` (D67 lead 17). -/
theorem openLinkU_writer_reg (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (img : GooseLocalGS etcdDistGF → w64 → Data → IProp etcdDistGF)
    (eqD : Data → Data → Prop) (p : BackendPU etcdDistGF) (L : GooseLocalGS etcdDistGF)
    (ρ : ReqNames) (k0 : Nat) (γl : GName) (Lk : TLink etcdDistGF) (r : GName)
    (hρ : ρ.rd.raft = ⟨{ (memberClD c d bl).γ with reg := r }, [], W64 0⟩) (hc : ρ.rd.kv.c0 = W64 0) :
    letI : GooseLocalGS etcdDistGF := atCtxD L;
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtxD L⟩;
    srvRaftLogInv (GF := etcdDistGF) ρ.rd.raft ⊢
      (FDB (memberDataNU c d bl i) img eqD p L).openLinkU (writerLink Lk ρ.rd k0 γl) ρ.rd k0 := by
  letI : GooseLocalGS etcdDistGF := atCtxD L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtxD L⟩
  iintro #Hlog
  ihave #Hc := bootLinkCert_writer Lk ρ.rd k0 γl $$ Hlog
  simp only [FDB]
  iunfold openLinkB
  iframe Hlog Hc
  isplitr
  · ipureintro; rw [hρ]; exact ⟨rfl, rfl, rfl, hc⟩
  iunfold srvRaftLogInv at Hlog
  icases Hlog with ⟨-, -, #Hlb, -⟩
  iexact Hlb

end X04
end Perennial.EtcdGrove.etcd_dist.Skel
