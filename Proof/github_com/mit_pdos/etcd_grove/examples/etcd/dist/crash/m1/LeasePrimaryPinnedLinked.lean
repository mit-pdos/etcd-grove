/- A fresh member and every restart use the same durable floor registry
for the lease-primary row and the installation ticket. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeasePrimaryEntryLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartPinnedLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2200000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
section memberSel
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
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

theorem memberPinned_primaryLaw (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (δ : ApplyNames) (p : GName) (s : Loc) (k0 : Nat) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    PrimaryLaw ((memberPinnedSeam c d bl i π a L γw γd γf δ p).modeAt s k0) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  exact ⟨(memberDataNU c d bl i).γr, rfl, rfl,
    fun T Th => memberPinned_primary c d bl i π a L γw γd γf δ p s k0 T Th⟩

theorem memberRestartPinned_primaryLaw (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (δ : ApplyNames) (ρw p : GName) (s : Loc) (k0 : Nat) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    PrimaryLaw ((memberRestartPinnedSeam c d bl i π a L γw γd γf δ ρw p).modeAt s k0) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  exact ⟨(memberDataNU c d bl i).γr, rfl, rfl,
    fun T Th => memberRestartPinned_primary c d bl i π a L γw γd γf δ ρw p s k0 T Th⟩

end X04
end memberSel
end Perennial.EtcdGrove.etcd_dist.Skel
