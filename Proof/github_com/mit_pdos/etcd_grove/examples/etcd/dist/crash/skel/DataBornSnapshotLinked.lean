/- I-S, I-W. Link the fresh snapshotter at the deployed member. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartSnapshotLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealFreshLinked

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (a : Inputs)
variable (L : GooseLocalGS etcdDistGF)

/-- I-S, I-W. The snapshot field of BornOpsOpen at the real member, for either directory mode. -/
theorem fresh_snapshot_fdb [_π : NetProtoGS] :
    ∀ cfg, (member c d bl i a).cfgOk cfg →
      dataU.bootstrapSnapshot.spec (hG := ⟨G, atCtx L⟩)
        ((member c d bl i a).FD L) cfg := by
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cfg hc
  exact dataU.bootstrapSnapshot_holdsB L (G := G) (wp_bootstrapSnapshotPre (hG := hG)).1
    (restart_held_snapshot L) (restart_clean_pin L) (memberDataNU c d bl i) (image c d bl)
    sameImage cfg hc.1.symm ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (seamLbStar c d i L)

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
