/- I-F, I-B. Link the fresh backend at the deployed member. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornBackend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealWalkLinked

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
open go_etcd_io.etcd.server.v3.etcdserver.cindex _root_.Perennial.go_etcd_io.etcd.server.v3.storage
open _root_.Perennial.go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org

variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (a : Inputs)

/-- I-B, I-F. The backend field of BornOpsOpen at the real member. -/
theorem fresh_backend_fdb [_π : NetProtoGS] (L : GooseLocalGS etcdDistGF)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hMS : bootstrapBackendMetaSnap.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hGlue : bornOpenGlue.law (G := G)) :
    ∀ cfg, (member c d bl i a).cfgOk cfg →
      dataU.bootstrapBackend.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FD L) cfg := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hT : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by rw [ht]; unfold etcdThreads; omega⟩
  have hR : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at hb; omega⟩
  intro cfg hc
  exact dataU.bootstrapBackend_holdsB (memberDataNU c d bl i) (image c d bl) sameImage
    ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L cfg hc.1.symm rfl
    (fun _ _ _ h1 h2 => Eq.trans h1 h2) (by change 2^48 - 1 + 7 + bootWB ≤ backend.wbInit; decide) (by trivial) hT hR
    (fresh_backend_exist L hMS) (fresh_exist_half L) hGlue
end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
