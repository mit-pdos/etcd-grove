/- W02. Assemble the constructor at X04's member. The first-start proof
preserves the actual crash and handover predicates, including at a member
that can later restart from an image. The bootstrap walk is the remaining
callee of this link. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealRowsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.NewServerFreshCoreLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeLend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUServerRows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalURows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.BootFreshWalkG
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.NewServerFreshMaps

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 320000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (a : Inputs)

/-- I-F, I-W, I-B. Recover the rows consumed after a successful first bootstrap.
The configuration pins the same member directory on both sides. -/
theorem fresh_serverRows (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    dataU.serverRows.law (member c d bl i a) L ∧ walU.serverRows.law (member c d bl i a) L := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  constructor
  · exact dataU.serverRows_holds (member c d bl i a) (memberDataNU c d bl i) (image c d bl)
      ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (W64 0) L rfl (fun _ hc => hc.1) (fun _ _ _ _ hn => hn)
  · intro cfg id cid γw w hc
    obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
    simp only at hL
    subst lc
    simp only [member, parts, ImgR.ofParts, memberParts, WalU.FW]
    exact WalU.walU_serverRows (GF := etcdDistGF) (hG := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩) (memberWalLoc (memberNameD d i)) cfg id cid γw w hc.1 hc.2
      (hc.2.trans (congrArg srvWalDirOf hc.1.symm))

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
