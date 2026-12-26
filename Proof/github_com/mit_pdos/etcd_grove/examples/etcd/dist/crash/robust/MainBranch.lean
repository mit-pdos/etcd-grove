/- Lean-first (no Rocq counterpart).

**The branch of the member's program that runs etcd's own main, as theorem A takes it** (proposal, 2026-12-25; the Go is `p2-realmain`'s, not landed).

* `Deployment.withClientPlan` (moved out of `ThmA.lean`, unchanged).
* `mainBranch.law`: `EtcdMain(cv)` is safe from what theorem A holds after the initializer.
* `mainBranch.holds`: the member's disk lends its data directory, and the law holds of the lending. Theorem A and the cluster's start take it, one for each member.

**It is a hypothesis.** Nothing here proves it; the modules that can (`crash/m1/EtcdMain*Linked.lean`) import theorem A.

Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.LentNewServer
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseBootFloor
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainPkgTable
public import Proof.go_etcd_io.etcd.server.v3.embed.ServeClientsLaws
public import Proof.runtime.StartCell
public import Proof.google_golang_org.grpc.TracingOff

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Perennial
namespace EtcdGrove
namespace etcd_dist
open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- Keep the member configuration of the disk laws and take the client plan
from the deployment actually checked at startup. The Auth flag describes
what clients run. ConfigOf copies it, but memberCfg ignores it. -/
def Deployment.withClientPlan (d input : Deployment) : Deployment :=
  { d with
    cfg := { d.cfg with auth := input.cfg.auth }
    workloads := input.workloads
    nodes := input.nodes }

/-- **The program's package table**, at the metric registry `x`: what its initializers leave in the package state, and so the state in which etcd's main starts.
The law is stated at this table, not at any: `main`'s store to `grpc.EnableTracing` needs a table that says that no package of `grpcFixers` is initialized
(proposal A1 of #102). The program imports none of them (`memberStart.server_off`). -/
abbrev mainBranch.table (L : GooseLocalGS etcdDistGF) (x : prometheus.PromRegGS etcdDistGF) : GoString → IProp etcdDistGF :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  pkgInitOff grpcFixers (server.withMain.getIsPkgInit (GF := etcdDistGF) (hG := hG) (promreg_gs := x))

/-- **`EtcdMain(cv)` at member `i`, over a disk that lends the data directory (`l`)**, for the deployment `d` checked at startup with the client plan of `input`.
The rows are what theorem A holds after the package initializer: the package state, still open; the right to register promhttp's two metrics; the member's
configuration and address facts; the cluster's facts; the directory lent, with what gives it back; and what starts the member's links. -/
abbrev mainBranch.law (input : Deployment) {I : Robust.MemberDiskI etcdDistGF} (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (l : Robust.MemberDiskI.DirLend I (memberClD c d bl) etcdCQ (memberDataDir (Skel.memberNameD d i)))
    (lm : lease.Mode) (g : Option GName) (Addr : IProp etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF), L.goose_go_local_context = lctx →
    @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (cv : server.Config) (x : prometheus.PromRegGS etcdDistGF) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir) (γb γm : GName)
      (ds : MemberDur) (high : List EntryModel), D.hasProxy = false → (d.withClientPlan input).WellFormed →
    {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        embed.metricsRights (GF := etcdDistGF) (hG := hG) ∗ ownInitLb (mainBranch.table L x) ∅ ∗ threadTok ∗ configRepr cv (d.withClientPlan input) i ∗
        memberDistFacts c d bl i Addr ∗
        etcdstart.clusterFacts (memberClD c d bl).γ (memberClD c d bl).γk (memberClD c d bl).issued (memberClD c d bl).cnt (memberClD c d bl).wn
          (memberClD c d bl).fs (memberClD c d bl).gen ∗
        monoListLbOwn (c.view d.cfg.auth).kv.rlog high ∗ authExpiryCap d.cfg.auth c.γk ∗
        Fs.osInv ∗ Fs.osSharedInv R ∗ D.own R (memberDataDir (Skel.memberNameD d i)) qc ∗ Robust.memberLentRun l L qc D γb γm ds ∗
        startBoth d.cfg.auth g (c.view d.cfg.auth) (memberIdD d i) high ∗
        spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)) }}
      (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.EtcdMain)) (Val #cv))
    {{ RET #(); True }}

/-- **What theorem A takes for the etcd-main branch at member `i`** (see the file header): a lending of its disk's data directory, and the law over it. -/
abbrev mainBranch.holds (input : Deployment) (I : Robust.MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (lm : lease.Mode) (g : Option GName) (Addr : IProp etcdDistGF) : Prop :=
  ∃ l : Robust.MemberDiskI.DirLend I (memberClD c d bl) etcdCQ (memberDataDir (Skel.memberNameD d i)), mainBranch.law input c d bl i l lm g Addr

end etcd_dist
end EtcdGrove
end Perennial
end
