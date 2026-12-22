/- Lean-first (no Rocq counterpart).

# The crash cluster start (etcd_safe D6 T7; `notes/etcd-crash-t7.md`)

The member's precondition of its generations, for the crash cluster start `clusterStartDCC` (stated here at S0,
moved with its proof to `ClusterStartCC.lean` at P4-35: its proof applies P4's `member_crash_boot`, whose module
imports this one for `memberPcD`), the crash analogue of `clusterStartDC` (`etcd/dist/server/ClusterStartD.lean`),
for etcd_safe's `EtcdBootC` and for k8s's `K8sBootC` (`notes/k8s-crash-scope.md` on `k8s-crash-scope/2026-12-01`,
"Interface check": option (a)).

* `memberDistFacts`, `memberClOf`, `memberDirCfg`, `memberClD`, `memberCfgD`, `memberIdD`, `memberPcD`: member `i`'s
  precondition of its generations (design §4.2's `Pc i L`), moved verbatim from `MemberCrashBoot.lean` (branch
  `row3-reader/2026-11-28`) so that they need neither the crash assembly nor the backend's interim
  crash axioms (C-I1) that assembly rests on.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberGen
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.ClusterStartD
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootSkel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentClass

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

/-! ## The member's precondition -/

section facts
variable {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
  [GoGlobalContext] [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **What member `i`'s generations take of the start besides `memberGen`** (persistent):
`memberShareD`'s address facts: every member's peer address set to etcd's peer protocols of the cluster
(`peerAddrFactsAt`) and the member's client address set to serve etcd's table at the cluster's view
(`etcdAddrAt`). Global ghost state: every generation has them. (B4 S8, 2026-12-04) And the member's node's boot
token at the bootstrap log `boot` (`nodeBootG`, from the start's slice): a first start's leftovers after a crash
need it again (`memberCrash.memberSlotIds`). -/
def memberDistFacts (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (Addr : IProp GF := etcdAddrAt ((d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).client) (c.view d.cfg.auth) (d.ids.getD i (W64 0))) : IProp GF :=
  iprop(peerAddrFactsAt c.net (dirD d) c.γ c.γk (cmsD d) ∗
    Addr ∗
    nodeBootG c.γ.cl srvClusterN (distPs d) (distCtxs d) (d.ids.getD i (W64 0)) (LogEntry.toEntries boot 0))

instance memberDistFacts_persistent (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (Addr : IProp GF) [Persistent Addr] :
    Persistent (memberDistFacts (GF := GF) c d boot i Addr) := by
  unfold memberDistFacts; infer_instance

/-- The member's cluster names (`MemberCl`) from the start's (`ClusterNames`), its peers `ps`, their contexts
and the bootstrap log `boot` (as `memberShareD` reads them). -/
def memberClOf (c : ClusterNames) (ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry) : MemberCl :=
  ⟨c.γ, c.γk, c.issued, c.cnt, c.wn, c.fs, c.gen, ps, ctxs, LogEntry.toEntries boot 0⟩

/-- **The configuration's directories** (what `memberGen` reads of a configuration: `wal.bootRes`'s data and WAL
directories, `memberRestart`'s data directory): member `i`'s data directory `memberDataDir name` and its dedicated
WAL directory, every other field zero. The program's own configuration (`memberCfg`) has the same two fields. -/
def memberDirCfg (dd : GoString) : go_etcd_io.etcd.server.v3.config.ServerConfig :=
  { (zeroValDef : go_etcd_io.etcd.server.v3.config.ServerConfig) with
    DataDir' := dd, DedicatedWALDir' := srvWalDirOf dd }

/-- Member `i`'s cluster names at the deployment's peers and contexts (`memberShareD`'s). -/
abbrev memberClD (c : ClusterNames) (d : Deployment) (boot : List LogEntry) : MemberCl :=
  memberClOf c (distPs d) (distCtxs d) boot

/-- Member `i`'s directories' configuration (`memberDirCfg` at its data directory). -/
abbrev memberCfgD (d : Deployment) (i : Nat) : go_etcd_io.etcd.server.v3.config.ServerConfig :=
  memberDirCfg (memberDataDir (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).name)

/-- Member `i`'s id. -/
abbrev memberIdD (d : Deployment) (i : Nat) : w64 := d.ids.getD i (W64 0)

/-- **Member `i`'s generation `L`, before its boot** (design §4.2's `Pc i L`): `memberPc` at the start's names
`c`, the peers `distPs d`, their contexts `distCtxs d` and the bootstrap log, at member `i`'s id and data
directory, with the start's address facts (`memberDistFacts`). -/
def memberPcD (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (L : GooseLocalGS GF) :
    IProp GF :=
  iprop(memberPc (memberClD c d boot) (memberCfgD d i) (memberIdD d i) L ∗ memberDistFacts c d boot i)

end facts

end etcd_dist
end EtcdGrove
end Perennial

end
