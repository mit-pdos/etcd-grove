/-
**Both arms of a member's program, with or without a discovery service** (discovery, 2026-12-28): `EtcdMainArm` and, for a deployment with
a discovery service, the calls of `MainLogger` and `EtcdMain` at the configuration that names it. Theorem A (`ThmA.lean`) proves the first arm of
a member without one (`configRepr`); with one, `NewServer` learns the initial cluster from the service (`v3discovery.JoinCluster`), and theorem
A takes both calls from here (`MemberArms.disc`). Without one there is nothing to give (`MemberArms.ofDirect`). Defs tier. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.EtcdMainArm
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.DiscoveryStart

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur)

section arm

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

/-- **What a member's run holds at the call of either arm** (theorem A's `Rg`): the address facts, the cluster's facts, the generation slot
with the run's token and credits, the floors' start rows, the lease spender's run, the floors' lower bound, the expiry cap, promhttp's rights. -/
def runRows [π : NetProtoGS] {I : MemberDiskI etcdDistGF} {c : ClusterNames} {d actual : Deployment} {boot : List LogEntry}
    {i : Nat} {g : Option GName} {Addr : IProp etcdDistGF} (A : EtcdMainArm I c d actual boot i g Addr) (γh γb : GName)
    (L : GooseLocalGS etcdDistGF) (high : List EntryModel) : IProp etcdDistGF :=
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(memberDistFacts (GF := etcdDistGF) c d boot i Addr ∗ memberCrash.memberClusterFacts (GF := etcdDistGF) (memberClD c d boot) ∗
    memberGenSlotM A γh γb L ∗ token (GF := etcdDistGF) γb ∗ £ 10 ∗ startBoth d.cfg.auth g (c.view d.cfg.auth) (memberIdD d i) high ∗
    spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)) ∗
    monoListLbOwn (c.view d.cfg.auth).kv.rlog high ∗ authExpiryCap d.cfg.auth c.γk ∗ embed.metricsRights (hG := hG))

/-- **The two calls at a member of a deployment with a discovery service**, in generation `L`: each is safe from `runRows` and the
service's start, at the member's configuration, which names the service (`configReprAt`). What they need beyond theorem A's own proof of the
calls at `configRepr`: `NewServer` at such a configuration (its bootstrap calls `JoinCluster`), and `JoinCluster`'s inputs from `discStart`. -/
def DiscoveryCalls [π : NetProtoGS] {I : MemberDiskI etcdDistGF} {c : ClusterNames} {d actual : Deployment} {boot : List LogEntry}
    {i : Nat} {g : Option GName} {Addr : IProp etcdDistGF} (A : EtcdMainArm I c d actual boot i g Addr) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (γh γb : GName) (high : List EntryModel) (tbl : GoString → IProp etcdDistGF) (σ0 : GMap GoString Bool)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config),
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  actual.WellFormed → L.goose_go_local_context = lctx → @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
  EtcdVerifyOff (GF := etcdDistGF) →
  (∀ lg : Loc,
    {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        zapLoggerOk lg ∗ threadTok ∗ configReprAt cv actual i ∗ startOver ∗ runRows A γh γb L high ∗ discStart d }}
      (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLogger)) (Val #cv)) (Val #lg))
    {{ RET #(); True }}) ∧
  (cv.Health' = go!"" →
    {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        threadTok ∗ configReprAt cv actual i ∗ ownInitLb (pkgInitOff grpcFixers tbl) σ0 ∗ runRows A γh γb L high ∗ discStart d }}
      (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.EtcdMain)) (Val #cv))
    {{ RET #(); True }})

/-- **Both arms of member `i`'s program** (see the file header). -/
structure MemberArms [π : NetProtoGS] (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d actual : Deployment) (boot : List LogEntry)
    (i : Nat) (g : Option GName) (Addr : IProp etcdDistGF) extends EtcdMainArm I c d actual boot i g Addr where
  disc : d.discovery ≠ [] → DiscoveryCalls toEtcdMainArm

/-- A member of a deployment without a discovery service: etcd's own main's arm is all there is. -/
def MemberArms.ofDirect [π : NetProtoGS] {I : MemberDiskI etcdDistGF} {c : ClusterNames} {d actual : Deployment} {boot : List LogEntry}
    {i : Nat} {g : Option GName} {Addr : IProp etcdDistGF} (h : d.discovery = []) (A : EtcdMainArm I c d actual boot i g Addr) :
    MemberArms I c d actual boot i g Addr :=
  { A with disc := fun h' => absurd h h' }

end arm

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
