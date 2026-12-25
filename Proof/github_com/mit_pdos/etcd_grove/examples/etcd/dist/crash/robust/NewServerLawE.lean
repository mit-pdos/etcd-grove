/-
**Law (4) for our start code and for etcd's** (`p2-su-mlaw`, 2026-12-24): `MemberDiskI.newServer.lawE` is `MemberDiskI.newServer.law`
with the step `server.nsStepE` (`NewServerStep.lean`: every server configuration of the member, `isMemberInitialized`'s two reads, the
error `Er`) in the place of `MainLogger.nsStepB`, at one machine `L` and one durable state `ds` of the member's disk (`.fresh`: not
born, a first start; `.image x`: a restart).

The start code is chosen anew at every boot, and `ds` is any: so a member may switch between the two start codes at each crash.
What a disk remembers of a start is the interface's (`I.code γm L ds`), which has no server configuration in it.

`newServer.law_of_lawE`: at `errNe`, for every machine and disk, it gives the old law.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.NewServerFacade
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.NewServerStep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur)

section laws

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

/-- **(4) newServer, for either start code** (see the file header). -/
abbrev MemberDiskI.newServer.lawE [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (lm : lease.Mode := .none) (au : Bool := false)
    (Addr : IProp etcdDistGF := memberAddrD c d i)
    (withRaft : Bool := false)
    (L : GooseLocalGS etcdDistGF) (Er : GoInterface → IProp etcdDistGF) (ds : MemberDur) : Prop :=
  ∀ (γm : GName)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc),
    L.goose_go_local_context = lctx →
    @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d boot i Addr -∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen -∗
      (if lm = .revocable then iprop(I.code γm L ds ∗
          spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i))) else I.code γm L ds) -∗
      server.nsStepE Er
        (fun srv ρ E₀ γl => I.built γm L ds srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) lm γl)
        (fun _ => True) cv lg (d.members.map peerOf) (serveMemberAt c au withRaft))

/-- **The old law is an instance.** -/
theorem MemberDiskI.newServer.law_of_lawE [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (lm : lease.Mode)
    (au : Bool) (Addr : IProp etcdDistGF) (withRaft : Bool)
    (h : ∀ L ds, MemberDiskI.newServer.lawE I c d boot i lm au Addr withRaft L errNe ds) :
    MemberDiskI.newServer.law I c d boot i lm au Addr withRaft := by
  intro L γm ds cv lg hL ht
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro hv
  have h' := h L ds γm cv lg hL ht hv
  iintro Hp Hl Hc Hd Hf Hi
  iapply server.nsStepE_toB
  iapply h' $$ Hp Hl Hc Hd Hf Hi

end laws

end Robust
end etcd_dist
end EtcdGrove
end Perennial
