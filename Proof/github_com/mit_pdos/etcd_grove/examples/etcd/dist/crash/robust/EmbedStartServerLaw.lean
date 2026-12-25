/-
**`StartEtcd`'s server from the member-level laws** (`server/EmbedStartServer.lean` at `MemberDiskI.newServer.lawE` and `MemberDiskI.start.law`;
p2-su-start, 2026-12-24; Lean-first, no Rocq counterpart): what `StartEtcd` takes at `isMemberInitialized`, for one machine and one durable state of the
member's disk. Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.NewServerLawE
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.EmbedStartServer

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

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

/-- **`isMemberInitialized`'s reads for a member at rest**: from the member's code on its disk, the cluster's facts, an environment without a proxy and
the thread token, `embed.memberAsk` whose two outcomes are `NewServer` with and without the initial cluster. -/
theorem MemberDiskI.newServer.memberAsk_of_lawE [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (lm : lease.Mode) (au : Bool)
    (Addr : IProp etcdDistGF) (withRaft : Bool) (L : GooseLocalGS etcdDistGF) (Er : GoInterface → IProp etcdDistGF) (ds : MemberDur)
    (h : MemberDiskI.newServer.lawE I c d boot i lm au Addr withRaft L Er ds)
    (γm : GName) (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc) (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads) :
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    letI NS := server.newServerAt Er
      (fun srv ρ E₀ γl => I.built γm L ds srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) lm γl)
      (fun _ => True) cv lg (d.members.map peerOf) (serveMemberAt c au withRaft);
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
      zapLoggerOk lg ∗ configRepr cv d i ∗ memberDistFacts c d boot i Addr ∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen ∗
      (if lm = .revocable then iprop(I.code γm L ds ∗
          spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i))) else I.code γm L ds) ∗
      noProxyEnv (hG := hG) ∗ threadTok ⊢
    embed.memberAsk lg (server.memberWalDir cv) (fun rb => NS true rb) (NS false true) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro hv
  have h' := h γm cv lg hL ht hv
  iintro ⟨#Hp, #Hl, #Hc, Hd, Hf, Hi, Hnp, Htok⟩
  iapply server.nsStepE_memberAsk
  iframe Hnp Htok
  iapply h' $$ Hp Hl Hc Hd Hf Hi

end laws

end Robust
end etcd_dist
end EtcdGrove
end Perennial
