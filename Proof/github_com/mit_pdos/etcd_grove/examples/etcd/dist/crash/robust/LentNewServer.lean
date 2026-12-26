/- Lean-first (no Rocq counterpart).

**`MainLogger`'s `NewServer` step from a lent boot** (proposal, 2026-12-25). The member's program chooses at random, after its start, between `MainLogger` and
etcd's own main. The generation's slot is made before the first step, so it is one slot for both: the one that lends the data directory
(`memberGenSlotL`, `DirLend.lean`). etcd's main reads the directory; `MainLogger` gives it back unread at its `NewServer` step, `nsStepB_of_lent`.

Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.MemberStart

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust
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

/-- **`MainLogger`'s `NewServer` step** (`nsStepB`) from what the lent boot leaves: the directory, unread, and `memberLentRun`. -/
theorem nsStepB_of_lent (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (lm : lease.Mode) (au : Bool) (Addr : IProp etcdDistGF) [Persistent Addr] (withRaft : Bool) {dd : GoString}
    (l : MemberDiskI.DirLend I (memberClD c d boot) etcdCQ dd)
    (hboot : MemberDiskI.boot.law I (memberClD c d boot) (memberIdD d i))
    (hNS : MemberDiskI.newServer.law I c d boot i lm au Addr withRaft)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (cv : server.Config) (lg : Loc) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir) (γb γm : GName) (ds : MemberDur) :
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
      zapLoggerOk lg ∗ configRepr cv d i ∗ memberDistFacts c d boot i Addr ∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen ∗
      Fs.osSharedInv R ∗ D.own R dd qc ∗ memberLentRun l L qc D γb γm ds ∗ £ 10 ∗
      (if lm = .revocable then spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)) else iprop(True)) ⊢
    server.MainLogger.nsStepB
      (fun srv ρ E₀ γl => I.built γm L ds srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) lm γl)
      (fun _ => True) cv lg (d.members.map peerOf) (c.view au) au (serveMemberAt c au withRaft) := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst hL
  letI : GooseLocalGS etcdDistGF := ⟨fl, lc, nh, gs, th, cr⟩
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lc, nh, gs, th, cr⟩⟩
  intro hv
  iintro ⟨#Hpk, #Hlg, #Hcfg, #Hdf, #Hcf, #Hsi, HD, Hrun, Hlc, Hsp⟩
  iunfold server.MainLogger.nsStepB
  iintro %cfg %cluster %M %pu %cu %fgp %bch %Φe Hpre HΦe
  iapply (wp_notCrashed_acc _ _ rfl)
  iintro Hnc
  ihave #Hpp : isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Hnbg : nodeBootG (memberClD c d boot).γ.cl srvClusterN (memberClD c d boot).ps (memberClD c d boot).ctxs (memberIdD d i)
      (memberClD c d boot).bl $$ []
  · iunfold memberDistFacts at Hdf
    icases Hdf with ⟨-, -, #Hnbg⟩
    iExactEq Hnbg; rfl
  imod memberGenL_boot l (memberIdD d i) hboot ⟨fl, lc, nh, gs, th, cr⟩ rfl R qc D γb γm ds $$ [HD Hrun Hlc Hnc] with ⟨Hnc, Hcode⟩
  · iframe Hpp Hcf Hnbg HD Hrun Hlc Hnc
    iExactEq Hsi; rfl
  imodintro
  iframe Hnc
  ihave Hns := (hNS ⟨fl, lc, nh, gs, th, cr⟩ γm ds cv lg rfl ht hv) $$ Hpk Hlg Hcfg Hdf Hcf [Hcode Hsp]
  · split
    · iframe Hcode Hsp
    iexact Hcode
  iunfold server.MainLogger.nsStepB at Hns
  iapply Hns $$ %cfg %cluster %M %pu %cu %fgp %bch %Φe Hpre HΦe

end Robust
end etcd_dist
end EtcdGrove
end Perennial
end
