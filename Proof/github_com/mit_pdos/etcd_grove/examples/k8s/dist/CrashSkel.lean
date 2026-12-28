/- Lean-first (no Rocq counterpart).

# `k8s/dist`: the proof skeleton of `k8s_robust` (#92, N1)

`k8s_robust_of_boot` proves `k8s_robust.spec` (`Spec/.../k8s/dist/TopLevelRobustness.lean`: the members crash and
restart, the orchestrators and client machines do not) from two named hypotheses, `K8sBootC` (a well-formed
deployment) and `K8sBootCBad` (a malformed one): each the start update from the deployment's addresses unset to,
for each member, a precondition `Pc i` of its generations with its boot program safe in every generation
(`Net.CrashBootWpGT`) and its first generation's `Pc i L` from the file start resources, and for each stable machine
a share `Ps j` with its boot program safe from it (`Net.DistBootWpSLT`). The bridge is etcd-dist's
(`etcd_safe_of_boot`, `etcd/dist/BootSkel.lean`): Perennial's distributed crash adequacy restated as `Robust` over
`etcdNetExts` with D4b's issue record (`robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp`).

`ClusterStartNoneLaw` is the statement of etcd-dist's crash cluster start at the lease mode `.none` for any
well-formed cluster (`clusterStartDCC_none`, N3), which both hypotheses' proofs take (`CrashBootLinked.lean`):
the members' crash boots and first-start preconditions and the cluster's client-side facts. No axiom and no
`sorry`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.TopLevelRobustness
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.BootSkel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootSkel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.ClusterStartD
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentClass

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Robustness go_etcd_io.raft.v3 Net
open go_etcd_io.etcd.server.v3.etcdserver

section clockGen
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdNetExtsC_hasClock
attribute [local instance] etcdFsSemOk

/-- **etcd-dist's crash cluster start at the lease mode `.none`** (N3's `clusterStartDCC_none`), as a statement:
for any well-formed cluster `d` (any class: auth on or off, any workloads), from the members' addresses unset, the
cluster's names `c` at `.none` and the retention `cretOf d`, its client-side facts (as `clusterStartDC`'s), and for
each member a precondition `Pc i` of its generations with its boot program safe in every generation and its first
generation's `Pc i L` from the file start resources and the empty package state. Over the member program's
`Assumptions` alone (no client program's: the k8s machines run none of etcd-dist's). -/
def ClusterStartNoneLaw : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    (d : etcd_dist.Deployment) (_Hd : d.WellFormed) (_Hdisc : d.discovery = []) (boot : List LogEntry) (_Hbf : etcd_dist.BootFacts d boot)
    (_Henv : etcd_dist.EtcdEnv d)
    (_Hfips : crypto.fips140.GodebugFips140Off) (_Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    [G : GooseGlobalGS .hasLC etcd_dist.etcdDistGF] [π : NetProtoGS]
    (_Hrb : receiptBound etcd_dist.etcdDistGF ≤ etcd_dist.etcdSteps),
    letI := etcdNetExtsCrashInterpD4b
    (⊢ regCtx -∗ ([∗list] a ∈ d.members.flatMap etcd_dist.Member.addrs, addrUnset a) ={⊤}=∗
      ∃ (c : etcd_dist.ClusterNames) (Pc : Nat → GooseLocalGS etcd_dist.etcdDistGF → IProp etcd_dist.etcdDistGF),
        ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = .none ∧ c.γk.cret = etcd_dist.cretOf d ∧ c.NamesInj⌝ ∗
        etcd_dist.clusterFactsOf (GF := etcd_dist.etcdDistGF) c d.cfg.auth ∗
        (if d.cfg.auth then
          iprop(⌜c.γk.rlog = c.γ.log⌝ ∗
            etcdKV c.γk (kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
            authHistView c.γk [srvAuthSt0])
        else etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
        etcd_dist.clientSvcFacts (etcd_dist.cmsD d) (c.view d.cfg.auth) ∗
        ([∗list] id ∈ d.ids, lease.lessorSlot (GF := etcd_dist.etcdDistGF) (c.ls id)) ∗
        ⌜∀ (i : Nat) (m : etcd_dist.Member) (env : GoString → GoString), d.members[i]? = some m →
          env go!"ETCD_VERIFY" = go!"" → env go!"GRPC_BINARY_LOG_FILTER" = go!"" →
          Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcd_dist.etcdThreads 0
            etcd_dist.etcdSteps (etcd_dist.serverProg d i) env (Pc i)⌝ ∗
        [∗list] i ↦ m ∈ d.members, ∀ (L : GooseLocalGS etcd_dist.etcdDistGF) (σ : state),
          ⌜L.goose_go_local_context = lctx⌝ -∗
          ⌜@ThreadGS.threadBound etcd_dist.etcdDistGF L.goose_threadGS = etcd_dist.etcdThreads⌝ -∗
          ⌜etcd_dist.ServerStart m σ⌝ -∗
          Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
          ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L)

/-- **The machines' boot WPs with crashing members** at the deployments `P` refuses or accepts (`K8sBootC` for the
well-formed ones at their addresses, `K8sBootCBad` for the malformed ones at `badAddrs d`): at
`k8s_robust.spec`'s premises, the crash form of `K8sBootNC` (etcd-dist's `EtcdBootC` with the k8s machines as the
stable ones). -/
def K8sBootCAt (P : Deployment → Prop) (addrs : Deployment → List GoString) : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [k8s_sem : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
    (d : Deployment) (_Hd : P d) (σs σo σn : List state)
    (_Hp : BootPremises d σs σo σn)
    (_Hfips : crypto.fips140.GodebugFips140Off) (_Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1"),
    letI := etcdNetExtsCrashInterpD4b
    ∀ [GooseGlobalGS .hasLC etcd_dist.etcdDistGF], receiptBound etcd_dist.etcdDistGF ≤ etcd_dist.etcdSteps →
      ⊢ ([∗list] a ∈ addrs d, Net.addrUnset a) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS etcd_dist.etcdDistGF → IProp etcd_dist.etcdDistGF)
          (Ps : Nat → IProp etcd_dist.etcdDistGF),
          ⌜∀ (i : Nat) (m : Expr × state), (memberMachines d σs)[i]? = some m →
            Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcd_dist.etcdThreads 0
              etcd_dist.etcdSteps m.1 (extLocal Fs.fsExt m.2.world).env (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), (orchMachines d σo ++ clientMachines d σn)[j]? = some m →
            Net.DistBootWpSLT etcd_dist.etcdThreads 0 etcd_dist.etcdSteps m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ memberMachines d σs, ∀ L : GooseLocalGS etcd_dist.etcdDistGF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound etcd_dist.etcdDistGF L.goose_threadGS = etcd_dist.etcdThreads⌝ -∗
            Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ orchMachines d σo ++ clientMachines d σn, Ps j

/-- **The well-formed deployments boot, with crashing members.** -/
abbrev K8sBootC : Prop :=
  K8sBootCAt (fun d => d.WellFormed) (fun d => d.memberAddrs ++ d.storeAddrs ++ d.compAddrs)

/-- **The malformed deployments boot, with crashing members** (at `badAddrs d`: the cluster's when it is well
formed, whose members then boot and run alone). -/
abbrev K8sBootCBad : Prop :=
  K8sBootCAt (fun d => ¬ d.WellFormed) badAddrs

end clockGen

section today
attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdNetExts_hasClock
attribute [local instance] etcdFsSemOk

/-- Every machine of `k8s_robust.spec`'s two lists starts with its files as on disk. -/
theorem machines_fsInit_split [GoGlobalContext] [GoSemanticsFunctions] {d : Deployment} {σs σo σn : List state}
    (Hσs : ∀ p ∈ d.cluster.members.zip σs, etcd_dist.ServerStart p.1 p.2)
    (Hσo : ∀ σ ∈ σo, etcd_dist.ClientStart σ) (Hσn : ∀ σ ∈ σn, etcd_dist.ClientStart σ)
    (Hl : σs.length = d.cluster.members.length) :
    ∀ m, m ∈ memberMachines d σs ++ (orchMachines d σo ++ clientMachines d σn) →
      Fs.FsInit (extLocal Fs.fsExt m.2.world) := fun m hm =>
  machines_fsInit Hσs Hσo Hσn Hl (by rw [machines_eq_split]; exact hm)

/-- **`k8s_robust` from the machines' boot WPs** (see the file header): the crash bridge over `etcdNetExts` with
D4b's issue record, at the thread bound `etcdThreads`, every receipt bound up to `etcdSteps`, no receipt floor; the
members crash, the orchestrators and client machines do not; on a well-formed deployment at its addresses
(distinct and valid by `WellFormed`), on a malformed one at `badAddrs d`. -/
theorem k8s_robust_of_boot (HS : K8sBootC) (HB : K8sBootCBad) : k8s_robust.spec := by
  intro _ _ _ _ _ d boot Hbf Henv σs σo σn g Hσs Hσo Hσn HEnv Hbinlog Hfips Hmux
  refine etcdNetExts_robust_stall ?_
  have Hfs := machines_fsInit_split (d := d) Hσs.2 Hσo.2 Hσn.2 Hσs.1
  have Hp : BootPremises d σs σo σn := ⟨boot, Hbf, Henv, Hσs, Hσo, Hσn, HEnv, Hbinlog⟩
  by_cases Hd : d.WellFormed
  · exact robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcd_dist.etcdDistGF)
      (d.memberAddrs ++ d.storeAddrs ++ d.compAddrs)
      (memberMachines d σs) (orchMachines d σo ++ clientMachines d σn) g etcd_dist.etcdThreads
      etcd_dist.etcdSteps 0 (Nat.zero_le _) Hd.addrs.1 Hd.addrs.2 Hfs
      (fun _ hb => HS d Hd σs σo σn Hp Hfips Hmux hb)
  · exact robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcd_dist.etcdDistGF) (badAddrs d)
      (memberMachines d σs) (orchMachines d σo ++ clientMachines d σn) g etcd_dist.etcdThreads
      etcd_dist.etcdSteps 0 (Nat.zero_le _) (badAddrs_ok d).1 (badAddrs_ok d).2 Hfs
      (fun _ hb => HB d Hd σs σo σn Hp Hfips Hmux hb)

end today

end k8s_dist
end EtcdGrove
end Perennial

end
