/- Lean-first (no Rocq counterpart).

# `k8s/dist`: DRAFT of `k8s_safe` with crashing members, and its skeleton (KC-2, `notes/k8s-crash-scope.md`)

**Not trusted text, not a top-level result**: the draft statement `k8s_robust.spec` lives here, outside any
`TopLevelRobustness.lean`, until the user reviews it (`notes/k8s-crash-scope.md`, §1 and the decisions of
2026-12-01: option A, only the etcd members crash; no interim axiom; `k8s_safe_nocrash` a corollary). On review it
moves, with `members`/`others`, to `Spec/.../examples/k8s/dist/TopLevelRobustness.lean`.

- `members`/`others`: `machines` split into the crashing members and the stable orchestrators and client
  machines (`machines_eq`), as etcd-dist's `servers`/`clients ++ nodeMachines`.
- `k8s_robust.spec` (DRAFT): `k8s_robust_nocrash.spec`'s premises, with `Robust (members …) (others …)`.
- `k8s_safe_nocrash_of_crash`: the no-crash statement from the crash one (`Robust.nocrash`).
- `K8sBootC`/`K8sBootCBad` and `k8s_safe_of_boot`: the reduction to the machines' boot WPs, by etcd-dist's
  crash bridge `robust_of_dist_crash_adequacy_etcdNet` at D4b's issue record, as etcd-dist's `etcd_safe_of_boot`
  and k8s's `k8s_safe_nocrash_of_boot`. Not `EtcdBootC`: that one is stated over etcd-dist's deployment and
  stable programs (the scope note's "Interface check"); `K8sBootC` is to be discharged from etcd_safe's crash
  cluster start (the crash analogue of `clusterStartDC`) and `k8s_startG`'s k8s half.

No axiom and no `sorry`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.BootSkel
public import Robustness.NoCrash

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Robustness go_etcd_io.raft.v3 Net

attribute [local instance] etcdNetExts etcdNetExtsSemantics etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSem GooseGlobalGS.gooseInvGS

/-- The etcd members' machines, with their start states `σs`: the machines that crash. -/
def members [GoGlobalContext] [GoSemanticsFunctions] (d : Deployment) (σs : List state) : List (Expr × state) :=
  σs.mapIdx (fun i σ => (serverProg d i, σ))

/-- The orchestrators' and client machines' machines, with their start states `σo`, `σn`: the machines that
never crash. -/
def others [GoGlobalContext] [GoSemanticsFunctions] (d : Deployment) (σo σn : List state) : List (Expr × state) :=
  σo.mapIdx (fun j σ => (orchProg d j, σ)) ++ σn.mapIdx (fun n σ => (nodeProg d n, σ))

theorem machines_eq [GoGlobalContext] [GoSemanticsFunctions] (d : Deployment) (σs σo σn : List state) :
    machines d σs σo σn = members d σs ++ others d σo σn := by
  simp [machines, members, others, List.append_assoc]

/-- **`k8s_safe`** (DRAFT, see the file header): every deployment of an etcd cluster on machines that may crash
and restart, and of the two Kubernetes workloads over it (orchestrators and client machines, which never crash),
is robust: no thread of any machine is stuck or has an unrecovered panic. A crash restarts the member's machine
with its program (`serverProg`) on the files `etcdFsSem`'s crash relation keeps (a power loss, or a kill then a
sync). The premises are `k8s_robust_nocrash.spec`'s; the crash adds none (the idutil model's clock, which a
restarted member's id generator reads, is part of the semantics). -/
def k8s_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [k8s_sem : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
    [log.NewModel]
    (d : Deployment)
    (boot : List LogEntry) (Hbf : etcd_dist.BootFacts d.cluster boot)
    (Henv : etcd_dist.EtcdEnv d.cluster)
    (σs σo σn : List state) (g : GlobalState)
    (Hσs : σs.length = d.cluster.members.length ∧
      ∀ p ∈ d.cluster.members.zip σs, etcd_dist.ServerStart p.1 p.2)
    (Hσo : σo.length = orchCount ∧ ∀ σ ∈ σo, etcd_dist.ClientStart σ)
    (Hσn : σn.length = d.nodeCount ∧ ∀ σ ∈ σn, etcd_dist.ClientStart σ)
    (HEnv : EtcdVerifyOff)
    (Hfips : crypto.fips140.GodebugFips140Off),
    Robust (members d σs) (others d σo σn) g (threads := etcd_dist.etcdThreads)
      (bound := etcd_dist.etcdSteps)

/-- **`k8s_safe_nocrash` from `k8s_safe`** (the user's decision 3, 2026-12-01): the executions without a crash
are among those with crashes (`Robust.nocrash`). -/
theorem k8s_safe_nocrash_of_crash (h : k8s_robust.spec) : k8s_robust_nocrash.spec := by
  intro _ _ _ _ _ _ d boot Hbf Henv σs σo σn g Hσs Hσo Hσn HEnv Hfips
  rw [machines_eq]
  exact Robust.nocrash (h d boot Hbf Henv σs σo σn g Hσs Hσo Hσn HEnv Hfips)

section crash

attribute [local instance] etcdFsSemOk

/-- The crash start's post at the addresses `addrs`: per member `i` a precondition `Pc i` of its generations with
its program safe in every generation (`Net.CrashBootWpGT` at `etcdFsSem`'s crash premise and D4b's issue record)
and its first generation's `Pc i L` from the file start and the empty package state; per stable machine `j` a
share `Ps j` with its boot program safe from it (`Net.DistBootWpSLT`). `EtcdBootC`'s post at k8s's machines. -/
def crashStartPost [GoGlobalContext] [GoSemanticsFunctions] [lctx : GoLocalContext] [GooseGlobalGS .hasLC etcd_dist.etcdDistGF]
    (d : Deployment) (σs σo σn : List state) : IProp etcd_dist.etcdDistGF :=
  letI := etcdNetExtsCrashInterpD4b
  iprop(∃ (Pc : Nat → GooseLocalGS etcd_dist.etcdDistGF → IProp etcd_dist.etcdDistGF)
      (Ps : Nat → IProp etcd_dist.etcdDistGF),
    ⌜∀ (i : Nat) (m : Expr × state), (members d σs)[i]? = some m →
      Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcd_dist.etcdThreads 0
        etcd_dist.etcdSteps m.1 (Pc i)⌝ ∗
    ⌜∀ (j : Nat) (m : Expr × state), (others d σo σn)[j]? = some m →
      Net.DistBootWpSLT etcd_dist.etcdThreads 0 etcd_dist.etcdSteps m.1 m.2 (Ps j)⌝ ∗
    ([∗list] i ↦ m ∈ members d σs, ∀ L : GooseLocalGS etcd_dist.etcdDistGF,
      ⌜L.goose_go_local_context = lctx⌝ -∗
      ⌜@ThreadGS.threadBound etcd_dist.etcdDistGF L.goose_threadGS = etcd_dist.etcdThreads⌝ -∗
      Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
      ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
    [∗list] j ↦ _m ∈ others d σo σn, Ps j)

/-- **The machines' boot WPs with crashing members, for a well-formed deployment** (the crash analogue of
`K8sBootNC`, the k8s analogue of `EtcdBootC`): at `k8s_robust.spec`'s premises, the start update from the
deployment's addresses unset to `crashStartPost`. To be discharged from etcd_safe's crash cluster start and
`k8s_startG`'s k8s half (the scope note's "Interface check"). -/
def K8sBootC : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [k8s_sem : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
    [log.NewModel]
    (d : Deployment) (_Hd : d.WellFormed) (σs σo σn : List state)
    (_Hp : BootPremises d σs σo σn)
    (_Hfips : crypto.fips140.GodebugFips140Off),
    ∀ [GooseGlobalGS .hasLC etcd_dist.etcdDistGF], receiptBound etcd_dist.etcdDistGF ≤ etcd_dist.etcdSteps →
      ⊢ ([∗list] a ∈ d.memberAddrs ++ d.storeAddrs ++ d.compAddrs, Net.addrUnset a) ={⊤}=∗
        crashStartPost d σs σo σn

/-- **The machines' boot WPs with crashing members, for a malformed deployment** (the crash analogue of
`K8sBootNCBad`): the same at `badAddrs d` (the cluster's addresses when the cluster is well-formed, its members
then booting as in etcd-dist; none otherwise). -/
def K8sBootCBad : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [k8s_sem : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
    [log.NewModel]
    (d : Deployment) (_Hd : ¬ d.WellFormed) (σs σo σn : List state)
    (_Hp : BootPremises d σs σo σn)
    (_Hfips : crypto.fips140.GodebugFips140Off),
    ∀ [GooseGlobalGS .hasLC etcd_dist.etcdDistGF], receiptBound etcd_dist.etcdDistGF ≤ etcd_dist.etcdSteps →
      ⊢ ([∗list] a ∈ badAddrs d, Net.addrUnset a) ={⊤}=∗ crashStartPost d σs σo σn

/-- **`k8s_safe` (DRAFT) from the machines' boot WPs** (see the file header), by the crash bridge over
`etcdNetExts` with D4b's issue record (`robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp`, at the thread
bound `etcdThreads`, every receipt bound up to `etcdSteps`, no receipt floor): the members crash, the
orchestrators and client machines do not; on a well-formed deployment at its addresses, on a malformed one at
`badAddrs d`; each machine's `FsInit` from `ServerStart`/`ClientStart`. -/
theorem k8s_safe_of_boot (HS : K8sBootC) (HB : K8sBootCBad) : k8s_robust.spec := by
  intro _ _ _ _ _ _ d boot Hbf Henv σs σo σn g Hσs Hσo Hσn HEnv Hfips
  have Hp : BootPremises d σs σo σn := ⟨boot, Hbf, Henv, Hσs, Hσo, Hσn, HEnv⟩
  have Hfs : ∀ m, m ∈ members d σs ++ others d σo σn → Fs.FsInit (extLocal Fs.fsExt m.2.world) :=
    fun m hm => machines_fsInit Hσs.2 Hσo.2 Hσn.2 Hσs.1 (by rwa [machines_eq])
  by_cases Hd : d.WellFormed
  · exact robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcd_dist.etcdDistGF) _
      (members d σs) (others d σo σn) g etcd_dist.etcdThreads etcd_dist.etcdSteps 0 (Nat.zero_le _)
      Hd.addrs.1 Hd.addrs.2 Hfs (fun _ hb => HS d Hd σs σo σn Hp Hfips hb)
  · exact robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcd_dist.etcdDistGF) (badAddrs d)
      (members d σs) (others d σo σn) g etcd_dist.etcdThreads etcd_dist.etcdSteps 0 (Nat.zero_le _)
      (badAddrs_ok d).1 (badAddrs_ok d).2 Hfs (fun _ hb => HB d Hd σs σo σn Hp Hfips hb)

end crash

end k8s_dist
end EtcdGrove
end Perennial

end
