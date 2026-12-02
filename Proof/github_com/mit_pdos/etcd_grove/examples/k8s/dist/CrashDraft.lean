/- Lean-first (no Rocq counterpart).

# `k8s/dist`: the skeleton of `k8s_safe` with crashing members (KC-2, KC-4, `notes/k8s-crash-scope.md`)

The statement `k8s_robust.spec` and `members`/`others` are in `Spec/.../examples/k8s/dist/TopLevelRobustness.lean`
(KC-4, for review: the new form, Upamanyu's rulings on #50). Here, untrusted:

- `CrashConds`: the statement's three conditions, as one shorthand for the skeleton.
- `ObBootFacts`, `ObEnv`, `ObFsInit`: the internal obligations the old form's premises became (the scope
  note's KC-4 list); hypotheses of what discharges `K8sBootC`/`K8sBootCBad`, or of `k8s_safe_of_boot`.
  `ObBootFacts` is proved (`obBootFacts`, KC-7).
- `K8sBootC`/`K8sBootCBad` and `k8s_safe_of_boot`: the reduction to the machines' boot WPs, by etcd-dist's
  crash bridge `robust_of_dist_crash_adequacy_etcdNet` at D4b's issue record, as etcd-dist's `etcd_safe_of_boot`.
  Not `EtcdBootC`: that one is stated over etcd-dist's deployment and stable programs (the scope note's
  "Interface check"); `K8sBootC` is to be discharged from etcd_safe's crash cluster start and `k8s_startG`'s
  k8s half, with `ObBootFacts` and `ObEnv`.
- `k8s_safe_nocrash_of_crash` is gone until `k8s_robust_nocrash.spec` is restated in the new form: its
  premises (`ServerStart`'s WAL area empty only at WAL names, `EtcdVerifyOff`'s every non-checking value) are
  weaker than the new statement's conditions, so it is not a corollary as it stands.

No axiom and no `sorry`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.BootSkel
public import Robustness.NoCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootFactsWf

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

/-- **The statement's conditions** (`k8s_robust.spec`'s three, untrusted shorthand for the skeleton). -/
def CrashConds [GooseExts] [ElemExt Fs.fsExt] (d : Deployment) (σs : Nat → state) : Prop :=
  (crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") ∧
  (etcdVerifyEnv = go!"" ∨ etcdVerifyEnv = go!"off") ∧
  (∀ (i : Nat) (m : etcd_dist.Member), d.cluster.members[i]? = some m →
    ∀ p ∈ [go!"/tmp/etcd-grove-data/" ++ m.name ++ go!".etcd", go!"/tmp/etcd-grove-wal/" ++ m.name ++ go!".etcd"],
      p ∈ (extLocal Fs.fsExt (σs i).world).fs.roots.map (·.1) ∧
      ∀ c, (extLocal Fs.fsExt (σs i).world).lookup (joinPath p [c]) = none)

/-! ### The internal obligations (KC-4; none is an axiom, each a hypothesis of what discharges `K8sBootC`)

They are what the old form's premises became: proved inside the boot, not stated. -/

/-- **`BootFacts` from `WellFormed`** (Upamanyu's ruling: route (b), proved). -/
def ObBootFacts : Prop := ∀ d : Deployment, d.WellFormed → ∃ boot, etcd_dist.BootFacts d.cluster boot

/-- **`ObBootFacts` holds** (KC-7): the log is `etcd_dist.bootOf` of the cluster's members
(`etcd_dist.bootFacts_of_wf`, from the cluster's `WellFormed`). -/
theorem obBootFacts : ObBootFacts := fun d hd => ⟨_, etcd_dist.bootFacts_of_wf hd.1⟩

/-- **`EtcdEnv` of a well-formed k8s deployment**: `apply.backendUnderQuota` from the k8s workload's bounds;
`storage.diskOk` from the semantics' no I/O error (scope note, KC-4: the diskOk verdict); `authRecords` (auth
on only, KC-8), `repliesFit` (auth on only, KC-9), `noExpiry` and `peerRequests` proved (`obEnv_of`). The two
left are unindexed opaque `Prop`s, so their proofs first need them re-expressed (scope note, KC-4, KC-9). -/
def ObEnv : Prop := ∀ d : Deployment, d.WellFormed → etcd_dist.EtcdEnv d.cluster

/-- **`EtcdEnv`'s auth field at k8s's deployments** (KC-8): `authRecordsFit` is needed with auth on only,
and k8s's `WellFormed` refuses auth (`d.cluster.cfg.auth = false`). -/
theorem obEnv_authRecords (d : Deployment) (hd : d.WellFormed) :
    d.cluster.cfg.auth = true → authRecordsFit := by
  intro h; rw [hd.2.1] at h; exact absurd h (by decide)

/-- **`EtcdEnv`'s replies field at k8s's deployments** (KC-9): `grpcRepliesFit` is needed with auth on only
(`Serve_dist`), and k8s's `WellFormed` refuses auth. -/
theorem obEnv_repliesFit (d : Deployment) (hd : d.WellFormed) :
    d.cluster.cfg.auth = true → grpcRepliesFit := by
  intro h; rw [hd.2.1] at h; exact absurd h (by decide)

/-- **`ObEnv` from the two fields left** (KC-8, KC-9): `authRecords` by `obEnv_authRecords`, `repliesFit` by
`obEnv_repliesFit`, `noExpiry` and `peerRequests` as in `etcd_dist.etcdEnv_of` (k8s's cluster has no
etcd-dist workload). -/
theorem obEnv_of (hq : apply.backendUnderQuota) (hk : storage.diskOk) : ObEnv :=
  fun d hd => ⟨obEnv_authRecords d hd, hq, obEnv_repliesFit d hd, hk,
    by rintro ⟨w, hw, -⟩; rw [hd.2.2.2.1] at hw; simp at hw, trivial⟩

/-- **`FsInit` of every machine's start**: the file extension's `initLocal`, an antecedent of `Robust`
(D4a), but a hypothesis `Hfs` of the crash bridge `robust_of_dist_crash_adequacy_etcdNet`; to be removed
by a bridge variant that takes it from `Robust`'s antecedent. -/
def ObFsInit [GooseExts] [ElemExt Fs.fsExt] (ms : List (Expr × state)) : Prop :=
  ∀ m, m ∈ ms → Fs.FsInit (extLocal Fs.fsExt m.2.world)

section crash

attribute [local instance] etcdFsSemOk

/-- The crash start's post at the addresses `addrs`: per member `i` a precondition `Pc i` of its generations with
its program safe in every generation (`Net.CrashBootWpGT` at `etcdFsSem`'s crash premise and D4b's issue record)
and its first generation's `Pc i L` from the file start and the empty package state; per stable machine `j` a
share `Ps j` with its boot program safe from it (`Net.DistBootWpSLT`). `EtcdBootC`'s post at k8s's machines. -/
def crashStartPost [GoGlobalContext] [GoSemanticsFunctions] [lctx : GoLocalContext] [GooseGlobalGS .hasLC etcd_dist.etcdDistGF]
    (d : Deployment) (σs σo σn : Nat → state) : IProp etcd_dist.etcdDistGF :=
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
    (d : Deployment) (_Hd : d.WellFormed) (σs σo σn : Nat → state)
    (_Hc : CrashConds d σs),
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
    (d : Deployment) (_Hd : ¬ d.WellFormed) (σs σo σn : Nat → state)
    (_Hc : CrashConds d σs),
    ∀ [GooseGlobalGS .hasLC etcd_dist.etcdDistGF], receiptBound etcd_dist.etcdDistGF ≤ etcd_dist.etcdSteps →
      ⊢ ([∗list] a ∈ badAddrs d, Net.addrUnset a) ={⊤}=∗ crashStartPost d σs σo σn

/-- **`k8s_safe` (DRAFT) from the machines' boot WPs** (see the file header), by the crash bridge over
`etcdNetExts` with D4b's issue record (`robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp`, at the thread
bound `etcdThreads`, every receipt bound up to `etcdSteps`, no receipt floor): the members crash, the
orchestrators and client machines do not; on a well-formed deployment at its addresses, on a malformed one at
`badAddrs d`; each machine's `FsInit` from `ServerStart`/`ClientStart`. -/
theorem k8s_safe_of_boot (HS : K8sBootC) (HB : K8sBootCBad)
    (Hfs : ∀ [GoGlobalContext] [GoSemanticsFunctions] (d : Deployment) (σs σo σn : Nat → state),
      ObFsInit (members d σs ++ others d σo σn)) : k8s_robust.spec := by
  intro _ _ _ _ _ _ d σs σo σn g Hfips HEnv Hdirs
  have Hc : CrashConds d σs := ⟨Hfips, HEnv, Hdirs⟩
  by_cases Hd : d.WellFormed
  · exact robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcd_dist.etcdDistGF) _
      (members d σs) (others d σo σn) g etcd_dist.etcdThreads etcd_dist.etcdSteps 0 (Nat.zero_le _)
      Hd.addrs.1 Hd.addrs.2 (Hfs d σs σo σn) (fun _ hb => HS d Hd σs σo σn Hc hb)
  · exact robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcd_dist.etcdDistGF) (badAddrs d)
      (members d σs) (others d σo σn) g etcd_dist.etcdThreads etcd_dist.etcdSteps 0 (Nat.zero_le _)
      (badAddrs_ok d).1 (badAddrs_ok d).2 (Hfs d σs σo σn) (fun _ hb => HB d Hd σs σo σn Hc hb)

end crash

end k8s_dist
end EtcdGrove
end Perennial

end
