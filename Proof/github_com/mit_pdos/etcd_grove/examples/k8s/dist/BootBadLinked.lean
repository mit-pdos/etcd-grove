/- Lean-first (no Rocq counterpart).

# `k8s/dist`: every machine's boot on a malformed deployment (K12 S8, D7, `notes/k8s-dist-k12-scope.md`)

`k8sBootNCBad_holds`: `K8sBootNCBad` (`BootSkel.lean`). On a deployment `dist.WellFormed` refuses:
* the orchestrator and client machines (`orchProg`, `nodeProg`) initialize `dist` (the machine's prometheus
  registration rights and its compactor registry allocated here: `dist`'s `isPkgInit` takes a
  `CompactorRegistry`), evaluate the deployment's literal, and their entry point (`Orchestrator`, through
  `MainDeployment`, and `NodeDeployment`) calls `WellFormed` first and returns on its non-nil error
  (`orchBootBad`, `nodeBootBad`, from `True`);
* the members run etcd-dist's member program on the cluster: when the cluster is well-formed, the members
  alone boot at the lease mode `.none` (`etcdMembersBootNC_none`: the cluster's start at `d.cluster` from the
  members' addresses of `badAddrs d`, each member's `member_boot_dist` at `.none`), since only they run (no
  etcd client grants a lease). The alternative is
  etcd-dist's malformed boot (`etcdBootNCBad_holds`), from `True`.

No hypothesis, no axiom of its own. A linking module: it applies `dist`'s `wp_initialize'` and etcd-dist's
linked boots.
-/
module

public import Proof.io.fs.FileMode__String
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.BootSkel
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.DeploymentLit
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.InitLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.PkgTable
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.WellFormed
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.AddrCount
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.storeClients
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.NodeCount
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.ended
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MembersBootNCLinked
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.RegistryDefs
public import Proof.fmt.ErrorfStrs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic go_etcd_io.raft.v3 Net
open github_com.mit_pdos.etcd_grove.examples.k8s

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall etcdFsSemOk GooseGlobalGS.gooseInvGS

/-- `dist`'s registering packages' IDs can have their rights (decided by the kernel). -/
theorem dist_regQsOk : prometheus.regQsOk dist.regQs :=
  prometheus.regQsOk_of_keys _ _ rfl (by decide +kernel) (by decide +kernel)

/-- A k8s machine is a member's (at its index in etcd-dist's machine list of the cluster, whatever that
list's orchestrators and client machines), or, past the members, an orchestrator's or a client machine's. -/
theorem machines_split [GoGlobalContext] [GoSemanticsFunctions] {d : Deployment}
    {σs σo σn σc σn' : List state} {i : Nat} {m : Expr × state}
    (h : (machines d σs σo σn)[i]? = some m) :
    (i < σs.length ∧ (etcd_dist.machines d.cluster σs σc σn')[i]? = some m) ∨
      (¬ i < σs.length ∧ ((∃ j σ, m = (orchProg d j, σ)) ∨ (∃ n σ, m = (nodeProg d n, σ)))) := by
  by_cases hi : i < σs.length
  · left
    refine ⟨hi, ?_⟩
    have hl : i < (σs.mapIdx fun i σ => (etcd_dist.serverProg d.cluster i, σ)).length := by simpa using hi
    simp only [machines, etcd_dist.machines, etcd_dist.servers, serverProg, List.append_assoc] at h ⊢
    rw [List.getElem?_append_left hl] at h
    rw [List.getElem?_append_left hl]
    exact h
  · right
    refine ⟨hi, ?_⟩
    have hl : (σs.mapIdx fun i σ => (serverProg d i, σ)).length ≤ i := by simpa using Nat.le_of_not_lt hi
    simp only [machines, List.append_assoc] at h
    rw [List.getElem?_append_right hl] at h
    have hm := List.mem_of_getElem? h
    simp only [List.mem_append, List.mem_mapIdx] at hm
    rcases hm with ⟨j, hj, rfl⟩ | ⟨n, hn, rfl⟩
    · exact .inl ⟨j, _, rfl⟩
    · exact .inr ⟨n, _, rfl⟩

/-- A family of shares over `a ++ b` gives the same shares over `a ++ c` on `a`, and `True` past it. -/
theorem shares_prefix [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] {PROP : Type _} [BI PROP] [BIAffine PROP] {A : Type _} (Ps : Nat → PROP)
    (a b c : List A) (n : Nat) (hn : a.length = n) :
    ([∗list] i ↦ _x ∈ a ++ b, Ps i) ⊢
      [∗list] i ↦ _x ∈ a ++ c, (if i < n then Ps i else iprop(True)) := by
  subst hn
  refine BigSepL.bigSepL_append.1.trans ((sep_mono ?_ ?_).trans BigSepL.bigSepL_append.2)
  · exact BigSepL.bigSepL_mono fun {k x} hk => by
      have : k < a.length := (List.getElem?_eq_some_iff.1 hk).1
      simp only [this, ite_true]
      exact .rfl
  · refine Affine.affine.trans (BigSepL.bigSepL_intro (P := (emp : PROP)) fun k x _ => ?_)
    have : ¬ k + a.length < a.length := by omega
    simp only [this, ite_false]
    exact true_intro

-- Finish a program after the deployment's check failed (`WellFormed`'s error `hne` not `nil`).
set_option hygiene false in
local macro "bad_finish" hne:ident : tactic => `(tactic|
  repeat' (first
    | (ipureintro; rfl)
    | (wp_if_destruct <;> try (exfalso; exact $hne (by simpa using Hif)))
    | (wp_apply ended.wp_proof as %r -)
    | (iframe #; done)
    | (wp_func_call; wp_call)
    | wp_auto))

section boot
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
  [k8s_sem : dist.Assumptions]

/-- The WP of an orchestrator machine on a malformed deployment, from no package initialized and the main
thread's token, under any ghost state over the statement's local context. -/
theorem orchBadWp (hhost : netutil.GetDefaultHost.law) [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (d : Deployment) (Hd : ¬ d.WellFormed) (Hfips : crypto.fips140.GodebugFips140Off) (j : Nat)
    [G : GooseGlobalGS .hasLC etcd_dist.etcdDistGF] (L : GooseLocalGS etcd_dist.etcdDistGF)
    (hL : L.goose_go_local_context = lctx) (hE : Fs.fsEnv (L := L) go!"GRPC_BINARY_LOG_FILTER" = go!"") :
    letI : HeapGS .hasLC etcd_dist.etcdDistGF := ⟨G, L⟩
    (⊢ ownGoState (hG := L.goose_go_stateGS) ∅ -∗ threadTok ={⊤}=∗
      WP (orchProg d j) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }}) := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  try simp only at hL
  subst hL
  letI hG : HeapGS .hasLC etcd_dist.etcdDistGF := ⟨G, ⟨fl, lc, nh, gs, th, cr⟩⟩
  iintro Hgs Htok
  imod (prometheus.regKeys_alloc (GF := etcd_dist.etcdDistGF) dist.regQs dist_regQsOk) with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS etcd_dist.etcdDistGF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := etcd_dist.etcdDistGF) dist.regQs $$ Hregs
  imod (k8s.regAuth_alloc (GF := etcd_dist.etcdDistGF)) with ⟨%γc, -⟩
  letI : k8s.CompactorRegistry := ⟨γc⟩
  ihave Hown := ownInitializing_of_empty (dist.getIsPkgInit (GF := etcd_dist.etcdDistGF)) $$ Hgs
  imodintro
  unfold orchProg
  wp_apply (dist.wp_initialize' Hfips hE hhost _ dist.getIsPkgInit_wf) $$ [Hown Hns] as ⟨-, #Hpkg⟩
  · iframe
  have hWF : WellFormed.spec (GF := etcd_dist.etcdDistGF) (hG := hG) :=
    WellFormed.wp_proof etcd_dist.wp_WellFormed etcd_dist.wp_AddrOk
      (AddrCount.wp_proof storeClients.wp_proof NodeCount.wp_proof)
      (_root_.Perennial.EtcdGrove.fmt.ErrorfStrs.wp_proof fs.FileMode.String.wp_proof)
  wp_bind (deploymentLit d)
  iapply wp_deploymentLit
  iintro %v #Hrepr
  -- `Orchestrator(d, j)`
  wp_func_call
  wp_call
  try wp_auto
  try wp_func_lits
  try wp_auto
  -- `MainDeployment(d, j, obs)`
  wp_func_call
  wp_call
  try wp_auto
  wp_apply (hWF v d Hfips) $$ [Hrepr] as %err %Herr
  · iframe #
  have hne : err ≠ interface.nil := fun h => Hd (Herr h)
  cases err with
  | nil => exact absurd rfl hne
  | ok i =>
    bad_finish hne

/-- The WP of a client machine on a malformed deployment, from no package initialized and the main
thread's token, under any ghost state over the statement's local context. -/
theorem nodeBadWp (hhost : netutil.GetDefaultHost.law) [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (d : Deployment) (Hd : ¬ d.WellFormed) (Hfips : crypto.fips140.GodebugFips140Off) (n : Nat)
    [G : GooseGlobalGS .hasLC etcd_dist.etcdDistGF] (L : GooseLocalGS etcd_dist.etcdDistGF)
    (hL : L.goose_go_local_context = lctx) (hE : Fs.fsEnv (L := L) go!"GRPC_BINARY_LOG_FILTER" = go!"") :
    letI : HeapGS .hasLC etcd_dist.etcdDistGF := ⟨G, L⟩
    (⊢ ownGoState (hG := L.goose_go_stateGS) ∅ -∗ threadTok ={⊤}=∗
      WP (nodeProg d n) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }}) := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  try simp only at hL
  subst hL
  letI hG : HeapGS .hasLC etcd_dist.etcdDistGF := ⟨G, ⟨fl, lc, nh, gs, th, cr⟩⟩
  iintro Hgs Htok
  imod (prometheus.regKeys_alloc (GF := etcd_dist.etcdDistGF) dist.regQs dist_regQsOk) with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS etcd_dist.etcdDistGF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := etcd_dist.etcdDistGF) dist.regQs $$ Hregs
  imod (k8s.regAuth_alloc (GF := etcd_dist.etcdDistGF)) with ⟨%γc, -⟩
  letI : k8s.CompactorRegistry := ⟨γc⟩
  ihave Hown := ownInitializing_of_empty (dist.getIsPkgInit (GF := etcd_dist.etcdDistGF)) $$ Hgs
  imodintro
  unfold nodeProg
  wp_apply (dist.wp_initialize' Hfips hE hhost _ dist.getIsPkgInit_wf) $$ [Hown Hns] as ⟨-, #Hpkg⟩
  · iframe
  have hWF : WellFormed.spec (GF := etcd_dist.etcdDistGF) (hG := hG) :=
    WellFormed.wp_proof etcd_dist.wp_WellFormed etcd_dist.wp_AddrOk
      (AddrCount.wp_proof storeClients.wp_proof NodeCount.wp_proof)
      (_root_.Perennial.EtcdGrove.fmt.ErrorfStrs.wp_proof fs.FileMode.String.wp_proof)
  wp_bind (deploymentLit d)
  iapply wp_deploymentLit
  iintro %v #Hrepr
  -- `NodeDeployment(d, n)`
  wp_func_call
  wp_call
  try wp_auto
  wp_apply (hWF v d Hfips) $$ [Hrepr] as %err %Herr
  · iframe #
  have hne : err ≠ interface.nil := fun h => Hd (Herr h)
  cases err with
  | nil => exact absurd rfl hne
  | ok i =>
    bad_finish hne

/-- **An orchestrator machine on a malformed deployment** (see the file header). -/
theorem orchBootBad (hhost : netutil.GetDefaultHost.law) [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (d : Deployment) (Hd : ¬ d.WellFormed) (Hfips : crypto.fips140.GodebugFips140Off) (j : Nat)
    (σ : state) (Hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"") [G : GooseGlobalGS .hasLC etcd_dist.etcdDistGF] :
    Net.DistBootWpSLT etcd_dist.etcdThreads 0 etcd_dist.etcdSteps (orchProg d j) σ
      (iprop(True) : IProp etcd_dist.etcdDistGF) := by
  intro hG hGG hL hlo hrb hT
  obtain ⟨G', L⟩ := hG
  simp only at hGG
  subst hGG
  iintro - Hls Hgs Htok
  icases Net.localStart_fsEnv σ.world $$ Hls with ⟨%hE, -⟩
  iapply orchBadWp hhost d Hd Hfips j L hL ((congrFun hE _).trans Hbl) $$ Hgs Htok

/-- **A client machine on a malformed deployment** (see the file header). -/
theorem nodeBootBad (hhost : netutil.GetDefaultHost.law) [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (d : Deployment) (Hd : ¬ d.WellFormed) (Hfips : crypto.fips140.GodebugFips140Off) (n : Nat)
    (σ : state) (Hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"") [G : GooseGlobalGS .hasLC etcd_dist.etcdDistGF] :
    Net.DistBootWpSLT etcd_dist.etcdThreads 0 etcd_dist.etcdSteps (nodeProg d n) σ
      (iprop(True) : IProp etcd_dist.etcdDistGF) := by
  intro hG hGG hL hlo hrb hT
  obtain ⟨G', L⟩ := hG
  simp only at hGG
  subst hGG
  iintro - Hls Hgs Htok
  icases Net.localStart_fsEnv σ.world $$ Hls with ⟨%hE, -⟩
  iapply nodeBadWp hhost d Hd Hfips n L hL ((congrFun hE _).trans Hbl) $$ Hgs Htok

end boot

/-- `[∗list]` of `True`. -/
theorem bigSepL_true {PROP : Type _} [BI PROP] [BIAffine PROP] {A : Type _} (l : List A) :
    ⊢ ([∗list] _i ↦ _x ∈ l, (iprop(True) : PROP)) :=
  BigSepL.bigSepL_intro (P := (emp : PROP)) fun _ _ _ => true_intro

/-- **`K8sBootNCBad`** (see the file header): the k8s machines by `orchBootBad`/`nodeBootBad`; the members by
the members-only boot at `.none` at `d.cluster` when it is well-formed (`etcdMembersBootNC_none`), by
`etcdBootNCBad_holds` otherwise. -/
theorem k8sBootNCBad_holds (hhost : netutil.GetDefaultHost.law) (hEMnc : etcd_dist.server.distEtcdMainNC.law) : K8sBootNCBad := by
  intro gctx lctx sem srvA k8sA d Hd σs σo σn Hp Hfips Hmux G hb
  obtain ⟨boot, Hbf, Henv, Hσs, Hσo, Hσn, HEnv, Hbinlog⟩ := Hp
  have Hk : ∀ m : Expr × state, (extLocal Fs.fsExt m.2.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"" →
      ((∃ j σ, m = (orchProg d j, σ)) ∨ (∃ n σ, m = (nodeProg d n, σ))) →
      Net.DistBootWpSLT etcd_dist.etcdThreads 0 etcd_dist.etcdSteps m.1 m.2
        (iprop(True) : IProp etcd_dist.etcdDistGF) := by
    rintro m hbl (⟨j, σ, rfl⟩ | ⟨n, σ, rfl⟩)
    · exact orchBootBad hhost d Hd Hfips j σ hbl
    · exact nodeBootBad hhost d Hd Hfips n σ hbl
  by_cases Hc : d.cluster.WellFormed
  · have hba : badAddrs d = d.cluster.addrs := by simp [badAddrs, Hc]
    rw [hba]
    have HE := etcd_dist.etcdMembersBootNC_none_of hhost hEMnc d.cluster Hc boot Hbf Henv σs Hσs HEnv
      (fun σ hσ => Hbinlog σ (List.mem_append_left _ (List.mem_append_left _ hσ))) Hfips Hmux hb
    have e2 : machines d σs σo σn = etcd_dist.servers d.cluster σs ++
        (σo.mapIdx (fun j σ => (orchProg d j, σ)) ++ σn.mapIdx (fun n σ => (nodeProg d n, σ))) := by
      simp only [machines, etcd_dist.servers, serverProg, List.append_assoc]
    have Hsh := shares_prefix (PROP := IProp etcd_dist.etcdDistGF) (A := Expr × state)
    iintro Hun
    imod HE $$ Hun with ⟨%Ps, %HPs, HPsL⟩
    imodintro
    iexists (fun i => if i < σs.length then Ps i else iprop(True))
    isplitr
    · ipureintro
      intro i m hm
      have hbl := Hbinlog m.2 (machines_env (List.mem_of_getElem? hm))
      rcases machines_split (σc := []) (σn' := []) hm with ⟨hi, hm'⟩ | ⟨hi, hk⟩
      · simp only [hi, ite_true]
        have hl : i < (etcd_dist.servers d.cluster σs).length := by simpa [etcd_dist.servers] using hi
        simp only [etcd_dist.machines, List.append_assoc] at hm'
        rw [List.getElem?_append_left hl] at hm'
        exact HPs i m hm'
      · simp only [hi, ite_false]
        exact Hk m hbl hk
    · rw [e2]
      iapply (Hsh Ps _ [] _ σs.length (by simp [etcd_dist.servers]))
      rw [List.append_nil]
      iexact HPsL
  · have hba : badAddrs d = [] := by simp [badAddrs, Hc]
    rw [hba]
    iintro -
    imodintro
    iexists (fun _ => iprop(True))
    isplitr
    · ipureintro
      intro i m hm
      have hbl := Hbinlog m.2 (machines_env (List.mem_of_getElem? hm))
      rcases machines_split (σc := []) (σn' := []) hm with ⟨_, hm'⟩ | ⟨_, hk⟩
      · exact etcd_dist.etcdBootNCBad_holds hhost d.cluster Hc σs [] [] Hfips
          (fun σ hσ => Hbinlog σ (List.mem_append_left _ (List.mem_append_left _ (by simpa using hσ)))) hb i m hm'
      · exact Hk m hbl hk
    · iapply bigSepL_true

/-- **`k8s_safe_nocrash` from the well-formed deployment's boot WPs alone**: the skeleton
`k8s_safe_nocrash_of_boot` with its malformed-deployment hypothesis discharged by `k8sBootNCBad_holds`.
Left: `K8sBootNC`. (mainarm) Over `embed`'s initializer, which the server's runs (`netutil.GetDefaultHost.law`), and the members' second arm with no
crash (`server.distEtcdMainNC.law`), which the members-alone boot of a malformed deployment's well-formed cluster takes. -/
theorem k8s_safe_nocrash_of_bootWF (hhost : netutil.GetDefaultHost.law) (hEMnc : etcd_dist.server.distEtcdMainNC.law) (HS : K8sBootNC) :
    k8s_robust_nocrash.spec :=
  k8s_safe_nocrash_of_boot HS (k8sBootNCBad_holds hhost hEMnc)


end k8s_dist
end EtcdGrove
end Perennial

end
