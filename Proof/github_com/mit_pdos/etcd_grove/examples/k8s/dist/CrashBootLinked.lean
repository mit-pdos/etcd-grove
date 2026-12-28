/- Lean-first (no Rocq counterpart).

# `k8s/dist`: every machine's boot with crashing members (#92, N2)

`k8sBootC_holds : ClusterStartNoneLaw → K8sBootC` and `k8sBootCBad_holds : ClusterStartNoneLaw → K8sBootCBad`
(`CrashSkel.lean`), the crash forms of `k8sBootNC_holds` (`BootLinked.lean`) and `k8sBootNCBad_holds`
(`BootBadLinked.lean`):
* a well-formed deployment: the crash cluster start at `.none` (the law, at `d.cluster`: its retention `cretOf` is
  `0` there) gives the members' crash boots and first-start preconditions and the cluster's client-side facts, from
  which `k8s_startS` (`Start.lean`) gives the orchestrators' and client machines' shares, whose boots are
  `orchBootK`/`nodeBootK`, unchanged;
* a malformed deployment: the k8s machines check the deployment and return (`orchBootBad`/`nodeBootBad`); the
  members on a well-formed cluster boot and run alone, by the law at `d.cluster` (the client-side facts dropped);
  on a malformed cluster they return in every generation (etcd-dist's `serverBadWp`, `crashBootBad_of_wp`).

No axiom of its own. A linking module (`*Linked`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CrashSkel
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.BootLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.BootBadLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootBad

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
open go_etcd_io.etcd.server.v3.etcdserver

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall etcdFsSemOk GooseGlobalGS.gooseInvGS

/-- On a well-formed k8s deployment the cluster's retention is `0` (no workload, auth off, retention `0`). -/
theorem cretOf_wf {d : Deployment} (Hd : d.WellFormed) : etcd_dist.cretOf d.cluster = 0 := by
  have hw : d.cluster.workloads = [] := Hd.2.2.2.1
  have h3 : d.cluster.hasKind (W64 3) = false :=
    d.cluster.hasKind_false (W64 3) (fun w hw' => by simp [hw] at hw')
  unfold etcd_dist.cretOf
  rw [h3]
  simp [Hd.2.1, Hd.2.2.1]

/-- `[∗list]` by index depends only on the list's length. -/
theorem idxL {PROP : Type _} [BI PROP] {A B : Type _} :
    ∀ (Φ : Nat → PROP) (l : List A) (l' : List B), l.length = l'.length →
      ([∗list] i ↦ _x ∈ l, Φ i) ⊢ [∗list] i ↦ _y ∈ l', Φ i
  | _, [], [], _ => .rfl
  | Φ, _ :: l, _ :: l', h =>
    (BigSepL.bigSepL_cons (Φ := fun i _ => Φ i)).1.trans ((sep_mono .rfl (idxL (fun k => Φ (k + 1)) l l'
      (by simpa using h))).trans (BigSepL.bigSepL_cons (Φ := fun i _ => Φ i)).2)

/-- A member machine's index and start state. -/
theorem memberMachines_get [GoGlobalContext] [GoSemanticsFunctions] {d : Deployment} {σs : List state} {i : Nat}
    {m : Expr × state} (hm : (memberMachines d σs)[i]? = some m) :
    ∃ (hi : i < σs.length), m = (etcd_dist.serverProg d.cluster.withoutDiscovery i, σs[i]) := by
  unfold memberMachines at hm
  rw [List.getElem?_mapIdx] at hm
  obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hm
  obtain ⟨hiσ, rfl⟩ := List.getElem?_eq_some_iff.1 hσ
  exact ⟨hiσ, rfl⟩

/-- The members' crash boots and first-start preconditions, from the law's, at the start states `σs`. -/
theorem members_of_law [GoGlobalContext] [lctx : GoLocalContext] [GoSemanticsFunctions]
    {d : Deployment} {σs σo σn : List state}
    (Hσs : σs.length = d.cluster.members.length ∧ ∀ p ∈ d.cluster.members.zip σs, etcd_dist.ServerStart p.1 p.2)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs ++ σo ++ σn, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    {Q : Nat → Expr → (GoString → GoString) → Prop}
    (Hwp : ∀ (i : Nat) (m : etcd_dist.Member) (env : GoString → GoString), d.cluster.members[i]? = some m →
      env go!"ETCD_VERIFY" = go!"" → env go!"GRPC_BINARY_LOG_FILTER" = go!"" →
      Q i (etcd_dist.serverProg d.cluster.withoutDiscovery i) env) :
    ∀ (i : Nat) (m : Expr × state), (memberMachines d σs)[i]? = some m →
      Q i m.1 (extLocal Fs.fsExt m.2.world).env := by
  intro i m hm
  obtain ⟨hi, rfl⟩ := memberMachines_get hm
  have hi' : i < d.cluster.members.length := Hσs.1 ▸ hi
  exact Hwp i d.cluster.members[i] _ (List.getElem?_eq_getElem hi') (HEnv _ (List.getElem_mem _))
    (Hbinlog _ (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem _))))

/-- The members' first-start preconditions, from the law's (by the member's index, at its `ServerStart`). -/
theorem members_first_of_law [GoGlobalContext] [lctx : GoLocalContext] [GoSemanticsFunctions]
    {d : Deployment} {σs : List state}
    (Hσs : σs.length = d.cluster.members.length ∧ ∀ p ∈ d.cluster.members.zip σs, etcd_dist.ServerStart p.1 p.2)
    [G : GooseGlobalGS .hasLC etcd_dist.etcdDistGF]
    (Pc : Nat → GooseLocalGS etcd_dist.etcdDistGF → IProp etcd_dist.etcdDistGF) :
    ([∗list] i ↦ m ∈ d.cluster.members, ∀ (L : GooseLocalGS etcd_dist.etcdDistGF) (σ : state),
      ⌜L.goose_go_local_context = lctx⌝ -∗
      ⌜@ThreadGS.threadBound etcd_dist.etcdDistGF L.goose_threadGS = etcd_dist.etcdThreads⌝ -∗
      ⌜etcd_dist.ServerStart m σ⌝ -∗
      Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
      ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ⊢
    [∗list] i ↦ m ∈ memberMachines d σs, ∀ L : GooseLocalGS etcd_dist.etcdDistGF,
      ⌜L.goose_go_local_context = lctx⌝ -∗
      ⌜@ThreadGS.threadBound etcd_dist.etcdDistGF L.goose_threadGS = etcd_dist.etcdThreads⌝ -∗
      Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
      ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L := by
  have hsl : (memberMachines d σs).length = d.cluster.members.length := by simp [memberMachines, Hσs.1]
  let Ψ : Nat → IProp etcd_dist.etcdDistGF := fun i => iprop(∀ (L : GooseLocalGS etcd_dist.etcdDistGF) (σ : state),
      ⌜L.goose_go_local_context = lctx⌝ -∗
      ⌜@ThreadGS.threadBound etcd_dist.etcdDistGF L.goose_threadGS = etcd_dist.etcdThreads⌝ -∗
      ⌜∃ (hi : i < d.cluster.members.length), etcd_dist.ServerStart d.cluster.members[i] σ⌝ -∗
      Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
      ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L)
  refine (BigSepL.bigSepL_mono (Ψ := fun i _ => Ψ i) (fun {i m} hm => ?_)).trans
    ((idxL Ψ d.cluster.members (memberMachines d σs) hsl.symm).trans
      (BigSepL.bigSepL_mono (fun {i m} hm => ?_)))
  · iintro H %L %σ %hL %hth %hS Hfs Hgs
    obtain ⟨hi, hS⟩ := hS
    obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.1 hm
    iapply H $$ %L %σ %hL %hth %hS Hfs Hgs
  · obtain ⟨hi, rfl⟩ := memberMachines_get hm
    have hi' : i < d.cluster.members.length := Hσs.1 ▸ hi
    have hS := Hσs.2 (d.cluster.members[i], σs[i]) (List.mem_iff_getElem.mpr
      ⟨i, by simp [List.length_zip]; omega, by simp [List.getElem_zip]⟩)
    iintro H %L %hL %hth Hfs Hgs
    iapply H $$ %L %_ %hL %hth %(⟨hi', hS⟩ : ∃ (hi : i < d.cluster.members.length), etcd_dist.ServerStart d.cluster.members[i] _) Hfs Hgs

/-- **`K8sBootC`** (see the file header). -/
theorem k8sBootC_holds (hCS : ClusterStartNoneLaw) : K8sBootC := by
  intro gctx lctx sem srvA k8sA d Hd σs σo σn Hp Hfips Hmux G hb
  obtain ⟨boot, Hbf, Henv, Hσs, Hσo, Hσn, HEnv, Hbinlog⟩ := Hp
  have hrb : receiptBound etcd_dist.etcdDistGF ≤ 2 ^ 48 := by unfold etcd_dist.etcdSteps at hb; exact hb
  have hV := etcd_putget_dist.wenv_nonempty (GF := etcd_dist.etcdDistGF) mvcc.api.mvccApi_names_nonempty_law_holds
  have hauth : d.cluster.cfg.auth = false := Hd.2.1
  letI reg₀ : k8s.CompactorRegistry := ⟨default⟩
  iintro Hs
  imod netProto_alloc ⊤ with ⟨%π, #Hreg⟩
  unfold Deployment.memberAddrs
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hs, Hca⟩
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hm, Hsa⟩
  ihave Hm : iprop([∗list] a ∈ d.cluster.withoutDiscovery.members.flatMap etcd_dist.Member.addrs, addrUnset a) $$ [Hm]
  · iExactEq Hm; rfl
  imod (hCS d.cluster.withoutDiscovery Hd.1.withoutDiscovery rfl boot Hbf Henv.withoutDiscovery Hfips Hmux hb) $$ Hreg Hm
    with ⟨%c, %Pc, %Hc, #Hcf, Hetcd, #Hcs, -, %Hwp, Hfirst⟩
  obtain ⟨hlog, -, hcret, -⟩ := Hc
  have hauth' : d.cluster.withoutDiscovery.cfg.auth = false := hauth
  simp only [hauth']
  try isimp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at Hetcd
  ihave #Hcs' : etcd_dist.clientSvcFacts (etcd_dist.cmsD d.cluster) c.view $$ []
  · iExactEq Hcs; rfl
  ihave Hsc : iprop([∗list] a ∈ d.storeAddrs ++ d.compAddrs, addrUnset a) $$ [Hsa Hca]
  · iapply BigSepL.bigSepL_append.2
    iframe Hsa Hca
  imod (k8s_startS (GF := etcd_dist.etcdDistGF) localDummy
      (by
        intro L ρ
        letI : HeapGS HasLC.hasLC etcd_dist.etcdDistGF := ⟨G, { L with goose_go_local_context := lctx }⟩
        exact github_com.mit_pdos.etcd_grove.examples.lib.remote.Do.wp_proof_svc EtcdGrove.remote.wp_attempt
          EtcdGrove.remote.wp_hang github_com.goose_lang.primitive.wp_NewProph
          github_com.goose_lang.primitive.ProphId.wp_ResolveU64)
      (by
        intro L reg
        letI : HeapGS HasLC.hasLC etcd_dist.etcdDistGF := ⟨G, { L with goose_go_local_context := lctx }⟩
        intro _ _ upd
        exact wp_StoreCodec (GF := etcd_dist.etcdDistGF) (reg := reg) upd)
      d Hd boot Hbf hrb hV c hlog (hcret.trans (cretOf_wf Hd))) $$ Hreg [Hetcd] Hsc with ⟨HO, HN⟩
  · iframe Hcf Hetcd Hcs'
  let OS : Nat → IProp etcd_dist.etcdDistGF := fun j => iprop(∀ L : GooseLocalGS etcd_dist.etcdDistGF,
    ⌜@ThreadGS.threadBound etcd_dist.etcdDistGF L.goose_threadGS ≤ 2 ^ 30 - 1⌝ →
    ∀ reg : EtcdGrove.k8s.CompactorRegistry,
    letI : HeapGS HasLC.hasLC etcd_dist.etcdDistGF := ⟨G, { L with goose_go_local_context := lctx }⟩;
    orchShareK (GF := etcd_dist.etcdDistGF) (reg := reg) (cO (GF := etcd_dist.etcdDistGF)) d (W64 (Int.ofNat j)))
  let NS : Nat → IProp etcd_dist.etcdDistGF := fun n => iprop(∀ L : GooseLocalGS etcd_dist.etcdDistGF,
    ⌜@ThreadGS.threadBound etcd_dist.etcdDistGF L.goose_threadGS ≤ 2 ^ 30 - 1⌝ →
    ∀ reg : EtcdGrove.k8s.CompactorRegistry,
    letI : HeapGS HasLC.hasLC etcd_dist.etcdDistGF := ⟨G, { L with goose_go_local_context := lctx }⟩;
    iprop(k8s.regAuth (reg := reg) (∅ : GMap GoString GName) ==∗
      nodeShareK (GF := etcd_dist.etcdDistGF) (sN (GF := etcd_dist.etcdDistGF))
        (cN (GF := etcd_dist.etcdDistGF) (reg := reg)) d (W64 (Int.ofNat n))))
  let Ps : Nat → IProp etcd_dist.etcdDistGF := fun j => if j < orchCount then OS j else NS (j - orchCount)
  have hB : (orchMachines d σo).length = orchCount := by simp [orchMachines, Hσo.1]
  have hC : (clientMachines d σn).length = d.nodeCount := by simp [clientMachines, Hσn.1]
  imodintro
  iexists Pc, Ps
  isplitr
  · ipureintro
    exact members_of_law (σo := σo) (σn := σn) (Q := fun i e env =>
      Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcd_dist.etcdThreads 0
        etcd_dist.etcdSteps e env (Pc i)) Hσs HEnv Hbinlog Hwp
  isplitr
  · ipureintro
    intro j mc hmc
    have hbl := Hbinlog mc.2 (machines_env (by
      rw [machines_eq_split]; exact List.mem_append_right _ (List.mem_of_getElem? hmc)))
    rcases Nat.lt_or_ge j orchCount with hj | hj
    · rw [List.getElem?_append_left (by omega)] at hmc
      unfold orchMachines at hmc
      rw [List.getElem?_mapIdx] at hmc
      obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hmc
      show Net.DistBootWpSLT _ _ _ _ _ (if j < orchCount then OS j else _)
      rw [ite_eq_left hj]
      exact orchBootK d Hfips j σ hbl
    · obtain ⟨n, rfl⟩ : ∃ n, j = orchCount + n := ⟨j - orchCount, by omega⟩
      rw [List.getElem?_append_right (by omega), hB, Nat.add_sub_cancel_left] at hmc
      unfold clientMachines at hmc
      rw [List.getElem?_mapIdx] at hmc
      obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hmc
      show Net.DistBootWpSLT _ _ _ _ _ (if orchCount + n < orchCount then OS (orchCount + n) else
        NS (orchCount + n - orchCount))
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
      exact nodeBootK d Hfips n σ hbl
  isplitl [Hfirst]
  · iapply (members_first_of_law Hσs Pc) $$ [Hfirst]
    iExactEq Hfirst; rfl
  · iapply BigSepL.bigSepL_append.2
    isplitl [HO]
    · iapply (range_bigSepL_idx Ps orchCount _ hB)
      iapply (BigSepL.bigSepL_mono (Φ := fun _ j => OS j) (Ψ := fun _ j => Ps j) (fun {k x} hk => by
        obtain ⟨hk1, rfl⟩ := List.getElem?_eq_some_iff.1 hk
        simp only [List.getElem_range]
        simp only [List.length_range] at hk1
        show OS k ⊢ (if k < orchCount then OS k else _)
        rw [ite_eq_left hk1])) $$ HO
    · rw [hB]
      iapply (range_bigSepL_idx (fun n => Ps (n + orchCount)) d.nodeCount _ hC)
      iapply (BigSepL.bigSepL_mono (Φ := fun _ n => NS n) (Ψ := fun _ n => Ps (n + orchCount))
        (fun {k x} hk => by
        obtain ⟨hk1, rfl⟩ := List.getElem?_eq_some_iff.1 hk
        simp only [List.getElem_range]
        show NS k ⊢ (if k + orchCount < orchCount then OS (k + orchCount) else NS (k + orchCount - orchCount))
        rw [ite_eq_right (by omega), Nat.add_sub_cancel])) $$ HN

/-- **`K8sBootCBad`** (see the file header). -/
theorem k8sBootCBad_holds (hhost : netutil.GetDefaultHost.law) (hCS : ClusterStartNoneLaw) : K8sBootCBad := by
  intro gctx lctx sem srvA k8sA d Hd σs σo σn Hp Hfips Hmux G hb
  obtain ⟨boot, Hbf, Henv, Hσs, Hσo, Hσn, HEnv, Hbinlog⟩ := Hp
  have Hk : ∀ (j : Nat) (m : Expr × state), (orchMachines d σo ++ clientMachines d σn)[j]? = some m →
      Net.DistBootWpSLT etcd_dist.etcdThreads 0 etcd_dist.etcdSteps m.1 m.2
        (iprop(True) : IProp etcd_dist.etcdDistGF) := by
    intro j m hm
    have hm' := List.mem_of_getElem? hm
    have hbl := Hbinlog m.2 (machines_env (by rw [machines_eq_split]; exact List.mem_append_right _ hm'))
    simp only [orchMachines, clientMachines, List.mem_append, List.mem_mapIdx] at hm'
    rcases hm' with ⟨j, hj, rfl⟩ | ⟨n, hn, rfl⟩
    · exact orchBootBad d Hd Hfips j _ hbl
    · exact nodeBootBad d Hd Hfips n _ hbl
  have HT : ⊢ ([∗list] j ↦ _m ∈ orchMachines d σo ++ clientMachines d σn, (iprop(True) : IProp etcd_dist.etcdDistGF)) :=
    BigSepL.bigSepL_intro (P := (emp : IProp etcd_dist.etcdDistGF)) fun _ _ _ => true_intro
  by_cases Hc : d.cluster.withoutDiscovery.WellFormed
  · have hba : badAddrs d = d.cluster.addrs := by simp [badAddrs, Hc]
    rw [hba]
    iintro Hs
    simp only [etcd_dist.Deployment.addrs]
    icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hm, -⟩
    imod netProto_alloc ⊤ with ⟨%π, #Hreg⟩
    ihave Hm : iprop([∗list] a ∈ d.cluster.withoutDiscovery.members.flatMap etcd_dist.Member.addrs, addrUnset a) $$ [Hm]
    · iExactEq Hm; rfl
    imod (hCS d.cluster.withoutDiscovery Hc rfl boot Hbf Henv.withoutDiscovery Hfips Hmux hb) $$ Hreg Hm
      with ⟨%c, %Pc, -, -, -, -, -, %Hwp, Hfirst⟩
    imodintro
    iexists Pc, (fun _ => (iprop(True) : IProp etcd_dist.etcdDistGF))
    isplitr
    · ipureintro
      exact members_of_law (σo := σo) (σn := σn) (Q := fun i e env =>
        Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcd_dist.etcdThreads 0
          etcd_dist.etcdSteps e env (Pc i)) Hσs HEnv Hbinlog Hwp
    isplitr
    · ipureintro
      exact Hk
    isplitl [Hfirst]
    · iapply (members_first_of_law Hσs Pc) $$ [Hfirst]
      iExactEq Hfirst; rfl
    · iapply HT
  · have hba : badAddrs d = [] := by simp [badAddrs, Hc]
    rw [hba]
    iintro -
    imodintro
    iexists (fun _ (L : GooseLocalGS etcd_dist.etcdDistGF) => ownGoState (hG := L.goose_go_stateGS) ∅),
      (fun _ => (iprop(True) : IProp etcd_dist.etcdDistGF))
    isplitr
    · ipureintro
      intro i m hm
      obtain ⟨hi, rfl⟩ := memberMachines_get hm
      have hbl := Hbinlog σs[i] (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem _)))
      exact etcd_dist.crashBootBad_of_wp _ _
        (fun L hL hE => etcd_dist.serverBadWp d.cluster.withoutDiscovery Hc Hfips i L hL ((congrFun hE _).trans hbl) hhost)
    isplitr
    · ipureintro
      exact Hk
    isplitl
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp etcd_dist.etcdDistGF)) (fun _ _ _ => by
        iintro - %L %_ %_ - Hgs
        imodintro
        iexact Hgs))
      iempintro
    · iapply HT

/-- **`k8s_robust` from etcd-dist's crash cluster start at `.none`** (`ClusterStartNoneLaw`, N3): the skeleton
`k8s_robust_of_boot` with both boots. -/
theorem k8s_robust_of_law (hhost : netutil.GetDefaultHost.law) (hCS : ClusterStartNoneLaw) : k8s_robust.spec :=
  k8s_robust_of_boot (k8sBootC_holds hCS) (k8sBootCBad_holds hhost hCS)

end k8s_dist
end EtcdGrove
end Perennial

end
