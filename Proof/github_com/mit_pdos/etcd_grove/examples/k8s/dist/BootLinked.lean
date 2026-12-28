/- Lean-first (no Rocq counterpart).

# `k8s/dist`: every machine's boot on a well-formed deployment (K12 S8, K12b-34, `notes/k8s-dist-k12-scope.md`)

`k8sBootNC_holds : K8sBootNC` (`BootSkel.lean`), from the start `k8s_startG` (`Start.lean`):
* an orchestrator machine (`orchBootK`) fixes its own local ghost state `L` and allocates its compactor registry
  (`regAuth_alloc`, the authority dropped), specializes its share there and runs `dist`'s initialization, the
  deployment's literal and `Orchestrator` (`DispatchLinked.wp_Orchestrator`);
* a client machine (`nodeBootK`) does the same, but passes its registry's `regAuth ∅` to its share's update (a
  compactor machine claims its endpoints there), then `NodeDeployment` (`DispatchLinked.wp_NodeDeployment`);
* a member runs etcd-dist's member boot (`member_boot_dist`, lease mode `.none`).

No hypothesis, no axiom of its own. A linking module (`*Linked`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.DispatchLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.BootBadLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.Start
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLawsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.LocalDummy
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.AdequacyMember
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Do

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

section boot
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
  [k8s_sem : dist.Assumptions]

/-- **An orchestrator machine on a well-formed deployment**, from its share as `k8s_startG` gives it. -/
theorem orchBootK [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (d : Deployment) (Hfips : crypto.fips140.GodebugFips140Off) (j : Nat) (σ : state)
    (Hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    [G : GooseGlobalGS .hasLC etcd_dist.etcdDistGF] [π : NetProtoGS] :
    Net.DistBootWpSLT etcd_dist.etcdThreads 0 etcd_dist.etcdSteps (orchProg d j) σ
      (iprop(∀ L : GooseLocalGS etcd_dist.etcdDistGF,
        ⌜@ThreadGS.threadBound etcd_dist.etcdDistGF L.goose_threadGS ≤ 2 ^ 30 - 1⌝ →
        ∀ reg : EtcdGrove.k8s.CompactorRegistry,
        letI : HeapGS HasLC.hasLC etcd_dist.etcdDistGF := ⟨G, { L with goose_go_local_context := lctx }⟩;
        orchShareK (GF := etcd_dist.etcdDistGF) (reg := reg) (cO (GF := etcd_dist.etcdDistGF)) d (W64 (Int.ofNat j)))) := by
  intro hG hGG hL hlo hrb hT
  obtain ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩ := hG
  simp only at hGG hL
  subst hGG hL
  letI hG : HeapGS .hasLC etcd_dist.etcdDistGF := ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩
  have hm : orchMachinePureK (GF := etcd_dist.etcdDistGF) :=
    ⟨etcd_putget_dist.wenv_nonempty mvcc.api.mvccApi_names_nonempty_law_holds,
      by rw [hT]; unfold etcd_dist.etcdThreads; omega, by unfold etcd_dist.etcdSteps at hrb; omega,
      EtcdGrove.rpctypesEtcdError_asTarget⟩
  have htb : @ThreadGS.threadBound etcd_dist.etcdDistGF th ≤ 2 ^ 30 - 1 := by
    have := hT; unfold etcd_dist.etcdThreads at this; exact this ▸ (by omega)
  iintro Hshare Hls Hgs Htok
  icases Net.localStart_fsEnv σ.world $$ Hls with ⟨%hE, -⟩
  imod (prometheus.regKeys_alloc (GF := etcd_dist.etcdDistGF) dist.regQs dist_regQsOk) with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS etcd_dist.etcdDistGF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := etcd_dist.etcdDistGF) dist.regQs $$ Hregs
  imod (k8s.regAuth_alloc (GF := etcd_dist.etcdDistGF)) with ⟨%γc, -⟩
  letI : k8s.CompactorRegistry := ⟨γc⟩
  ispecialize Hshare $$ %(⟨fl, lc, nh, gs, th, cr⟩ : GooseLocalGS etcd_dist.etcdDistGF) %htb %(⟨γc⟩ : k8s.CompactorRegistry)
  ihave Hown := ownInitializing_of_empty (dist.getIsPkgInit (GF := etcd_dist.etcdDistGF)) $$ Hgs
  imodintro
  unfold orchProg
  wp_apply (dist.wp_initialize' Hfips ((congrFun hE _).trans Hbl) _ dist.getIsPkgInit_wf) $$ [Hown Hns] as ⟨-, #Hpkg⟩
  · iframe
  wp_bind (deploymentLit d)
  iapply wp_deploymentLit
  iintro %v #Hrepr
  wp_apply (wp_Orchestrator (GF := etcd_dist.etcdDistGF) (hG := hG) v d (W64 (Int.ofNat j)) Hfips hm)
    $$ [Hshare Htok]
  · iframe #
    iframe Htok
    iintro %_
    iexact Hshare
  all_goals (ipureintro; rfl)

/-- **A client machine on a well-formed deployment**, from its share as `k8s_startG` gives it: the machine's
registry authority, allocated here, feeds the share's update. -/
theorem nodeBootK [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (d : Deployment) (Hfips : crypto.fips140.GodebugFips140Off) (n : Nat) (σ : state)
    (Hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    [G : GooseGlobalGS .hasLC etcd_dist.etcdDistGF] [π : NetProtoGS] :
    Net.DistBootWpSLT etcd_dist.etcdThreads 0 etcd_dist.etcdSteps (nodeProg d n) σ
      (iprop(∀ L : GooseLocalGS etcd_dist.etcdDistGF,
        ⌜@ThreadGS.threadBound etcd_dist.etcdDistGF L.goose_threadGS ≤ 2 ^ 30 - 1⌝ →
        ∀ reg : EtcdGrove.k8s.CompactorRegistry,
        letI : HeapGS HasLC.hasLC etcd_dist.etcdDistGF := ⟨G, { L with goose_go_local_context := lctx }⟩;
        iprop(k8s.regAuth (reg := reg) (∅ : GMap GoString GName) ==∗
          nodeShareK (GF := etcd_dist.etcdDistGF) (sN (GF := etcd_dist.etcdDistGF))
            (cN (GF := etcd_dist.etcdDistGF) (reg := reg)) d (W64 (Int.ofNat n))))) := by
  intro hG hGG hL hlo hrb hT
  obtain ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩ := hG
  simp only at hGG hL
  subst hGG hL
  letI hG : HeapGS .hasLC etcd_dist.etcdDistGF := ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩
  have htb : @ThreadGS.threadBound etcd_dist.etcdDistGF th ≤ 2 ^ 30 - 1 := by
    have := hT; unfold etcd_dist.etcdThreads at this; exact this ▸ (by omega)
  iintro Hshare Hls Hgs Htok
  icases Net.localStart_fsEnv σ.world $$ Hls with ⟨%hE, -⟩
  imod (prometheus.regKeys_alloc (GF := etcd_dist.etcdDistGF) dist.regQs dist_regQsOk) with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS etcd_dist.etcdDistGF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := etcd_dist.etcdDistGF) dist.regQs $$ Hregs
  imod (k8s.regAuth_alloc (GF := etcd_dist.etcdDistGF)) with ⟨%γc, Hra⟩
  letI : k8s.CompactorRegistry := ⟨γc⟩
  ispecialize Hshare $$ %(⟨fl, lc, nh, gs, th, cr⟩ : GooseLocalGS etcd_dist.etcdDistGF) %htb
    %(⟨γc⟩ : k8s.CompactorRegistry)
  imod Hshare $$ Hra with Hshare
  ihave Hown := ownInitializing_of_empty (dist.getIsPkgInit (GF := etcd_dist.etcdDistGF)) $$ Hgs
  imodintro
  unfold nodeProg
  wp_apply (dist.wp_initialize' Hfips ((congrFun hE _).trans Hbl) _ dist.getIsPkgInit_wf) $$ [Hown Hns] as ⟨-, #Hpkg⟩
  · iframe
  wp_bind (deploymentLit d)
  iapply wp_deploymentLit
  iintro %v #Hrepr
  wp_apply (wp_NodeDeployment (GF := etcd_dist.etcdDistGF) (hG := hG) v d (W64 (Int.ofNat n)) Hfips)
    $$ [Hshare Htok]
  · iframe #
    iframe Htok
    iintro %_
    iexact Hshare
  all_goals (ipureintro; rfl)

/-- `[∗list]` by index depends only on the list's length. -/
theorem idx_bigSepL {PROP : Type _} [BI PROP] {A B : Type _} :
    ∀ (Φ : Nat → PROP) (l : List A) (l' : List B), l.length = l'.length →
      ([∗list] i ↦ _x ∈ l, Φ i) ⊢ [∗list] i ↦ _y ∈ l', Φ i
  | _, [], [], _ => .rfl
  | Φ, _ :: l, _ :: l', h =>
    (BigSepL.bigSepL_cons (Φ := fun i _ => Φ i)).1.trans ((sep_mono .rfl (idx_bigSepL (fun k => Φ (k + 1)) l l'
      (by simpa using h))).trans (BigSepL.bigSepL_cons (Φ := fun i _ => Φ i)).2)

/-- `[∗list]` over `List.range n` by element is `[∗list]` by index over any list of length `n`. -/
theorem range_bigSepL_idx {GF : BundledGFunctors} {B : Type _} (Φ : Nat → IProp GF) (n : Nat) (l : List B)
    (h : l.length = n) :
    ([∗list] j ∈ List.range n, Φ j) ⊢ [∗list] i ↦ _y ∈ l, Φ i := by
  refine (BigSepL.bigSepL_mono (Φ := fun _ j => Φ j) (Ψ := fun i _ => Φ i) fun {k x} hk => ?_).trans
    (idx_bigSepL _ _ _ (by simp [h]))
  obtain ⟨hk1, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  simp only [List.getElem_range]
  exact .rfl

end boot

/-- **`K8sBootNC`** (see the file header): the start `k8s_startG` at `localDummy` (its updates are global),
then each machine's boot from its share: members by `member_boot_dist` (lease mode `.none`), orchestrators by
`orchBootK`, client machines by `nodeBootK`. -/
theorem k8sBootNC_holds (hhost : netutil.GetDefaultHost.law) (hEMnc : etcd_dist.server.distEtcdMainNC.law) : K8sBootNC := by
  intro gctx lctx sem srvA k8sA d Hd σs σo σn Hp Hfips Hmux G hb
  obtain ⟨boot, Hbf, Henv, Hσs, Hσo, Hσn, HEnv, Hbinlog⟩ := Hp
  have hrb : receiptBound etcd_dist.etcdDistGF ≤ 2 ^ 48 := by unfold etcd_dist.etcdSteps at hb; exact hb
  have hV := etcd_putget_dist.wenv_nonempty (GF := etcd_dist.etcdDistGF) mvcc.api.mvccApi_names_nonempty_law_holds
  have hauth : d.cluster.cfg.auth = false := Hd.2.1
  have hsl : σs.length = d.cluster.members.length := Hσs.1
  letI reg₀ : k8s.CompactorRegistry := ⟨default⟩
  iintro Hs
  imod netProto_alloc ⊤ with ⟨%π, #Hreg⟩
  imod (k8s_startG (GF := etcd_dist.etcdDistGF) localDummy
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
      d Hd boot Hbf hrb hV) $$ Hreg Hs with ⟨HM, HO, HN⟩
  let MS : Nat → IProp etcd_dist.etcdDistGF := fun i => iprop(∃ c,
    etcd_dist.memberShareD c lease.Mode.none d.cluster (etcd_dist.distPs d.cluster) (etcd_dist.distCtxs d.cluster) boot i)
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
  let m := σs.length
  let Ps : Nat → IProp etcd_dist.etcdDistGF := fun i =>
    if i < m then MS i else if i < m + orchCount then OS (i - m) else NS (i - m - orchCount)
  have hA : (σs.mapIdx fun i σ => (serverProg d i, σ)).length = m := by simp [m]
  have hB : (σo.mapIdx fun j σ => (orchProg d j, σ)).length = orchCount := by simp [Hσo.1]
  have hC : (σn.mapIdx fun n σ => (nodeProg d n, σ)).length = d.nodeCount := by simp [Hσn.1]
  imodintro
  iexists Ps
  isplitr
  · ipureintro
    intro i mc hmc
    have hbl := Hbinlog mc.2 (machines_env (List.mem_of_getElem? hmc))
    unfold machines at hmc
    rcases Nat.lt_or_ge i m with hi | hi
    · rw [List.getElem?_append_left (by simp [List.length_append, hA]; omega),
        List.getElem?_append_left (by omega)] at hmc
      rw [List.getElem?_mapIdx] at hmc
      obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hmc
      obtain ⟨hiσ, rfl⟩ := List.getElem?_eq_some_iff.1 hσ
      have hi' : i < d.cluster.members.length := hsl ▸ hiσ
      have Hst := Hσs.2 (d.cluster.members[i], σs[i]) (List.mem_iff_getElem.mpr
        ⟨i, by simp [List.length_zip]; omega, by simp [List.getElem_zip]⟩)
      show Net.DistBootWpSLT _ _ _ _ _ (if i < m then MS i else _)
      rw [ite_eq_left hi]
      exact etcd_dist.server.member_boot_none d.cluster Hd.1 boot Hbf Henv Hfips Hmux i d.cluster.members[i] (List.getElem?_eq_getElem hi') σs[i] Hst
        (HEnv σs[i] (List.getElem_mem hiσ)) hbl
        -- (#99 gate (C)) the #99 premises, proved
        (fun L => EtcdGrove.CorruptionCheck.corruptLinks_law_holds (hG := ⟨inferInstance, etcd_dist.atCtx L⟩))
        -- (mainarm) `embed`'s initializer and the second arm, etcd's own main
        hhost (fun L => hEMnc L)
    · rcases Nat.lt_or_ge i (m + orchCount) with hi2 | hi2
      · obtain ⟨j, rfl⟩ : ∃ j, i = m + j := ⟨i - m, by omega⟩
        rw [List.getElem?_append_left (by simp [List.length_append, hA, hB]; omega),
          List.getElem?_append_right (by omega), hA, Nat.add_sub_cancel_left, List.getElem?_mapIdx] at hmc
        obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hmc
        show Net.DistBootWpSLT _ _ _ _ _ (if m + j < m then MS (m + j) else
          if m + j < m + orchCount then OS (m + j - m) else NS (m + j - m - orchCount))
        rw [ite_eq_right (by omega), ite_eq_left hi2, Nat.add_sub_cancel_left]
        exact orchBootK d Hfips j σ hbl
      · obtain ⟨n, rfl⟩ : ∃ n, i = m + orchCount + n := ⟨i - (m + orchCount), by omega⟩
        rw [List.getElem?_append_right (by simp [List.length_append, hA, hB]), List.length_append, hA, hB,
          Nat.add_sub_cancel_left, List.getElem?_mapIdx] at hmc
        obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hmc
        show Net.DistBootWpSLT _ _ _ _ _ (if m + orchCount + n < m then MS (m + orchCount + n) else
          if m + orchCount + n < m + orchCount then OS (m + orchCount + n - m)
          else NS (m + orchCount + n - m - orchCount))
        rw [ite_eq_right (by omega), ite_eq_right (by omega), show m + orchCount + n - m - orchCount = n by omega]
        exact nodeBootK d Hfips n σ hbl
  · unfold machines
    iapply BigSepL.bigSepL_append.2
    isplitl [HM HO]
    · iapply BigSepL.bigSepL_append.2
      isplitl [HM]
      · iapply (idx_bigSepL Ps d.cluster.members _ (by rw [hA]; exact hsl.symm))
        iapply (BigSepL.bigSepL_mono (Φ := fun i _ => MS i) (Ψ := fun i _ => Ps i) (fun {k x} hk => by
          have hk' : k < m := by have := (List.getElem?_eq_some_iff.1 hk).1; simp only [m]; omega
          show MS k ⊢ (if k < m then MS k else _)
          rw [ite_eq_left hk'])) $$ HM
      · rw [hA]
        iapply (range_bigSepL_idx (fun j => Ps (j + m)) orchCount _ hB)
        iapply (BigSepL.bigSepL_mono (Φ := fun _ j => OS j) (Ψ := fun _ j => Ps (j + m)) (fun {k x} hk => by
          obtain ⟨hk1, rfl⟩ := List.getElem?_eq_some_iff.1 hk
          simp only [List.getElem_range]
          simp only [List.length_range] at hk1
          show OS k ⊢ (if k + m < m then MS (k + m) else
            if k + m < m + orchCount then OS (k + m - m) else NS (k + m - m - orchCount))
          rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel])) $$ HO
    · rw [List.length_append, hA, hB]
      iapply (range_bigSepL_idx (fun n => Ps (n + (m + orchCount))) d.nodeCount _ hC)
      iapply (BigSepL.bigSepL_mono (Φ := fun _ n => NS n) (Ψ := fun _ n => Ps (n + (m + orchCount)))
        (fun {k x} hk => by
        obtain ⟨hk1, rfl⟩ := List.getElem?_eq_some_iff.1 hk
        simp only [List.getElem_range]
        show NS k ⊢ (if k + (m + orchCount) < m then MS (k + (m + orchCount)) else
          if k + (m + orchCount) < m + orchCount then OS (k + (m + orchCount) - m)
          else NS (k + (m + orchCount) - m - orchCount))
        rw [ite_eq_right (by omega), ite_eq_right (by omega), show k + (m + orchCount) - m - orchCount = k by omega])) $$ HN



/-- **`k8s_safe_nocrash` over both of a member's arms** (mainarm, 2026-12-28; plan piece J): `k8s_safe_nocrash` is this theorem
once its two open laws are proved: `k8s_safe_nocrash := k8s_safe_nocrash_of_mainLaws <host law> <no-crash main law>`. -/
theorem k8s_safe_nocrash_of_mainLaws (hhost : netutil.GetDefaultHost.law) (hEMnc : etcd_dist.server.distEtcdMainNC.law) :
    k8s_robust_nocrash.spec :=
  k8s_safe_nocrash_of_bootWF hhost hEMnc (k8sBootNC_holds hhost hEMnc)

end k8s_dist
end EtcdGrove
end Perennial
