/- Lean-first (no Rocq counterpart).

# `k8s/dist`: every machine's boot on a well-formed deployment (K12 S8, K12b-34, `notes/k8s-dist-k12-scope.md`)

The k8s machines' boots, for the crash theorem (`CrashBootLinked.lean`), from the start's shares (`Start.lean`). (Until 2026-12-26 a no-crash boot,
`k8sBootNC_holds`, used them too; the no-crash theorem now comes from the crash one, `crash/NoCrashOfLinked.lean`.)
* an orchestrator machine (`orchBootK`) fixes its own local ghost state `L` and allocates its compactor registry
  (`regAuth_alloc`, the authority dropped), specializes its share there and runs `dist`'s initialization, the
  deployment's literal and `Orchestrator` (`DispatchLinked.wp_Orchestrator`);
* a client machine (`nodeBootK`) does the same, but passes its registry's `regAuth ∅` to its share's update (a
  compactor machine claims its endpoints there), then `NodeDeployment` (`DispatchLinked.wp_NodeDeployment`).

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

end k8s_dist
end EtcdGrove
end Perennial
