/- Lean-first (no Rocq counterpart); #102 item 15, 2026-12-24.

# A round of the kube workload: its four steps and their wait group

As `MaintJoin.lean`, but a goroutine hands something back: `Done` gives up what the step returns, and `Wait` returns
what all the round's goroutines gave.
- `kubeTodo`: what the step of client `c` is given in round `i`: its slot, with at most `i` requests made and none in
  flight, and its part of the round;
- `kubeDid`: what it gives back: the same, with at most one more request made;
- `kubeRound_start`, `kubeRound_end`: a round's start, from the tally at rest, and its end, back to it.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KubeTallyDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.TokJoinLS
public import Perennial.Proof.sync.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Iris.ProgramLogic Iris.Std

section rounds
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- What the step of client `c` is given in round `i`. -/
def kubeTodo (ρ : KubeRound) (γ : KubeNames) (i c : Nat) : IProp GF :=
  iprop(∃ k : Nat, ⌜k ≤ i⌝ ∗ kubeSlot (Gg := hG.goose_globalGS) γ c (k, none) ∗ kubeSh ρ kubeQ)

/-- What it gives back. -/
abbrev kubeDid (ρ : KubeRound) (γ : KubeNames) (i c : Nat) : IProp GF := kubeTodo ρ γ (i + 1) c

/-- The clients' slots between rounds, before round `i`. -/
def kubeRest (γ : KubeNames) (n : Nat → Nat) : IProp GF :=
  iprop([∗list] c ∈ List.range 4, kubeSlot (Gg := hG.goose_globalGS) γ c (n c, none))

instance kubeTodo_timeless (ρ : KubeRound) (γ : KubeNames) (i c : Nat) : Timeless (kubeTodo (GF := GF) ρ γ i c) := by
  unfold kubeTodo kubeSlot kubeSh; infer_instance

/-- **A round starts.** -/
theorem kubeRound_start (t : Loc) (γ : KubeNames) (lk : GName) (tl : KTally) (n : Nat → Nat) (i : Nat)
    (hn : ∀ c < 4, n c ≤ i) :
    kubeFull (GF := GF) t γ tl ∗ kubeRest γ n ⊢ |={⊤}=> ∃ ρ : KubeRound, ⌜ρ.lk = lk⌝ ∗ isKubeRound t γ ρ ∗
      [∗list] c ∈ List.range 4, kubeTodo ρ γ i c := by
  iintro ⟨Hf, Hr⟩
  imod (isKubeRound_alloc t γ lk tl ⊤) $$ Hf with ⟨%ρ, %hρ, #Hi, H0, H1, H2, H3⟩
  imodintro
  iexists ρ
  iframe Hi
  isplitr
  · ipureintro; exact hρ
  iunfold kubeRest at Hr
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl]
  icases Hr with ⟨R0, R1, R2, R3, -⟩
  isplitl [H0 R0]
  · iunfold kubeTodo; iexists n 0; iframe H0 R0; ipureintro; exact hn 0 (by omega)
  isplitl [H1 R1]
  · iunfold kubeTodo; iexists n 1; iframe H1 R1; ipureintro; exact hn 1 (by omega)
  isplitl [H2 R2]
  · iunfold kubeTodo; iexists n 2; iframe H2 R2; ipureintro; exact hn 2 (by omega)
  isplitl [H3 R3]
  · iunfold kubeTodo; iexists n 3; iframe H3 R3; ipureintro; exact hn 3 (by omega)
  iapply BigSepL.bigSepL_nil.2; itrivial

/-- **A round ends.** -/
theorem kubeRound_end (t : Loc) (γ : KubeNames) (ρ : KubeRound) (i : Nat) :
    isKubeRound (GF := GF) t γ ρ ∗ ([∗list] c ∈ List.range 4, kubeTodo ρ γ i c) ⊢
      |={⊤}=> ∃ (tl : KTally) (n : Nat → Nat), ⌜∀ c < 4, n c ≤ i⌝ ∗ kubeFull t γ tl ∗ kubeRest γ n := by
  iintro ⟨#Hi, H⟩
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl]
  icases H with ⟨H0, H1, H2, H3, -⟩
  iunfold kubeTodo at H0
  iunfold kubeTodo at H1
  iunfold kubeTodo at H2
  iunfold kubeTodo at H3
  icases H0 with ⟨%n0, %h0, R0, H0⟩
  icases H1 with ⟨%n1, %h1, R1, H1⟩
  icases H2 with ⟨%n2, %h2, R2, H2⟩
  icases H3 with ⟨%n3, %h3, R3, H3⟩
  imod (isKubeRound_end t γ ρ) $$ [H0 H1 H2 H3] with ⟨%tl, Hf⟩
  · iframe H0 H1 H2 H3; iframe #
  imodintro
  iexists tl, fun c => match c with | 0 => n0 | 1 => n1 | 2 => n2 | _ => n3
  iframe Hf
  isplitr
  · ipureintro
    intro c hc
    match c, hc with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
  iunfold kubeRest
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl]
  iframe R0 R1 R2 R3

end rounds

namespace kubeJoin

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : sync.Assumptions]

def kubeJoinN : Namespace := nroot.@"RunKube"

/-- The spawning goroutine's: `n` added, which give `P`. -/
abbrev adder (wg : Loc) (n : Nat) (P : IProp GF) : IProp GF := sync.tokJoinLS.ownAdder kubeJoinN 0 1 wg n P

/-- One added, not yet started. -/
abbrev pending (wg : Loc) (P : IProp GF) : IProp GF := sync.tokJoinLS.ownPending kubeJoinN 0 1 wg P

/-- The goroutine's: to call `Done` with `P`. -/
def worker (wg : Loc) (P : IProp GF) : IProp GF :=
  iprop(sync.tokJoinLS.ownDone kubeJoinN 0 1 wg P ∗ threadTokFrom 2)

theorem init (wg : Loc) (Htb : threadBound GF ≤ 2 ^ 30) :
    wg ↦ zero_val sync.WaitGroup ⊢ |={⊤}=> adder (GF := GF) wg 0 iprop(True) := by
  iintro H
  imod sync.init_WaitGroup (kubeJoinN.@"wg") wg $$ H with ⟨%γwg, Hwg⟩
  iapply sync.tokJoinLS.init kubeJoinN 0 1 wg γwg ⊤ (by omega) $$ Hwg

/-- `wp_fork`: the goroutine deposits its own level 1, which returns the caller's level 0. -/
theorem wp_fork (wg : Loc) (P : IProp GF) (e : Expr) (Φ : val → IProp GF) :
    ⊢ pending wg P -∗
      ▷ (worker wg P -∗ levelTok 0 -∗ WP e {{ v, ⌜v.isPanic = false⌝ ∗ threadTok }}) -∗
      ▷ (levelTok 0 -∗ Φ #()) -∗
      WP (Fork e) {{ Φ }} := by
  iintro Hp He HΦ
  iapply wp_fork_tok_upd
  inext
  iintro Htok _
  icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨H0, H1⟩
  icases (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).1 $$ H1 with ⟨H1, Hrest⟩
  imod sync.tokJoinLS.start kubeJoinN 0 1 wg P ⊤ CoPset.subseteq_top $$ [Hp H1] with ⟨Hd, Hlt⟩
  · iframe
  imodintro
  isplitl [He Hd H0 Hrest]
  · iapply He $$ [Hd Hrest] H0
    iunfold worker
    iframe
  · iapply HΦ $$ Hlt

theorem wp_Done (wg : Loc) (P : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ worker wg P ∗ P ∗ levelTok 0 }}
      (App (Val (wg @!! go.GoType.PointerType sync.WaitGroup.ty @!! go!"Done")) (Val #()))
    {{ RET #(); threadTok }} := by
  wp_start_folded as ⟨Hw, HP, H0⟩
  iunfold worker at Hw
  icases Hw with ⟨Hd, Hrest⟩
  wp_apply (sync.tokJoinLS.WaitGroup.wp_Done_of sync.WaitGroup.wp_Done kubeJoinN 0 1 wg P) $$ [Hd HP] as H1
  · iframe Hd HP
  iapply HΦ
  iapply (threadTok_level0 (GF := GF)).2
  iframe H0
  iapply (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).2
  iframe H1 Hrest

end

end kubeJoin

end etcd_dist_client
end EtcdGrove
end Perennial
