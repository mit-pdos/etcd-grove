/- `RunMaint` workers need level 0 for fresh connections. The wait group
holds each worker's level 1 until `Done`. The counters live under their
own mutex, so no worker result has to pass through `Wait`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.TokJoinLS
public import Perennial.Proof.sync.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove.etcd_dist_client.maintJoin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : sync.Assumptions]

def maintN : Namespace := nroot.@"RunMaint"

abbrev adder (wg : Loc) (n : Nat) : IProp GF :=
  sync.tokJoinLS.ownAdder maintN 0 1 wg n iprop(True)

abbrev pending (wg : Loc) : IProp GF :=
  sync.tokJoinLS.ownPending maintN 0 1 wg iprop(True)

def worker (wg : Loc) : IProp GF :=
  iprop(sync.tokJoinLS.ownDone maintN 0 1 wg iprop(True) ∗ threadTokFrom 2)

theorem init (wg : Loc) (Htb : threadBound GF ≤ 2 ^ 30) :
    wg ↦ zero_val sync.WaitGroup ⊢ |={⊤}=> adder (GF := GF) wg 0 := by
  iintro H
  imod sync.init_WaitGroup (maintN.@"wg") wg $$ H with ⟨%γwg, Hwg⟩
  iapply sync.tokJoinLS.init maintN 0 1 wg γwg ⊤ (by omega) $$ Hwg

theorem wp_Add (wg : Loc) (n : Nat) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ adder wg n ∗ levelTok 0 }}
      (App (Val (wg @!! go.GoType.PointerType sync.WaitGroup.ty @!! go!"Add")) (Val #(W64 1)))
    {{ RET #(); adder wg (n + 1) ∗ pending wg }} := by
  wp_start_folded as ⟨Ha, Hlt⟩
  wp_apply (sync.tokJoinLS.WaitGroup.wp_Add_of sync.WaitGroup.wp_Add iprop(True)
    maintN 0 1 wg n iprop(True)) $$ [Ha Hlt] as ⟨Ha, Hp⟩
  · iframe
  iapply HΦ
  iframe Hp
  iapply sync.tokJoinLS.ownAdder_wand iprop(True) maintN 0 1 wg (n + 1)
    iprop(True ∗ True) $$ [] Ha
  iintro _
  itrivial

/-- The new thread deposits its own level 1, returning the caller's pending level 0. -/
theorem wp_fork (wg : Loc) (e : Expr) (Φ : val → IProp GF) :
    ⊢ pending wg -∗
      ▷ (worker wg -∗ levelTok 0 -∗ WP e {{ v, ⌜v.isPanic = false⌝ ∗ threadTok }}) -∗
      ▷ (levelTok 0 -∗ Φ #()) -∗
      WP (Fork e) {{ Φ }} := by
  iintro Hp He HΦ
  iapply wp_fork_tok_upd
  inext
  iintro Htok _
  icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨H0, H1⟩
  icases (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).1 $$ H1 with ⟨H1, Hrest⟩
  imod sync.tokJoinLS.start maintN 0 1 wg iprop(True) ⊤ CoPset.subseteq_top
    $$ [Hp H1] with ⟨Hd, Hlt⟩
  · iframe
  imodintro
  isplitl [He Hd H0 Hrest]
  · iapply He $$ [Hd Hrest] H0
    iunfold worker
    iframe
  · iapply HΦ $$ Hlt

theorem wp_Done (wg : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ worker wg ∗ levelTok 0 }}
      (App (Val (wg @!! go.GoType.PointerType sync.WaitGroup.ty @!! go!"Done")) (Val #()))
    {{ RET #(); threadTok }} := by
  wp_start_folded as ⟨Hw, H0⟩
  iunfold worker at Hw
  icases Hw with ⟨Hd, Hrest⟩
  wp_apply (sync.tokJoinLS.WaitGroup.wp_Done_of sync.WaitGroup.wp_Done maintN 0 1 wg iprop(True))
    $$ [Hd] as H1
  · iframe Hd
  iapply HΦ
  iapply (threadTok_level0 (GF := GF)).2
  iframe H0
  iapply (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).2
  iframe H1 Hrest

theorem wp_Wait (wg : Loc) (n : Nat) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ adder wg n }}
      (App (Val (wg @!! go.GoType.PointerType sync.WaitGroup.ty @!! go!"Wait")) (Val #()))
    {{ RET #(); True }} := by
  wp_start_folded as Ha
  wp_apply (sync.tokJoinLS.WaitGroup.wp_Wait_of sync.WaitGroup.wp_Wait maintN 0 1 wg n iprop(True))
    $$ [Ha] as -
  · iframe
  iapply HΦ
  itrivial

end EtcdGrove.etcd_dist_client.maintJoin
end Perennial
