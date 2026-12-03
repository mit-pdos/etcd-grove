/-
**The crash deployment's stable machines** (hraft_robust R7): the orchestrator's and the clients'
obligations in the crash bridge (`Net.StableBootWp`, `Net/Statement/NetFsBridge.lean`), over the net and
file extensions (`kvraftExts`): `StableBootWp` from a WP of the machine's program at every heap of the
statement's Go context (`stableBootWp_of`): the file extension's start resources and the main thread's
token are dropped (the orchestrator and the clients use no file). The programs' WPs are
`ProgsLinked.lean`'s (as the no-crash deployment's), applied in `TopLevelRobustness.lean`.
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.StartCrash
public import Net.Statement.NetFsBridgeT

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net NetFs

namespace github_com.hashicorp.raft.examples.hraftnet

attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExtsInterp kvraftExts_hasNet
  kvraftExts_hasFs GooseGlobalGS.gooseInvGS

section boot
variable [GoGlobalContext] {GF : BundledGFunctors}

/-- **A stable machine's obligation from its boot's WP**: `StableBootWp e σ Q` when, at every heap
over `G` whose Go context is `lctx` (given by its components), `e` is safe from `Q` and the empty
package state. -/
theorem stableBootWp_of [lctx : GoLocalContext] [G : GooseGlobalGS .hasLC GF] (e : Expr)
    (σ : state) (Q : IProp GF)
    (H : ∀ (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lenv : GoString → GoString) (Lheap : NaHeapGS Loc val GF)
        (Lgs : GoStateGS GF) (Lthr : ThreadGS GF) (Lcr : CrashGS GF),
      letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩
      Q ⊢ ownGoState ∅ -∗ WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }}) :
    StableBootWp e σ Q := by
  intro L hL
  obtain ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩ := L
  dsimp only at hL
  subst hL
  iintro HQ - Hgs -
  imodintro
  iapply H Lexts Lenv Lheap Lgs Lthr Lcr $$ HQ Hgs

end boot

end github_com.hashicorp.raft.examples.hraftnet
end Perennial
