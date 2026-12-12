/- Lean-first (no Rocq counterpart).

**Each machine's program, from its share** (phase 2 interface, the top level's per-machine case):
node `i`'s program (`nodeProg d i`, `chord_dist.machines`) is `chordnet`'s boot (`wp_boot`), the
deployment's literal (`wp_deploymentLit`), then `Node` (`Node.spec`), from the machine's empty
package state and its share, `□ (⌜d.WF⌝ -∗ chordNet (isDeplVnode d))` (persistent: the same in every
generation of a machine that crashes and restarts).

A linking module by name (`*Linked`): it takes `Node.spec` as a hypothesis, which the top level
passes from `Link.lean`.
-/
module

public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.BootLinked
public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.DeploymentLit
public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.Start
public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.Node

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace chord_dist

open github_com.armon.go_chord github_com.armon.go_chord.examples

section progs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- Node `i`'s program (`machines`' element `i`). -/
abbrev nodeProg (d : Deployment) (i : Nat) : Expr :=
  chordnet.initialize' #() ;; (@! chordnet.Node) (deploymentLit d) #(W64 i)

theorem getElem?_map_range {α : Type _} (n i : Nat) (f : Nat → α) (a : α)
    (h : ((List.range n).map f)[i]? = some a) : i < n ∧ a = f i := by
  rw [List.getElem?_map] at h
  by_cases hi : i < n
  · rw [List.getElem?_range hi] at h
    exact ⟨hi, (Option.some.inj h).symm⟩
  · rw [List.getElem?_eq_none (by simpa using hi)] at h
    cases h

/-- **Machine `i`** is node `i`'s. -/
theorem machines_getElem? (d : Deployment) (σ : Nat → state) (i : Nat) (m : Expr × state)
    (h : (machines d σ)[i]? = some m) : i < d.nodes.length ∧ m = (nodeProg d i, σ i) :=
  getElem?_map_range _ _ _ _ h

end progs

section good
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : chordnet.Assumptions]
variable [π : NetProtoGS]

/-- A machine's share (persistent). -/
def nodeShare (d : Deployment) : IProp GF :=
  iprop(□ (⌜d.WF⌝ -∗ chordNet (Gg := hG.goose_globalGS) (isDeplVnode d)))

instance nodeShare_persistent (d : Deployment) : Persistent (nodeShare (GF := GF) d) := by
  unfold nodeShare; infer_instance

/-- **Node `i`'s machine** (see the file header). -/
theorem wp_nodeProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (hfips : crypto.fips140.GodebugFips140Off) (htb : threadBound GF ≤ 2 ^ 30)
    (wp_Node : chordnet.Node.spec (GF := GF) (hG := hG)) (d : Deployment) (i : Nat) :
    ⊢ nodeShare d -∗ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (nodeProg d i) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro #Hsh Hgs Htok
  unfold nodeProg
  wp_apply chordnet.wp_boot $$ Hgs as #Hkp
  wp_pures
  wp_bind (deploymentLit d)
  iapply wp_deploymentLit
  iintro %v #Hrepr
  wp_apply (wp_Node d v (W64 (i : Int)) hfips htb) $$ [Htok]
  · iunfold nodeShare at Hsh
    iframe
    iframe #
  ipureintro; rfl

end good

end chord_dist

end Perennial
