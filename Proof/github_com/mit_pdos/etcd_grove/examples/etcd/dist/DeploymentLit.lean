/- Lean-first (no Rocq counterpart).

# `etcd/dist`: the deployment's composite literal evaluates

`deploymentLit d` (`TopLevelDefs.lean`), the Go composite literal every machine's boot program
evaluates, evaluates without panicking to a value `v` with `deploymentRepr v d`.

The generic part (array and slice literals of expressions: `wp_sliceLit_exprs`) is in
`Proof/SliceLit.lean`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Repr
public import Proof.SliceLit

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-! ## The deployment's literal -/

namespace EtcdGrove
namespace etcd_dist

open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section exprs
variable [GooseExts] [GoGlobalContext]

/-- A member's struct literal (`deploymentLit`'s element of `Members`). -/
abbrev memberLitE (m : Member) : Expr :=
  App (Val (GoInstruction (CompositeLiteral deployment.Member.ty))) (LiteralValue
    [KeyedElement (some (KeyField go!"Name")) (ElementExpression go.string (Val #m.name)),
     KeyedElement (some (KeyField go!"Peer")) (ElementExpression go.string (Val #m.peer)),
     KeyedElement (some (KeyField go!"Client")) (ElementExpression go.string (Val #m.client)),
     KeyedElement (some (KeyField go!"BlockingDefrag")) (ElementExpression go.bool (Val #m.blockingDefrag)),
     KeyedElement (some (KeyField go!"Health")) (ElementExpression go.string (Val #m.health)),
     KeyedElement (some (KeyField go!"StopAfter")) (ElementExpression go.int64 (Val #m.stopAfter))])

/-- A workload's struct literal (`deploymentLit`'s element of `Workloads`). -/
abbrev workloadLitE (w : Workload) : Expr :=
  App (Val (GoInstruction (CompositeLiteral deployment.Workload.ty))) (LiteralValue
    [KeyedElement (some (KeyField go!"Kind")) (ElementExpression deployment.Kind.ty (Val #w.kind)),
     KeyedElement (some (KeyField go!"Clients")) (ElementExpression go.int (Val #w.clients)),
     KeyedElement (some (KeyField go!"Ops")) (ElementExpression go.int (Val #w.ops))])

/-- A workload's client machines' addresses, as a slice literal (`deploymentLit`'s element of
`Nodes`). -/
abbrev nodesLitE (ns : List GoString) : Expr :=
  App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType go.string)))) (LiteralValue
    (ns.map (fun n => arrayLitKEe go.string (Val #n))))

end exprs

section lit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : deployment.Assumptions]

theorem wp_memberLitE {s : Stuckness} {E : CoPset} (m : Member) (Ψ : val → IProp GF) :
    iprop(∀ v : deployment.Member, ⌜v = m.val⌝ -∗ Ψ #v) ⊢ WP (memberLitE m) @ s; E {{ Ψ }} := by
  iintro H
  unfold memberLitE
  wp_pures
  iapply H
  ipureintro; rfl

theorem wp_workloadLitE {s : Stuckness} {E : CoPset} (w : Workload) (Ψ : val → IProp GF) :
    iprop(∀ v : deployment.Workload, ⌜v = w.val⌝ -∗ Ψ #v) ⊢ WP (workloadLitE w) @ s; E {{ Ψ }} := by
  iintro H
  unfold workloadLitE
  wp_pures
  iapply H
  ipureintro; rfl

theorem wp_nodesLitE {s : Stuckness} {E : CoPset} (ns : List GoString) (Ψ : val → IProp GF) :
    iprop(∀ sl : GoSlice, sl ↦* ns -∗ Ψ #sl) ⊢ WP (nodesLitE ns) @ s; E {{ Ψ }} := by
  iintro H
  unfold nodesLitE
  wp_pure
  iapply (wp_sliceLit_exprs (V := GoString) (t := go.string) (fun n => Val #n)
    (fun n v => iprop(⌜v = id n⌝)) (fun n Ψ' => by iintro H'; wp_pures; iapply H'; ipureintro; rfl) ns)
  iintro %sl %vs Hsl Hvs
  ihave %Hvs := bigSepL2_eq_map id ns vs $$ Hvs
  rw [List.map_id] at Hvs
  subst Hvs
  iapply H $$ Hsl

/-- **The deployment's literal evaluates, with ten later credits** (P4-21, B4R-10): `deploymentLit d` evaluates,
without panicking, to a Go value holding `d` (`deploymentRepr`, persistent), and six of its pure steps give a
later credit each (P4's generation slot: the boot strips `memberGen`'s later, allocates the keep slot, with two
for the restart keep's closed arm, and closes the slot with them; #92 F10, 2026-12-09: four more for the robust
scaffold's crash law, `crashCredits`, deposited in the generation slot's booted arm). -/
theorem wp_deploymentLit_lc10 {s : Stuckness} {E : CoPset} (d : Deployment) (Φ : val → IProp GF) :
    iprop(∀ v : deployment.Deployment, deploymentRepr v d -∗ £ 10 -∗ Φ #v) ⊢
      WP (deploymentLit d) @ s; E {{ Φ }} := by
  iintro HΦ
  simp only [deploymentLit]
  wp_pure_lc Hl9
  wp_pures
  -- `Members`
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType deployment.Member.ty))))
    (Val (LiteralValueV _)))
  iapply (wp_sliceLit_exprs (V := deployment.Member) (t := deployment.Member.ty) memberLitE
    (fun m v => iprop(⌜v = m.val⌝)) (fun m Ψ => wp_memberLitE m Ψ) d.members)
  iintro %msl %mvs Hm Hmvs
  ihave %Hmvs := bigSepL2_eq_map Member.val d.members mvs $$ Hmvs
  subst Hmvs
  imod (ownSlice_persist _ _ _) $$ Hm with Hm
  wp_pure_lc Hl5
  wp_pure_lc Hl6
  wp_pure_lc Hl7
  wp_pure_lc Hl10
  wp_pures
  -- `Workloads`
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType deployment.Workload.ty))))
    (Val (LiteralValueV _)))
  iapply (wp_sliceLit_exprs (V := deployment.Workload) (t := deployment.Workload.ty) workloadLitE
    (fun w v => iprop(⌜v = w.val⌝)) (fun w Ψ => wp_workloadLitE w Ψ) d.workloads)
  iintro %wsl %wvs Hw Hwvs
  ihave %Hwvs := bigSepL2_eq_map Workload.val d.workloads wvs $$ Hwvs
  subst Hwvs
  imod (ownSlice_persist _ _ _) $$ Hw with Hw
  wp_pure_lc Hl4
  wp_pure_lc Hl8
  wp_pures
  -- `Nodes`
  wp_bind (App (Val (GoInstruction (CompositeLiteral
    (go.GoType.SliceType (go.GoType.SliceType go.string))))) (Val (LiteralValueV _)))
  iapply (wp_sliceLit_exprs (V := GoSlice) (t := go.GoType.SliceType go.string) nodesLitE
    (fun ns sl => iprop(sl ↦* ns)) (fun ns Ψ => wp_nodesLitE ns Ψ) d.nodes)
  iintro %nsl %ss Hn Hss
  imod (ownSlice_persist _ _ _) $$ Hn with Hn
  imod (bigSepL2_ownSlice_persist d.nodes ss) $$ Hss with Hss
  wp_pure_lc Hl1
  wp_pure_lc Hl2
  wp_pure_lc Hl3
  wp_pures
  -- `Discovery`
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType deployment.Member.ty))))
    (Val (LiteralValueV _)))
  iapply (wp_sliceLit_exprs (V := deployment.Member) (t := deployment.Member.ty) memberLitE
    (fun m v => iprop(⌜v = m.val⌝)) (fun m Ψ => wp_memberLitE m Ψ) d.discovery)
  iintro %dsl %dvs Hd Hdvs
  ihave %Hdvs := bigSepL2_eq_map Member.val d.discovery dvs $$ Hdvs
  subst Hdvs
  imod (ownSlice_persist _ _ _) $$ Hd with Hd
  wp_pures
  ihave Hlc : £ 10 $$ [Hl1 Hl2 Hl3 Hl4 Hl5 Hl6 Hl7 Hl8 Hl9 Hl10]
  · iapply (lc_split (n := 9) (m := 1)).2; iframe Hl10
    iapply (lc_split (n := 8) (m := 1)).2; iframe Hl9
    iapply (lc_split (n := 7) (m := 1)).2; iframe Hl8
    iapply (lc_split (n := 6) (m := 1)).2; iframe Hl7
    iapply (lc_split (n := 5) (m := 1)).2; iframe Hl6
    iapply (lc_split (n := 4) (m := 1)).2; iframe Hl5
    iapply (lc_split (n := 3) (m := 1)).2; iframe Hl4
    iapply (lc_split (n := 2) (m := 1)).2; iframe Hl3
    iapply (lc_split (n := 1) (m := 1)).2; iframe
  iapply HΦ $$ [Hm Hw Hn Hss Hd] Hlc
  iunfold deploymentRepr
  iframe Hm
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  iframe Hw
  iexists ss
  iframe Hn Hss Hd
  ipureintro; rfl

/-- **The deployment's literal evaluates, with six later credits** (P4-21, B4R-10; `wp_deploymentLit_lc10` with four
dropped): `deploymentLit d` evaluates, without panicking, to a Go value holding `d` (`deploymentRepr`, persistent), and
six of its pure steps give a later credit each (P4's generation slot). -/
theorem wp_deploymentLit_lc {s : Stuckness} {E : CoPset} (d : Deployment) (Φ : val → IProp GF) :
    iprop(∀ v : deployment.Deployment, deploymentRepr v d -∗ £ 6 -∗ Φ #v) ⊢
      WP (deploymentLit d) @ s; E {{ Φ }} := by
  iintro HΦ
  iapply wp_deploymentLit_lc10
  iintro %v #Hr Hlc
  icases (lc_split (n := 6) (m := 4)).1 $$ Hlc with ⟨Hlc, -⟩
  iapply HΦ $$ Hr Hlc

/-- **The deployment's literal evaluates**: `deploymentLit d` evaluates, without panicking, to a Go
value holding `d` (`deploymentRepr`, persistent); `wp_deploymentLit_lc` without its credits. -/
theorem wp_deploymentLit {s : Stuckness} {E : CoPset} (d : Deployment) (Φ : val → IProp GF) :
    iprop(∀ v : deployment.Deployment, deploymentRepr v d -∗ Φ #v) ⊢
      WP (deploymentLit d) @ s; E {{ Φ }} := by
  iintro HΦ
  iapply wp_deploymentLit_lc
  iintro %v Hv -
  iapply HΦ $$ Hv

end lit

end etcd_dist
end EtcdGrove

end Perennial
