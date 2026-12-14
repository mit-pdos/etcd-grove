/- `clear_props_except? [h₁, …, hₙ]`: `clear_props_except` (`OmegaOnly.lean`) for a tactic block that
runs in several contexts (2026-12-13, a build-speed helper).

`clear_props_except [h₁, …]` fails on a name that is not in the context. A step elaborated in several
contexts (a block repeated by `all_goals`, a macro, the cases of a loop) can need different facts in each,
under different names; `clear_props_except? [h₁, …]` keeps those of the listed names that are in the
context and clears every other propositional hypothesis (but those something left depends on). Clearing
only removes what a proof may use, so the proof found afterwards (`word`, `omega`) is checked as any other.
-/
module

public import Lean
public meta import Lean.Elab.Tactic.ElabTerm

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace ClearPropsLenient

open Lean Elab Tactic Meta

/-- `clear_props_except? [h₁, …, hₙ]`: clear every propositional hypothesis but those of the `hᵢ` that
are in the context (and those something left depends on). -/
syntax (name := clearPropsExceptLenient) "clear_props_except?" " [" ident,* "]" : tactic

@[tactic clearPropsExceptLenient] meta def evalClearPropsExceptLenient : Tactic := fun stx => do
  let g ← getMainGoal
  let g ← g.withContext do
    let lctx ← getLCtx
    let mut keep : Array FVarId := #[]
    for h in stx[2].getSepArgs do
      if let some d := lctx.findFromUserName? h.getId then
        keep := keep.push d.fvarId
    let mut drop : Array FVarId := #[]
    for d in lctx do
      if d.isImplementationDetail || keep.contains d.fvarId then continue
      if ← isProp d.type then drop := drop.push d.fvarId
    g.tryClearMany drop
  replaceMainGoal [g]

end ClearPropsLenient
end EtcdGrove
end Perennial
