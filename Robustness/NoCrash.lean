/-
Lean-first (no Rocq counterpart).

# A crash statement implies the statement with no machine crashing

`RobustWithAssumption A crashing stable …` covers the executions in which the machines of `crashing` may
crash (each crash a `DistCrashNstepsBelowWith.crash` step, which needs the machine's boot program,
`boots[i]? = some e`); with no boot program, `RobustWithAssumption A [] (crashing ++ stable) …`, no
machine crashes. The executions of the latter are executions of the former (the same initial
configuration, `distInit`, the same thread steps, the same assumption on them, and no crash step), so
the crash statement implies it: `RobustWithAssumption.of_all_stable`, the converse of
`Robust.of_all_crashing` (which lets fewer machines crash).

Untrusted: a proof device. Nothing here is part of a statement.
-/
module

public import Robustness.Statement

@[expose] public section

noncomputable section

namespace Perennial
namespace Robustness

open Iris.ProgramLogic

section nocrash
variable [GooseExts] [GooseSemantics] [GoGlobalContext]

/-- Letting more machines crash only adds covered executions (the assumption and the thread bound
kept). -/
theorem DistCrashNstepsBelowWith.more_boots {A : Assumption} {boots : List Expr} (rest : List Expr)
    {T n : Nat} {c c' : DistCfg} {κs : List Observation}
    (h : DistCrashNstepsBelowWith A boots T n c κs c') :
    DistCrashNstepsBelowWith A (boots ++ rest) T n c κs c' := by
  induction h with
  | refl c hc => exact .refl c hc
  | step hc hs ha _ ih => exact .step hc hs ha ih
  | crash hc hi hb hCr ha _ ih =>
    refine .crash hc hi ?_ hCr ha ih
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1]
    exact hb

/-- **Machines that may crash, in executions where none does**: a statement in which the machines of
`crashing` may crash gives the statement in which no machine crashes, over the same machines in the
same order. -/
theorem RobustWithAssumption.of_all_stable [lctx : GoLocalContext] {A : Assumption}
    {crashing stable : List (Expr × state)} {g : GlobalState} {threads bound : Nat}
    (h : RobustWithAssumption A crashing stable g threads bound) :
    RobustWithAssumption A [] (crashing ++ stable) g threads bound := by
  intro hf hig hil n κs c hs hn
  refine h (by simpa using hf) hig (by simpa using hil) n κs c ?_ hn
  have hs' := hs.more_boots (crashing.map Prod.fst)
  simpa using hs'

end nocrash

end Robustness
end Perennial

end
