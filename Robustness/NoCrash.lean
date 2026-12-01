/-
**The no-crash corollary of a crash statement**: `Robust.nocrash`, a deployment robust when the machines of
`crashing` may crash and restart is robust when none crashes (`Robust [] (crashing ++ stable)`): the executions
without a crash are among those with crashes (`distCrashNstepsBelow_more_boots` at no boot). How a `_nocrash`
statement follows from its crash statement (`notes/k8s-crash-scope.md`, the user's decision 3, 2026-12-01). A
module of its own so that the statement's importers do not rebuild.
-/
module

public import Robustness.Statement

@[expose] public section

noncomputable section

namespace Perennial
namespace Robustness

section facts
variable [GooseExts] [GooseSemantics] [GoGlobalContext]

/-- **A crash statement implies its no-crash form** (see the file header): the machines are the same, in the
same order, with the crashing ones first. -/
theorem Robust.nocrash [GoLocalContext] {crashing stable : List (Expr × state)}
    {g : GlobalState} {threads bound : Nat} (h : Robust crashing stable g threads bound) :
    Robust [] (crashing ++ stable) g threads bound := by
  intro hfresh hig hil n κs c hsteps hn
  refine h (by simpa using hfresh) hig (by simpa using hil) n κs c ?_ hn
  have := distCrashNstepsBelow_more_boots (crashing.map Prod.fst) hsteps
  simpa using this

end facts

end Robustness
end Perennial

end
