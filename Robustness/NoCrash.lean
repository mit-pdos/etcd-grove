/-
**A crash statement implies its no-crash instance** (`RobustWithAssumption.nocrash_of_crashing`): when the machines
`crashing` may crash and restart and `stable` never crash, the executions of the same machines none of which
crashes (`RobustWithAssumption A [] (crashing ++ stable)`) are among those covered, so robustness of the former
gives robustness of the latter. The no-crash executions have no boot programs (`DistCrashNstepsBelowWith A []`):
no crash step can occur in them (`boots[i]?` is `none`), and with boot programs added the same thread steps are
still an execution (`DistCrashNstepsBelowWith.more_boots`). A module of its own so that the statement's importers
do not rebuild.
-/
module

public import Robustness.Statement

@[expose] public section

noncomputable section

namespace Perennial
namespace Robustness

section nocrash
variable [GooseExts] [GooseSemantics] [GoGlobalContext]

/-- Letting more machines crash only adds executions, under an environment assumption and the thread
bound kept (`distCrashNstepsBelow_more_boots`'s analogue for `DistCrashNstepsBelowWith`). -/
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

/-- **The no-crash instance of a crash statement**: robustness of the machines `crashing` (which may crash and
restart) beside `stable` (which never crash) gives robustness of the same machines, in the same order, none of
which crashes. -/
theorem RobustWithAssumption.nocrash_of_crashing [lctx : GoLocalContext] {A : Assumption}
    {crashing stable : List (Expr × state)} {g : GlobalState} {threads bound : Nat}
    (h : RobustWithAssumption A crashing stable g threads bound) :
    RobustWithAssumption A [] (crashing ++ stable) g threads bound := by
  intro hfresh hig hil n κs c hsteps hn
  refine h (by simpa using hfresh) hig (by simpa using hil) n κs c ?_ hn
  have h' := DistCrashNstepsBelowWith.more_boots (crashing.map Prod.fst) hsteps
  simpa using h'

end nocrash

end Robustness
end Perennial
