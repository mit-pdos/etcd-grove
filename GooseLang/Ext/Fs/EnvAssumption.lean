/-
Lean-first (no Rocq counterpart).

# The Linux file extension's environment assumptions, on each step [Trusted definition!]

`Fs.EnvAssumption SQ Q` is the environment assumption (`Robustness/Statement.lean`, section
"Environment assumptions") that a theorem over the Linux file extension's own semantics
(`Fs.fs_semantics`, `GooseLang/Ext/Fs/Impl.lean`) states of the executions it covers, as its step part and its crash part:
every step of a file operation satisfies `SQ` (an assumption on the extension's steps,
`GooseLang/Ext/Fs/Assumptions.lean`: `NoIoErr`, `NoMapLockErr`, ...), read on the file extension's state
before and after the step, and every crash satisfies `Q`, read on the file extension's state before
and after the crash. The conditions are today's (`fsSemWithS SQ Q`, the semantics they restrict, is a
proof device: a covered execution is one of its executions, `Robustness/Transfer.lean`; so is
`fsSemStall SQ Q`, the same with a step of a call to itself where `SQ` leaves it none,
`GooseLang/Ext/Fs/Stall.lean`).
-/
module

public import Robustness.Statement
public import GooseLang.Ext.Fs.Assumptions

@[expose] public section

noncomputable section

namespace Perennial
namespace Fs

open Robustness

section fs
variable [GooseExts] [GooseSemantics] [GoGlobalContext]

/-- **The file extension's step assumption read on extension steps**: every step of an operation `op`
of the file extension (`Fs.fsExt`) on `v` satisfies `SQ op v st e' st'`, from the file extension's state
`st` to `st'` with the result `e'` (`Robustness.ExtStepAssumption`: under every reading of a thread step
as an extension step; a thread step that changes nothing satisfies it). -/
def extReading [ElemExt Fs.fsExt] (SQ : Fs.StepAssumption) : DistCfg → DistCfg → Prop :=
  Robustness.ExtStepAssumption (fun ext op v σ e' σ' => ext = Fs.fsExt.name →
    SQ op v (extLocal Fs.fsExt σ.world) e' (extLocal Fs.fsExt σ'.world))

/-- **The Linux file extension's environment assumptions**: its step part, every step of a file
operation satisfies `SQ` (`extReading SQ`), and its crash part, every crash of a machine satisfies
`Q st st'`, from the file extension's state `st` before the crash to `st'` after it. -/
def EnvAssumption [ElemExt Fs.fsExt] (SQ : Fs.StepAssumption) (Q : Fs.OsState → Fs.OsState → Prop) :
    Robustness.Assumption :=
  ⟨extReading SQ, fun σ σ' => Q (extLocal Fs.fsExt σ.world) (extLocal Fs.fsExt σ'.world)⟩

end fs

end Fs
end Perennial

end
