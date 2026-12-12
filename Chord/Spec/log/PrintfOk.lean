/- Lean-first (no Rocq counterpart).

`log.Printf`'s spec for arguments `fmt` can format calling their methods (`fmt.argsOk` at `fmt`'s
method verbs, as `fmt.Errorf.spec` has it at its own): what `localVnode.stabilize` logs (an
error under `%s`). Perennial's `log.Printf.spec` takes the arguments of basic types only
(`fmt.ArgsWf`: Go calls no method of them), since its model does nothing; `argsOk` gives each
method `fmt` calls (`Error()`) a spec, so the call Go makes does not panic. Proposed to Perennial
(`notes/perennial-changes.md`).
-/
module

public import Perennial.Proof.log.Base
public import Perennial.Proof.fmt.Args

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : log.Assumptions]

/-- See the file header. -/
abbrev log.PrintfOk.spec : Prop :=
  ∀ (msg : GoString) (arg : GoSlice) (xs : List GoInterface) (dq : DFrac),
    {{ isPkgInit (PROP := IProp GF) pkg_id.log ∗ arg ↦*{dq} xs ∗ fmt.argsOk fmt.methodVerbs msg xs }}
      (App (App (Val (@! log.Printf)) (Val #msg)) (Val #arg))
    {{ RET #(); arg ↦*{dq} xs }}

end spec

end Perennial
