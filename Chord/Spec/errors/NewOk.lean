/- Lean-first (no Rocq counterpart).

`errors.New(msg)` as an argument `fmt` formats (a library gap: Perennial's `errors.New.spec` does not
say the error's type, which `fmt.argOk` needs; `notes/chord-gochord-notes.md`, §3): a non-nil error
whose `Error()` `fmt` may call. To move to Perennial.
-/
module

public import Perennial.Proof.errors.Base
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
variable [package_sem : errors.Assumptions]

/-- See the file header. -/
abbrev errors.NewOk.spec : Prop :=
  ∀ (msg : GoString),
    {{ (True : IProp GF) }}
      (App (Val (@! errors.New)) (Val #msg))
    {{ (err : GoInterfaceOk), RET #(interface.ok err); fmt.argOk (GF := GF) (.ok err) }}

end spec

end Perennial
