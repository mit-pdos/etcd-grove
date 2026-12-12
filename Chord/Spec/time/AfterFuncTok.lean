/- Lean-first (no Rocq counterpart).

`time.AfterFunc`'s spec with a thread token for the callback (H1, `notes/hub-requests.md`): as
Perennial's `time.AfterFunc.spec`, but `f()` runs in a goroutine of its own, which gets a fresh
`threadTok` (`wp_fork_tok_body`) and must end with one. What a callback that takes an `RWMutex`'s read
lock through a thread pool needs (`localVnode.stabilize`). Proposed to Perennial
(`notes/perennial-changes.md`).
-/
module

public import Perennial.Proof.time.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- See the file header. -/
abbrev time.AfterFunc.specTok : Prop :=
  ∀ (d : time.Duration) (f : GoFunc),
    {{ (threadTok -∗ WP (App (Val #f) (Val #())) {{ (fun v : val => iprop(⌜v.isPanic = false⌝ ∗ threadTok)) }} : IProp GF) }}
      (App (App (Val (@! time.AfterFunc)) (Val #d)) (Val #f))
    {{ (t : Loc), RET #t; isFuncTimer (GF := GF) t }}

end spec

end Perennial
