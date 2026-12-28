/-
Spec of `context.AfterFunc`. Lean-first; #102 item 6, 2026-12-27.
-/
module

public import Proof.context.AfterFuncDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode _root_.Perennial.context

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

/-- **`AfterFunc(ctx, f)`**, for any context: `f()` runs in a goroutine of its own, at most once, after `ctx` is done or
never. The stop function may be called any number of times, by anyone; whether it stopped `f` (its result) is not
said. -/
abbrev context.AfterFunc.spec : Prop :=
  ∀ (parent : GoInterfaceOk) (s : ContextDesc (IProp GF)) (f : GoFunc),
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isContext parent s ∗ context.afterRun f }}
      (App (App (Val (@! context.AfterFunc)) (Val #(interface.ok parent))) (Val #f))
    {{ (stop : GoFunc), RET #stop;
        □ (∀ Φ : val → IProp GF, ▷ (∀ b : Bool, Φ #b) -∗ WP (App (Val #stop) (Val #())) {{ Φ }}) }}

end spec

end EtcdGrove
end Perennial
