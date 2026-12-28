/-
`(*realClock).Sleep(d)` (`clockwork.go`: `time.Sleep(d)`). Lean-first.
-/
module

public import Proof.github_com.jonboulle.clockwork.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `rc.Sleep(d)` returns (Perennial's `time.Sleep`: the model ignores the delay). -/
abbrev clockwork.realClock.Sleep.spec : Prop :=
  ∀ (rc : Loc) (d : time.Duration),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.jonboulle.clockwork }}
      (App (Val (rc @!! go.GoType.PointerType github_com.jonboulle.clockwork.realClock.ty @!! go!"Sleep"))
        (Val #d))
    {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
