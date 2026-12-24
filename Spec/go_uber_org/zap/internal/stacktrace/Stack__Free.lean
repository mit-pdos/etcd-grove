/-
`(*Stack).Free` of zap's `internal/stacktrace` (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.internal.stacktrace.Defs
public import Proof.go_uber_org.zap.PkgInit

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_uber_org

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.internal.stacktrace.Assumptions]

/-- `st.Free()` returns the stack to its pool. -/
abbrev zap.stacktrace.Stack.Free.spec : Prop :=
  ∀ (st : Loc),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.internal.stacktrace ∗ zap.ownStack st }}
    (App (Val (st @!! go.GoType.PointerType zap.internal.stacktrace.Stack.ty @!! go!"Free")) (Val #()))
    {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
