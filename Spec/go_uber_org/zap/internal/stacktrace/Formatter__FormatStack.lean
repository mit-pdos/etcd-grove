/-
`(*Formatter).FormatStack` of zap's `internal/stacktrace` (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.internal.stacktrace.Defs
public import Proof.go_uber_org.zap.PkgInit
public import Spec.go_uber_org.zap.buffer.Defs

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

/-- `sf.FormatStack(st)` writes the stack's remaining frames to the formatter's buffer. -/
abbrev zap.stacktrace.Formatter.FormatStack.spec : Prop :=
  ∀ (sf b st : Loc) (ne : Bool),
    {{ isPkgInit (PROP := IProp GF) pkg_id.strconv ∗ sf ↦ (zap.internal.stacktrace.Formatter.mk b ne) ∗ zap.ownBuffer (GF := GF) b ∗ zap.ownStack st }}
    (App (Val (sf @!! go.GoType.PointerType zap.internal.stacktrace.Formatter.ty @!! go!"FormatStack")) (Val #st))
    {{ RET #(); (∃ ne', sf ↦ (zap.internal.stacktrace.Formatter.mk b ne')) ∗ zap.ownBuffer b ∗ zap.ownStack st }}

end spec

end EtcdGrove
end Perennial
