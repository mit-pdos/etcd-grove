/-
`(*Formatter).FormatFrame` of zap's `internal/stacktrace` (p2-su-zap, 2026-12-24).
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

/-- `sf.FormatFrame(fr)` writes the frame to the formatter's buffer. -/
abbrev zap.stacktrace.Formatter.FormatFrame.spec : Prop :=
  ∀ (sf b : Loc) (ne : Bool) (fr : runtime.Frame),
    {{ isPkgInit (PROP := IProp GF) pkg_id.strconv ∗ sf ↦ (zap.internal.stacktrace.Formatter.mk b ne) ∗ zap.ownBuffer (GF := GF) b }}
    (App (Val (sf @!! go.GoType.PointerType zap.internal.stacktrace.Formatter.ty @!! go!"FormatFrame")) (Val #fr))
    {{ RET #(); (∃ ne', sf ↦ (zap.internal.stacktrace.Formatter.mk b ne')) ∗ zap.ownBuffer b }}

end spec

end EtcdGrove
end Perennial
