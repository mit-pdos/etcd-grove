/-
`stacktrace.Take` (p2-su-zapfatal, 2026-12-24; for `zap.Stack`). Lean-first.
-/
module

public import Spec.go_uber_org.zap.internal.stacktrace.Defs
public import Proof.go_uber_org.zap.PkgInit

@[expose] public section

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

/-- `Take(skip)` returns the calling goroutine's stack trace as a string, not said. -/
abbrev zap.stacktrace.Take.spec : Prop :=
  ∀ (skip : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.internal.stacktrace }}
      (App (Val (@! zap.internal.stacktrace.Take)) (Val #skip))
    {{ (s : GoString), RET #s; True }}

end spec

end EtcdGrove
end Perennial
