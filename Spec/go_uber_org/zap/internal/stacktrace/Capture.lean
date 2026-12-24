/-
`Capture` of zap's `internal/stacktrace` (p2-su-zap, 2026-12-24).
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

/-- `Capture(skip, depth)` returns the calling goroutine's stack (`First`, 0: one frame; `Full`, 1: all). -/
abbrev zap.stacktrace.Capture.spec : Prop :=
  ∀ (skip depth : w64), depth = W64 0 ∨ depth = W64 1 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.internal.stacktrace }}
      (App (App (Val (@! zap.internal.stacktrace.Capture)) (Val #skip)) (Val #depth))
    {{ (st : Loc), RET #st; zap.ownStack st }}

end spec

end EtcdGrove
end Perennial
