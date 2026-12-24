/-
`zap.Stack`: proved over zap's code since 2026-12-24 (until then the trust boundary). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_uber_org.zap.zapcore.CoreOk
public import Proof.go_uber_org.zap.PkgInit
public import GeneratedProof.go_uber_org.zap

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

/-- `zap.Stack(key)` returns a string field (the current stack trace, not said). -/
abbrev zap.Stack.spec : Prop :=
  ∀ (k : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap }}
    (App (Val (@! zap.Stack)) (Val #k))
  {{ (f : zap.zapcore.Field), RET #f; ⌜zapcore.plainField f⌝ }}

end spec

end EtcdGrove
end Perennial
