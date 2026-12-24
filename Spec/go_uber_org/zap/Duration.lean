/-
`zap.Duration`: proved over zap's code since 2026-11-20 (until then the trust boundary). Lean-first (no Rocq counterpart).
-/
module

public import GeneratedProof.go_uber_org.zap
public import Spec.go_uber_org.zap.zapcore.CoreOk
public import Perennial.Proof.time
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

/-- `zap.Duration(...)` returns some field. -/
abbrev zap.Duration.spec : Prop :=
  ∀ (k : GoString) (v : time.Duration),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap }}
    (App (App (Val (@! zap.Duration)) (Val #k)) (Val #v))
  {{ (f : zap.zapcore.Field), RET #f; ⌜zapcore.plainField f⌝ }}

end spec

end EtcdGrove
end Perennial
