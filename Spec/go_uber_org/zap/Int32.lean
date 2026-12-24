/-
`zap.Int32`: proved over zap's code since 2026-11-20 (until then the trust boundary). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import GeneratedProof.go_uber_org.zap
public import Spec.go_uber_org.zap.zapcore.CoreOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_uber_org

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `zap.Int32(...)` returns some field. -/
abbrev zap.Int32.spec : Prop :=
  ∀ (k : GoString) (v : w32),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap }}
    (App (App (Val (@! zap.Int32)) (Val #k)) (Val #v))
  {{ (f : zap.zapcore.Field), RET #f; ⌜zapcore.plainField f⌝ }}

end spec

end EtcdGrove
end Perennial
