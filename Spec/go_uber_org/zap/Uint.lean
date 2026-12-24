/-
`zap.Uint`: proved over zap's code since 2026-11-20 (until then the trust boundary; unit P3a: the retry
interceptor logs its attempt number).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import GeneratedProof.go_uber_org.zap
public import Spec.go_uber_org.zap.zapcore.CoreOk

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

/-- `zap.Uint(...)` returns some field. -/
abbrev zap.Uint.spec : Prop :=
  ∀ (k : GoString) (v : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap }}
    (App (App (Val (@! zap.Uint)) (Val #k)) (Val #v))
  {{ (f : zap.zapcore.Field), RET #f; ⌜zapcore.plainField f⌝ }}

end spec

end EtcdGrove
end Perennial
