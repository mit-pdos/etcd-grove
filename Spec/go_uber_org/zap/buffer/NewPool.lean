/-
`NewPool` of zap's `buffer` (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.buffer.Defs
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
variable [package_sem : go_uber_org.zap.buffer.Assumptions]

/-- `NewPool()` returns a pool of buffers. -/
abbrev zap.buffer.NewPool.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.internal.pool }}
    (App (Val (@! zap.buffer.NewPool)) (Val #()))
  {{ (p : zap.buffer.Pool), RET #p; zap.buffer.isBufferPool p }}

end spec

end EtcdGrove
end Perennial
