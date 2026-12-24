/-
`Pool.put` of zap's `buffer` (p2-su-zap, 2026-12-24).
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

/-- `p.put(b)` gives a buffer to the pool. -/
abbrev zap.buffer.Pool.put.spec : Prop :=
  ∀ (p : zap.buffer.Pool) (b : Loc),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.internal.pool ∗ zap.buffer.isBufferPool p ∗ zap.buffer.pooledBuffer b }}
      (App (Val (p @!! zap.buffer.Pool.ty @!! go!"put")) (Val #b))
    {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
