/-
`internal/mem.NopBufferPool.Put(buf)` (grpc-mem, 2026-12-03): does nothing.
-/
module

public import Proof.google_golang_org.grpc.internal.mem.PoolDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `NopBufferPool{}.Put(d)`: nothing. -/
abbrev grpc.internal.mem.NopBufferPool__Put.spec : Prop :=
  ∀ (v : google_golang_org.grpc.internal.mem.NopBufferPool) (d : Loc),
  {{ (True : IProp GF) }}
    (App (Val (v @!! google_golang_org.grpc.internal.mem.NopBufferPool.ty @!! go!"Put")) (Val #d))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
