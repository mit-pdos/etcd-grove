/-
`internal/mem.NopBufferPool.Get(n)` (grpc-mem, 2026-12-03): a new buffer, `make([]byte, n)`.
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

/-- `NopBufferPool{}.Get(n)`, for `n ≥ 0`: a new owned buffer of length `n`. -/
abbrev grpc.internal.mem.NopBufferPool__Get.spec : Prop :=
  ∀ (v : google_golang_org.grpc.internal.mem.NopBufferPool) (n : w64),
  0 ≤ sint.Z n →
  {{ (True : IProp GF) }}
    (App (Val (v @!! google_golang_org.grpc.internal.mem.NopBufferPool.ty @!! go!"Get")) (Val #n))
  {{ (d : Loc), RET #d; grpc.internal.mem.ownBuf d (sint.nat n) }}

end spec

end EtcdGrove
end Perennial
