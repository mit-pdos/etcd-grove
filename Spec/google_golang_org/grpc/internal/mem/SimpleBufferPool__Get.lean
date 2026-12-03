/-
`internal/mem.(*SimpleBufferPool).Get(n)` (grpc-mem, 2026-12-03): a pooled buffer of capacity at
least `n` (cleared when `shouldZero`), or a new one of capacity `n` rounded up to a page.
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

/-- `p.Get(n)`, for `0 ≤ n ≤ 2^63 - 4096` (the page rounding `(n + 4095) &^ 4095` must not wrap): an
owned buffer of length `n`. -/
abbrev grpc.internal.mem.SimpleBufferPool__Get.spec : Prop :=
  ∀ (l : Loc) (n : w64),
  0 ≤ sint.Z n → sint.Z n ≤ grpc.internal.mem.fallbackMax →
  {{ grpc.internal.mem.isSimplePool (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType google_golang_org.grpc.internal.mem.SimpleBufferPool.ty @!! go!"Get")) (Val #n))
  {{ (d : Loc), RET #d; grpc.internal.mem.ownBuf d (sint.nat n) }}

end spec

end EtcdGrove
end Perennial
