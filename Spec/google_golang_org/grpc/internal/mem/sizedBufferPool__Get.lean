/-
`internal/mem.(*sizedBufferPool).Get(n)` (grpc-mem, 2026-12-03): a buffer of length `n` from the
pool (cleared when `shouldZero`), or a new one of capacity the pool's size.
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

/-- `p.Get(n)`, for `0 ≤ n ≤` the pool's size: an owned buffer of length `n`. -/
abbrev grpc.internal.mem.sizedBufferPool__Get.spec : Prop :=
  ∀ (l : Loc) (size n : w64),
  0 ≤ sint.Z n → sint.Z n ≤ sint.Z size →
  {{ grpc.internal.mem.isSizedPool (GF := GF) l size }}
    (App (Val (l @!! go.GoType.PointerType google_golang_org.grpc.internal.mem.sizedBufferPool.ty @!! go!"Get")) (Val #n))
  {{ (d : Loc), RET #d; grpc.internal.mem.ownBuf d (sint.nat n) }}

end spec

end EtcdGrove
end Perennial
