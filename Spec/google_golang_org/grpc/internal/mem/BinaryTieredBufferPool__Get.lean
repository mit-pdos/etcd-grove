/-
`internal/mem.(*BinaryTieredBufferPool).Get(n)` (grpc-mem, 2026-12-03): `poolForGet(n).Get(n)`.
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

/-- `p.Get(n)`, for `0 ≤ n ≤ fm` (what its fallback pool serves): an owned buffer of length `n`. -/
abbrev grpc.internal.mem.BinaryTieredBufferPool__Get.spec : Prop :=
  ∀ (l : Loc) (fm : Int) (n : w64),
  0 ≤ sint.Z n → sint.Z n ≤ fm →
  {{ grpc.internal.mem.isBinaryTiered (GF := GF) l fm }}
    (App (Val (l @!! go.GoType.PointerType google_golang_org.grpc.internal.mem.BinaryTieredBufferPool.ty @!! go!"Get")) (Val #n))
  {{ (d : Loc), RET #d; grpc.internal.mem.ownBuf d (sint.nat n) }}

end spec

end EtcdGrove
end Perennial
