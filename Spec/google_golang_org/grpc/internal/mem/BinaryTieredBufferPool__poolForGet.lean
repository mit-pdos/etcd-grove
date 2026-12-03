/-
`internal/mem.(*BinaryTieredBufferPool).poolForGet(n)` (grpc-mem, 2026-12-03): the fallback pool
for `0` and for sizes above the largest tier, else the smallest tier of size at least `n` (the
next-largest exponent map at `bits.Len(n - 1)`).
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

/-- `p.poolForGet(n)`, for `0 ≤ n ≤ fm` (what its fallback pool serves): a pool serving `n`. -/
abbrev grpc.internal.mem.BinaryTieredBufferPool__poolForGet.spec : Prop :=
  ∀ (l : Loc) (fm : Int) (n : w64),
  0 ≤ sint.Z n → sint.Z n ≤ fm →
  {{ grpc.internal.mem.isBinaryTiered (GF := GF) l fm }}
    (App (Val (l @!! go.GoType.PointerType google_golang_org.grpc.internal.mem.BinaryTieredBufferPool.ty @!! go!"poolForGet"))
      (Val #n))
  {{ (p : GoInterfaceOk), RET #(GoInterface.ok p); grpc.internal.mem.isPoolUpTo p (sint.Z n) }}

end spec

end EtcdGrove
end Perennial
