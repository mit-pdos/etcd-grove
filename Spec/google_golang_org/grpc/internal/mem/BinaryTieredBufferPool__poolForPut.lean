/-
`internal/mem.(*BinaryTieredBufferPool).poolForPut(c)` (grpc-mem, 2026-12-03): the pool a buffer of
capacity `c` goes back to: none (`NopBufferPool`) for `0` and below the smallest tier, the fallback
above the largest, else the largest tier of size at most `c`.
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

/-- `p.poolForPut(c)`, for `c ≥ 0`: a pool (whose `Put` takes any owned buffer; what it serves `Get` is
irrelevant). -/
abbrev grpc.internal.mem.BinaryTieredBufferPool__poolForPut.spec : Prop :=
  ∀ (l : Loc) (fm : Int) (c : w64),
  0 ≤ sint.Z c →
  {{ grpc.internal.mem.isBinaryTiered (GF := GF) l fm }}
    (App (Val (l @!! go.GoType.PointerType google_golang_org.grpc.internal.mem.BinaryTieredBufferPool.ty @!! go!"poolForPut"))
      (Val #c))
  {{ (p : GoInterfaceOk), RET #(GoInterface.ok p); ∃ m, grpc.internal.mem.isPoolUpTo p m }}

end spec

end EtcdGrove
end Perennial
