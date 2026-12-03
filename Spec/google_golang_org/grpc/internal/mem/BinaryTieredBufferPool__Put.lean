/-
`internal/mem.(*BinaryTieredBufferPool).Put(buf)` (grpc-mem, 2026-12-03): `poolForPut(cap(*buf)).Put(buf)`.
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

/-- `p.Put(d)` of any owned buffer. -/
abbrev grpc.internal.mem.BinaryTieredBufferPool__Put.spec : Prop :=
  ∀ (l : Loc) (fm : Int) (d : Loc) (k : Nat),
  {{ grpc.internal.mem.isBinaryTiered (GF := GF) l fm ∗
      grpc.internal.mem.ownBuf d k }}
    (App (Val (l @!! go.GoType.PointerType google_golang_org.grpc.internal.mem.BinaryTieredBufferPool.ty @!! go!"Put")) (Val #d))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
