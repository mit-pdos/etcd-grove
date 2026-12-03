/-
`mem.(*buffer).Ref()` (grpc-mem, 2026-12-03): `refs.Add(1)`, panicking at `≤ 1`.
-/
module

public import Proof.google_golang_org.grpc.mem.BufDefs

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

/-- `b.Ref()` of a pooled buffer: one credit buys a second reference (the counter does not wrap). -/
abbrev grpc.mem.buffer__Ref.spec : Prop :=
  ∀ (l : Loc) (k1 k2 : Nat) (bs : List w8),
  {{ grpc.mem.memRootBuf (GF := GF) l (k1 + k2 + 1) bs }}
    (App (Val (l @!! go.GoType.PointerType google_golang_org.grpc.mem.buffer.ty @!! go!"Ref")) (Val #()))
  {{ RET #(); grpc.mem.memRootBuf l k1 bs ∗ grpc.mem.memRootBuf l k2 bs }}

end spec

end EtcdGrove
end Perennial
