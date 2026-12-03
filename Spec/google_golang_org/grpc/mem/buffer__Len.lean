/-
`mem.(*buffer).Len()` (grpc-mem, 2026-12-03): `len(b.ReadOnlyData())`.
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

/-- `b.Len()` of a pooled buffer. -/
abbrev grpc.mem.buffer__Len.spec : Prop :=
  ∀ (l : Loc) (k : Nat) (bs : List w8),
  {{ grpc.mem.memRootBuf (GF := GF) l k bs }}
    (App (Val (l @!! go.GoType.PointerType google_golang_org.grpc.mem.buffer.ty @!! go!"Len")) (Val #()))
  {{ RET #(W64 bs.length); grpc.mem.memRootBuf l k bs }}

end spec

end EtcdGrove
end Perennial
