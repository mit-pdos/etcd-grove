/-
`mem.emptyBuffer.Len()` (grpc-mem, 2026-12-03): `0`.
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

/-- `emptyBuffer{}.Len()`: `0`. -/
abbrev grpc.mem.emptyBuffer__Len.spec : Prop :=
  ∀ (v : google_golang_org.grpc.mem.emptyBuffer),
  {{ (True : IProp GF) }}
    (App (Val (v @!! google_golang_org.grpc.mem.emptyBuffer.ty @!! go!"Len")) (Val #()))
  {{ RET #(W64 0); True }}

end spec

end EtcdGrove
end Perennial
