/-
`mem.SliceBuffer.ReadOnlyData()` (grpc-mem, 2026-12-03): the slice itself.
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

/-- `s.ReadOnlyData()` of a `SliceBuffer`: `s`. -/
abbrev grpc.mem.SliceBuffer__ReadOnlyData.spec : Prop :=
  ∀ (sl : GoSlice),
  {{ (True : IProp GF) }}
    (App (Val (sl @!! google_golang_org.grpc.mem.SliceBuffer.ty @!! go!"ReadOnlyData")) (Val #()))
  {{ RET #sl; True }}

end spec

end EtcdGrove
end Perennial
