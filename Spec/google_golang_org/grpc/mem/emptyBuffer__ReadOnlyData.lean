/-
`mem.emptyBuffer.ReadOnlyData()` (grpc-mem, 2026-12-03): `nil`.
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

/-- `emptyBuffer{}.ReadOnlyData()`: `nil`. -/
abbrev grpc.mem.emptyBuffer__ReadOnlyData.spec : Prop :=
  ∀ (v : google_golang_org.grpc.mem.emptyBuffer),
  {{ (True : IProp GF) }}
    (App (Val (v @!! google_golang_org.grpc.mem.emptyBuffer.ty @!! go!"ReadOnlyData")) (Val #()))
  {{ RET #slice.nil; True }}

end spec

end EtcdGrove
end Perennial
