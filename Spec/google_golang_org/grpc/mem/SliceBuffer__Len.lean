/-
`mem.SliceBuffer.Len()` (grpc-mem, 2026-12-03): `len(s)`.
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

/-- `s.Len()` of a `SliceBuffer`: its length. -/
abbrev grpc.mem.SliceBuffer__Len.spec : Prop :=
  ∀ (sl : GoSlice),
  {{ (True : IProp GF) }}
    (App (Val (sl @!! google_golang_org.grpc.mem.SliceBuffer.ty @!! go!"Len")) (Val #()))
  {{ RET #sl.len; True }}

end spec

end EtcdGrove
end Perennial
