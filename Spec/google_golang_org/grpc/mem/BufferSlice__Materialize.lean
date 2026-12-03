/-
`mem.BufferSlice.Materialize()` (grpc-mem stage 2, 2026-12-03; design `mm/MEM-SPECS.md` §5).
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

/-- `s.Materialize()`: a fresh slice of the concatenation (`nil` when it is empty). -/
abbrev grpc.mem.BufferSlice__Materialize.spec : Prop :=
  ∀ (s : GoSlice) (k : Nat) (cs : List (List w8)),
  cs.flatten.length < 2 ^ 63 →
  {{ grpc.mem.memSlice (GF := GF) s k cs }}
    (App (Val (s @!! google_golang_org.grpc.mem.BufferSlice.ty @!! go!"Materialize")) (Val #()))
  {{ (out : GoSlice), RET #out; grpc.mem.memSlice s k cs ∗
      out ↦* cs.flatten ∗ ownSliceCap w8 out (DFrac.own 1) }}

end spec

end EtcdGrove
end Perennial
