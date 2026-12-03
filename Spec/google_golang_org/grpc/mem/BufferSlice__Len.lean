/-
`mem.BufferSlice.Len()` (grpc-mem stage 2, 2026-12-03; design `mm/MEM-SPECS.md` §5).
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

/-- `s.Len()`: the total length (Go's wrapping `int` sum, so exact below `2^63`). -/
abbrev grpc.mem.BufferSlice__Len.spec : Prop :=
  ∀ (s : GoSlice) (k : Nat) (cs : List (List w8)),
  {{ grpc.mem.memSlice (GF := GF) s k cs }}
    (App (Val (s @!! google_golang_org.grpc.mem.BufferSlice.ty @!! go!"Len")) (Val #()))
  {{ RET #(W64 cs.flatten.length); grpc.mem.memSlice s k cs }}

end spec

end EtcdGrove
end Perennial
