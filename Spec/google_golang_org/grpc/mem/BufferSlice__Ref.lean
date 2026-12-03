/-
`mem.BufferSlice.Ref()` (grpc-mem stage 2, 2026-12-03; design `mm/MEM-SPECS.md` §5).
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

/-- `s.Ref()`: one credit of each buffer buys a second reference to each. -/
abbrev grpc.mem.BufferSlice__Ref.spec : Prop :=
  ∀ (s : GoSlice) (k1 k2 : Nat) (cs : List (List w8)),
  {{ grpc.mem.memSlice (GF := GF) s (k1 + k2 + 1) cs }}
    (App (Val (s @!! google_golang_org.grpc.mem.BufferSlice.ty @!! go!"Ref")) (Val #()))
  {{ RET #(); grpc.mem.memSlice s k1 cs ∗ grpc.mem.memSlice s k2 cs }}

end spec

end EtcdGrove
end Perennial
