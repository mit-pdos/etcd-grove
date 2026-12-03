/-
`mem.BufferSlice.CopyTo()` (grpc-mem stage 2, 2026-12-03; design `mm/MEM-SPECS.md` §5).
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

/-- `s.CopyTo(dst)`: copies the first `m = min(total, len dst)` bytes of the concatenation into `dst`,
returns `m`. -/
abbrev grpc.mem.BufferSlice__CopyTo.spec : Prop :=
  ∀ (s : GoSlice) (k : Nat) (cs : List (List w8)) (dst : GoSlice) (ds : List w8),
  {{ grpc.mem.memSlice (GF := GF) s k cs ∗ dst ↦* ds }}
    (App (Val (s @!! google_golang_org.grpc.mem.BufferSlice.ty @!! go!"CopyTo")) (Val #dst))
  {{ RET #(W64 (min cs.flatten.length ds.length)); grpc.mem.memSlice s k cs ∗
      dst ↦* (cs.flatten.take ds.length ++ ds.drop cs.flatten.length) }}

end spec

end EtcdGrove
end Perennial
