/-
`mem.Buffer.ReadOnlyData()` at any receiver `memBuf` holds (grpc-mem, 2026-12-03): each concrete
method's spec (`SliceBuffer__ReadOnlyData`, `emptyBuffer__ReadOnlyData`, `buffer__ReadOnlyData`) at its receiver.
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

/-- `b.ReadOnlyData()`: the bytes, at some fraction, until given back. -/
abbrev grpc.mem.Buffer__ReadOnlyData.spec : Prop :=
  ∀ (b : GoInterfaceOk) (k : Nat) (bs : List w8),
  {{ grpc.mem.memBuf (GF := GF) b k bs }}
    (App (Val #(methods b.ty go!"ReadOnlyData" b.v)) (Val #()))
  {{ (sl : GoSlice), RET #sl; ∃ dq : DFrac, sl ↦*{dq} bs ∗ (sl ↦*{dq} bs -∗ grpc.mem.memBuf b k bs) }}

end spec

end EtcdGrove
end Perennial
