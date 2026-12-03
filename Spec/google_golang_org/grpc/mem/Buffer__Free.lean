/-
`mem.Buffer.Free()` at any receiver `memBuf` holds (grpc-mem, 2026-12-03).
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

/-- `b.Free()`: releases the reference (the last one returns the bytes to the pool). -/
abbrev grpc.mem.Buffer__Free.spec : Prop :=
  ∀ (b : GoInterfaceOk) (k : Nat) (bs : List w8),
  {{ grpc.mem.memBuf (GF := GF) b k bs }}
    (App (Val #(methods b.ty go!"Free" b.v)) (Val #()))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
