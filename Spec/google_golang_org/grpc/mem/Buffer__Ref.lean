/-
`mem.Buffer.Ref()` at any receiver `memBuf` holds (grpc-mem, 2026-12-03).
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

/-- `b.Ref()`: one credit buys a second reference. -/
abbrev grpc.mem.Buffer__Ref.spec : Prop :=
  ∀ (b : GoInterfaceOk) (k1 k2 : Nat) (bs : List w8),
  {{ grpc.mem.memBuf (GF := GF) b (k1 + k2 + 1) bs }}
    (App (Val #(methods b.ty go!"Ref" b.v)) (Val #()))
  {{ RET #(); grpc.mem.memBuf b k1 bs ∗ grpc.mem.memBuf b k2 bs }}

end spec

end EtcdGrove
end Perennial
