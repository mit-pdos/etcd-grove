/-
`mem.Buffer.Len()` at any receiver `memBuf` holds (grpc-mem, 2026-12-03).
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

/-- `b.Len()`. -/
abbrev grpc.mem.Buffer__Len.spec : Prop :=
  ∀ (b : GoInterfaceOk) (k : Nat) (bs : List w8),
  {{ grpc.mem.memBuf (GF := GF) b k bs }}
    (App (Val #(methods b.ty go!"Len" b.v)) (Val #()))
  {{ RET #(W64 bs.length); grpc.mem.memBuf b k bs }}

end spec

end EtcdGrove
end Perennial
