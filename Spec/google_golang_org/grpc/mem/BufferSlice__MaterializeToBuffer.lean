/-
`mem.BufferSlice.MaterializeToBuffer()` (grpc-mem stage 2, 2026-12-03; design `mm/MEM-SPECS.md` §5).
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

/-- `s.MaterializeToBuffer(p)`: one buffer reference holding the concatenation. With one buffer, it is
that buffer, `Ref`'d (one credit); otherwise the empty buffer, or a fresh one from `p`. -/
abbrev grpc.mem.BufferSlice__MaterializeToBuffer.spec : Prop :=
  ∀ (s : GoSlice) (k1 k2 : Nat) (cs : List (List w8)) (p : GoInterfaceOk),
  k2 ≤ grpc.mem.memRefMax → cs.flatten.length ≤ 2 ^ 63 - 4096 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.mem ∗
      grpc.mem.memSlice s (k1 + k2 + 1) cs ∗ grpc.mem.isBufferPool p }}
    (App (Val (s @!! google_golang_org.grpc.mem.BufferSlice.ty @!! go!"MaterializeToBuffer"))
      (Val #(GoInterface.ok p)))
  {{ (r : GoInterfaceOk), RET #(GoInterface.ok r);
      grpc.mem.memSlice s k1 cs ∗ grpc.mem.memBuf r k2 cs.flatten }}

end spec

end EtcdGrove
end Perennial
