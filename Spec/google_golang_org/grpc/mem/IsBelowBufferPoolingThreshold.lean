/-
`mem.IsBelowBufferPoolingThreshold(n)` (grpc-mem, 2026-12-03).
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

/-- `IsBelowBufferPoolingThreshold(n)`: whether `n ≤ 1024` (`internal/mem.BufferPoolingThreshold`, `1 << 10`,
never written: its test hook is never called). -/
abbrev grpc.mem.IsBelowBufferPoolingThreshold.spec : Prop :=
  ∀ (n : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.mem }}
    (App (Val (@! google_golang_org.grpc.mem.IsBelowBufferPoolingThreshold)) (Val #n))
  {{ RET #(decide (sint.Z n ≤ 1024)); True }}

end spec

end EtcdGrove
end Perennial
