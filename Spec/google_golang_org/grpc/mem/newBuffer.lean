/-
`mem.newBuffer()` (grpc-mem, 2026-12-03): `bufferObjectPool.Get().(*buffer)`.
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

/-- `newBuffer()`: an owned `*buffer` (from `bufferObjectPool`, or new). -/
abbrev grpc.mem.newBuffer.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.mem }}
    (App (Val (@! google_golang_org.grpc.mem.newBuffer)) (Val #()))
  {{ (l : Loc), RET #l; ∃ v : google_golang_org.grpc.mem.buffer, l ↦ v }}

end spec

end EtcdGrove
end Perennial
