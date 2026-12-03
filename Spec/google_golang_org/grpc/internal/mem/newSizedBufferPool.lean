/-
`internal/mem.newSizedBufferPool(size, zero)` (grpc-mem, 2026-11-26; its pool's contract 2026-12-03): a
struct literal, allocated.
-/
module

public import Proof.google_golang_org.grpc.internal.mem.PoolDefs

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

/-- `newSizedBufferPool(size, zero)` returns a new `*sizedBufferPool` of size `size` (strengthened
2026-12-03 from `True`: `notes/specs-only/ledger.md`): its fields read-only and its `sync.Pool` empty,
of `New` `nil`. -/
abbrev grpc.internal.mem.newSizedBufferPool.spec : Prop :=
  ∀ (size : w64) (zero : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync }}
    (App (App (Val (@! google_golang_org.grpc.internal.mem.newSizedBufferPool)) (Val #size)) (Val #zero))
  {{ (l : Loc), RET #l; grpc.internal.mem.isSizedPool l size }}

end spec

end EtcdGrove
end Perennial
