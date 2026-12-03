/-
`mem.(*buffer).Free()` (grpc-mem, 2026-12-03): `refs.Add(-1)`; the last reference returns the
bytes to the pool and the object to `bufferObjectPool`.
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

/-- `b.Free()` of a pooled buffer: releases the reference. -/
abbrev grpc.mem.buffer__Free.spec : Prop :=
  ∀ (l : Loc) (k : Nat) (bs : List w8),
  {{ grpc.mem.memRootBuf (GF := GF) l k bs }}
    (App (Val (l @!! go.GoType.PointerType google_golang_org.grpc.mem.buffer.ty @!! go!"Free")) (Val #()))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
