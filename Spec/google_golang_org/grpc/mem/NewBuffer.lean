/-
`mem.NewBuffer(data, pool)` (grpc-mem, 2026-12-03).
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

/-- `NewBuffer(d, p)` of an owned `*[]byte` holding `bs` and a pool: a buffer reference holding `bs` with
`memRefMax` credits; the pointer and the slice's array are the buffer's (returned to `p` by the last `Free`,
or kept by a `SliceBuffer` when the capacity is at most 1 KiB). -/
abbrev grpc.mem.NewBuffer.spec : Prop :=
  ∀ (d : Loc) (sl : GoSlice) (bs : List w8) (p : GoInterfaceOk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.mem ∗
      d ↦ sl ∗ sl ↦* bs ∗ ownSliceCap w8 sl (DFrac.own 1) ∗ grpc.mem.isBufferPool p }}
    (App (App (Val (@! google_golang_org.grpc.mem.NewBuffer)) (Val #d)) (Val #(GoInterface.ok p)))
  {{ (b : GoInterfaceOk), RET #(GoInterface.ok b); grpc.mem.memBuf b grpc.mem.memRefMax bs }}

end spec

end EtcdGrove
end Perennial
