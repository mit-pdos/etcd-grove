/-
The vocabulary of zap's text buffers (`buffer/buffer.go`, `buffer/pool.go`; p2-su-zap, 2026-12-24).
-/
module

public import GeneratedProof.go_uber_org.zap.buffer
public import Spec.go_uber_org.zap.internal.pool.Defs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_uber_org

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- An element of a buffer pool (exclusive): a buffer with its bytes and their capacity. Its `pool` field is some
value: `Pool.Get` sets it. -/
def zap.buffer.pooledBuffer (b : Loc) : IProp GF :=
  iprop(∃ (v : zap.buffer.Buffer) (bs : List w8), b ↦ v ∗ v.bs' ↦* bs ∗ ownSliceCap w8 v.bs' (DFrac.own 1))

/-- A `buffer.Pool` (persistent): what `NewPool` returns. -/
def zap.buffer.isBufferPool (p : zap.buffer.Pool) : IProp GF :=
  zap.internal.pool.isPool (V := Loc) (go.GoType.PointerType zap.buffer.Buffer.ty) p.p' zap.buffer.pooledBuffer

instance zap.buffer.isBufferPool_persistent (p : zap.buffer.Pool) :
    Persistent (zap.buffer.isBufferPool (GF := GF) p) := by
  unfold zap.buffer.isBufferPool; infer_instance

/-- **A text buffer** a pool gave (exclusive), its contents arbitrary; `Free` returns it to its pool. -/
def zap.ownBuffer (b : Loc) : IProp GF :=
  iprop(∃ (v : zap.buffer.Buffer) (bs : List w8), b ↦ v ∗ v.bs' ↦* bs ∗ ownSliceCap w8 v.bs' (DFrac.own 1) ∗
    zap.buffer.isBufferPool v.pool')

end defs

end EtcdGrove
end Perennial
