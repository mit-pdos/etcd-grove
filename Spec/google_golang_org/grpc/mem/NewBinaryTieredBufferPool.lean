/-
`mem.NewBinaryTieredBufferPool(exps...)` (grpc-mem, 2026-11-26): `internal/mem`'s, as a `BufferPool`;
what `mem`'s `init` calls for its default pool.
-/
module

public import GeneratedProof.google_golang_org.grpc.mem
public import Spec.google_golang_org.grpc.internal.mem.SimpleBufferPool__Get
public import Proof.go_etcd_io.etcd.cache.v3.Base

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

/-- `NewBinaryTieredBufferPool(exps...)` of exponents at most `62` returns a new
`*internal/mem.BinaryTieredBufferPool`, as a `BufferPool`, and no error: a pool serving sizes up to `fm`
(strengthened 2026-12-03 from `True`, `notes/specs-only/ledger.md`), for `fm = fallbackMax` (a
`grpc.mem.isBufferPool`) once `internal/mem.SimpleBufferPool.Get`, its fallback's, is proved (stuck today
in Perennial's semantics, `notes/perennial-changes.md`), and for `fm = -1` (`Put` only) until then. -/
abbrev grpc.mem.NewBinaryTieredBufferPool.spec : Prop :=
  ∀ (s : GoSlice) (xs : List w8) (fm : Int),
  (∀ x ∈ xs, uint.Z x ≤ 62) → xs.length ≤ 2 ^ 62 →
  (fm ≤ -1 ∨ (fm ≤ grpc.internal.mem.fallbackMax ∧
    grpc.internal.mem.SimpleBufferPool__Get.spec (GF := GF) (hG := hG))) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.mem ∗ s ↦* xs }}
    (App (Val (@! google_golang_org.grpc.mem.NewBinaryTieredBufferPool)) (Val #s))
  {{ (l : Loc), RET (PairV
      #(interface.mkOk (go.GoType.PointerType
        google_golang_org.grpc.internal.mem.BinaryTieredBufferPool.ty) #l)
      #(interface.nil : GoInterface));
      grpc.internal.mem.isPoolUpTo
        (interface.mk (go.GoType.PointerType google_golang_org.grpc.internal.mem.BinaryTieredBufferPool.ty) #l)
        fm }}

end spec

end EtcdGrove
end Perennial
