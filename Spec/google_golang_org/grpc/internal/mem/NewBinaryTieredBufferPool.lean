/-
`internal/mem.NewBinaryTieredBufferPool(exps...)` (grpc-mem, 2026-11-26): `newBinaryTiered` with
sized pools (`newSizedBufferPool(size, true)`) and a `SimpleBufferPool` as the fallback.
-/
module

public import GeneratedProof.google_golang_org.grpc.internal.mem
public import Proof.google_golang_org.grpc.internal.mem.PoolDefs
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

/-- `NewBinaryTieredBufferPool(exps...)` of exponents at most `62` returns a new pool
(`isBinaryTiered`: strengthened 2026-12-03 from `True`, `notes/specs-only/ledger.md`) and no error. Its
fallback, a `SimpleBufferPool`, serves sizes up to `fm`, for any `fm ≤ fallbackMax` once
`SimpleBufferPool.Get` is proved (its allocation path is stuck in Perennial's semantics today, which has
no `^` on an untyped constant: `notes/perennial-changes.md`), and for `fm = -1` (no `Get` of the fallback
at all) until then. -/
abbrev grpc.internal.mem.NewBinaryTieredBufferPool.spec : Prop :=
  ∀ (s : GoSlice) (xs : List w8) (fm : Int),
  (∀ x ∈ xs, uint.Z x ≤ 62) → xs.length ≤ 2 ^ 62 →
  (fm ≤ -1 ∨ (fm ≤ grpc.internal.mem.fallbackMax ∧
    grpc.internal.mem.SimpleBufferPool__Get.spec (GF := GF) (hG := hG))) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.mem ∗ s ↦* xs }}
    (App (Val (@! google_golang_org.grpc.internal.mem.NewBinaryTieredBufferPool)) (Val #s))
  {{ (l : Loc), RET (PairV #l #(interface.nil : GoInterface)); grpc.internal.mem.isBinaryTiered l fm }}

end spec

end EtcdGrove
end Perennial
