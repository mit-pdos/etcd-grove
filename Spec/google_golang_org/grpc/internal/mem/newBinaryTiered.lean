/-
`internal/mem.newBinaryTiered(f, fallback, exps...)` (grpc-mem, 2026-11-26): the binary-tiered pool
`mem`'s `init` builds (through `NewBinaryTieredBufferPool`).
-/
module

public import GeneratedProof.google_golang_org.grpc.internal.mem
public import Proof.google_golang_org.grpc.internal.mem.PoolDefs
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

/-- `newBinaryTiered(f, fallback, exps...)` of exponents at most `maxExponent` (`uintSize - 2`, `62`: no
`fmt.Errorf`), a pool factory `f` whose call at a size `n ≥ 0` returns a pool serving up to `n`, and a
fallback pool serving up to `fm`, returns a new `*BinaryTieredBufferPool` (`isBinaryTiered`:
its exponent maps' invariant, `tieredMapsOk`; strengthened 2026-12-03 from `True`,
`notes/specs-only/ledger.md`) and no error. Its reads of `uintSize` are through `internal/mem`'s package
fact. -/
abbrev grpc.internal.mem.newBinaryTiered.spec : Prop :=
  ∀ (f : GoFunc) (fb : GoInterface) (fm : Int) (s : GoSlice) (xs : List w8),
  (∀ x ∈ xs, uint.Z x ≤ 62) → xs.length ≤ 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.mem ∗ s ↦* xs ∗
      grpc.internal.mem.isTier fb fm ∗
      □ (∀ (n : w64) (Ψ : val → IProp GF), ⌜0 ≤ sint.Z n⌝ -∗
          ▷ (∀ i : GoInterface, grpc.internal.mem.isTier i (sint.Z n) -∗ Ψ #i) -∗
          WP (App (Val #f) (Val #n)) {{ Ψ }}) }}
    (App (App (App (Val (@! google_golang_org.grpc.internal.mem.newBinaryTiered)) (Val #f)) (Val #fb))
      (Val #s))
  {{ (l : Loc), RET (PairV #l #(interface.nil : GoInterface)); grpc.internal.mem.isBinaryTiered l fm }}

end spec

end EtcdGrove
end Perennial
