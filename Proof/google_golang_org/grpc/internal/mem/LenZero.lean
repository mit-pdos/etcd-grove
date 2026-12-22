/-
`bits.Len(0)` is `0` (grpc-mem, 2026-12-03): a local workaround for Perennial's `math.bits.Len.spec`, which
says `x < 2^l ∧ (x = 0 ∨ 2^l ≤ 2x)` and so leaves `Len(0)` anywhere up to `64`
(`notes/perennial-changes.md`, "`math/bits.Len(0)`"). `poolForGet(1)` indexes a 63-entry table at `Len(0)`.
Proved over `Len`'s and `Len64`'s translated bodies.
-/
module

public import Perennial.Proof.math.bits.Results
public import Perennial.Proof.math.bits.Exact

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : math.bits.Assumptions]

/-- `bits.Len64(0)` is `0`. -/
theorem grpc.internal.mem.bits.Len64.wp_proofZero (x : w64) (hx : x = 0) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.bits }}
      (App (Val (@! math.bits.Len64)) (Val #x))
    {{ RET #(W64 0); True }} := by
  subst hx
  wp_start
  obtain ⟨s, hs, hlen, htab⟩ := math.bits.len8tab_exact
  rw [hs]
  wp_auto
  have h0 : sint.nat (W64 (uint.Z (W8 (uint.Z (0 : w64))))) = 0 := by word
  have hb : math.bits.blen8 0 = 0 := by decide
  rw [h0, htab 0 (by decide), hb]
  wp_auto
  have e : (zero_val w64 + W64 (uint.Z (W8 ((0 : Nat) : Int)))) = W64 0 := by decide
  rw [e]
  iapply HΦ
  itrivial

/-- `bits.Len(x)`, with `Len(0) = 0`: Perennial's spec and, at `0`, `bits.Len64.wp_proofZero`. -/
theorem grpc.internal.mem.bits.Len.wp_proofFull (x : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.bits }}
      (App (Val (@! math.bits.Len)) (Val #x))
    {{ (l : w64), RET #l; ⌜uint.Z l ≤ 64 ∧ uint.Z x < 2 ^ uint.nat l ∧
        (x = 0 ∧ l = 0 ∨ 2 ^ uint.nat l ≤ 2 * uint.Z x)⌝ }} := by
  by_cases hx : x = 0
  · subst hx
    wp_start
    wp_auto
    wp_apply grpc.internal.mem.bits.Len64.wp_proofZero _ rfl
    wp_end
  · iintro %Φ #Hpkg HΦ
    wp_apply math.bits.wp_Len as %l %Hl
    iapply HΦ
    ipureintro
    refine ⟨Hl.1, Hl.2.1, Or.inr ?_⟩
    rcases Hl.2.2 with h | h
    · exact absurd h hx
    · exact h

end proof

end EtcdGrove
end Perennial
