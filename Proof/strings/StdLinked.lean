/-
**This repository's specs of `strings` functions, from Perennial's proofs** (p2-mainlibs, 2026-12-28): `strings.ToUpper.specAscii`,
`strings.ReplaceAll.specByte` and `strings.LastIndexByte.spec` (`Spec/strings/`), each a case of the spec that Perennial proves over the
translated `strings` (`Perennial/Proof/strings/Link.lean`: `strings.wp_ToUpper`, `strings.wp_ReplaceAll`, `strings.wp_LastIndexByte`).
`ToUpper`'s and `ReplaceAll`'s here take `isPkgInit strings`, which Perennial's `ToUpper` does not need; `ReplaceAll` of one byte by one byte
is `strings.replaceN_byte_all`. Linking tier (it applies a `Link`'s results).
-/
module

public import Spec.strings.ToUpper
public import Spec.strings.ReplaceAll
public import Spec.strings.LastIndexByte
public import Perennial.Proof.strings.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.strings.Assumptions]

/-- `strings.ToUpper.specAscii`, from Perennial's `strings.wp_ToUpper` (whose precondition is `True`). -/
theorem strings.ToUpper.specAscii_holds : strings.ToUpper.specAscii (GF := GF) (hG := hG) := by
  intro s hs hl
  iintro %Φ - HΦ
  wp_apply _root_.Perennial.strings.wp_ToUpper s hs hl
  iapply HΦ
  itrivial

/-- `strings.ReplaceAll.specByte`, from Perennial's `strings.wp_ReplaceAll` at `old = [a]`, `new = [b]`. -/
theorem strings.ReplaceAll.specByte_holds : strings.ReplaceAll.specByte (GF := GF) (hG := hG) := by
  intro s a b hl
  have h := _root_.Perennial.strings.wp_ReplaceAll (GF := GF) (hG := hG) s [a] [b] (List.cons_ne_nil _ _) (by omega)
    (by rw [_root_.Perennial.strings.replaceN_byte_all, List.length_map]; exact hl)
  rw [_root_.Perennial.strings.replaceN_byte_all] at h
  exact h

/-- `strings.LastIndexByte.spec`: Perennial's `strings.wp_LastIndexByte`, the same statement. -/
theorem strings.LastIndexByte.spec_holds : strings.LastIndexByte.spec (GF := GF) (hG := hG) :=
  _root_.Perennial.strings.wp_LastIndexByte

end linked

end EtcdGrove
end Perennial
