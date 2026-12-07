/-
Lean-first (no Rocq counterpart).

The proof of `valName`: a two-byte slice literal, converted.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.valName

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem valName.wp_proof : valName.spec (GF := GF) (hG := hG) := by
  intro i
  wp_start
  wp_auto
  wp_apply wp_slice_literal (V := w8) [W8 118, W8 (uint.Z (W64 48 + i))]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  simp only [go.arrayLiteralSize, List.foldl, Int.reduceAdd]
  wp_apply wp_bytes_to_string $$ [$Hsl] as Hsl
  have hv : W8 (uint.Z (W64 48 + i)) = W8 (48 + ((uint.nat i : Nat) : Int)) := by
    word
  rw [show valNameL (uint.nat i) = [W8 118, W8 (uint.Z (W64 48 + i))] by rw [hv]; rfl]
  iapply HΦ
  ipureintro; trivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
