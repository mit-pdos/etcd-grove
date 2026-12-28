module

public import Proof.encoding.hex.PkgInit

@[expose] public section

noncomputable section

namespace Perennial.encoding.hex

open Iris Iris.BI Iris.ProofMode

/-- The hex digits of the high and low nibbles of each byte. -/
def encoded (d : List w8) : GoString :=
  d.flatMap fun (x : w8) => [(go!"0123456789abcdef").getD (x >>> (4 : Nat)).toNat 0,
    (go!"0123456789abcdef").getD (x &&& W8 15).toNat 0]

theorem length_encoded (d : List w8) : (encoded d).length = 2 * d.length := by
  induction d with
  | nil => simp [encoded]
  | cons x d ih => simp [encoded] at ih ⊢; omega

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

abbrev Encode.spec : Prop :=
  ∀ (dst src : GoSlice) (out d : List w8) (dq : DFrac),
  out.length = 2 * d.length →
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.hex ∗ dst ↦* out ∗ src ↦*{dq} d }}
    (App (App (Val (@! Encode)) (Val #dst)) (Val #src))
  {{ RET #(src.len * W64 2); dst ↦* encoded d ∗ src ↦*{dq} d }}

end Perennial.encoding.hex
