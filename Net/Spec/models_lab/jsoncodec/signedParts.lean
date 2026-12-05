/-
`jsoncodec.signedParts(b, i, j, plus)`, `j` within `b`: `b[i:j]`'s sign and digits as `sgnPartsV` of
those bytes says (negative, the offset of the first digit, ok; a `-` allowed, a `+` only if `plus`), the
offset added to `i`. Any bytes (#85 hashkv2, 2026-12-04). Proved in
`Net/Proof/models_lab/jsoncodec/signedParts.lean`.
-/
module

public import Net.Proof.models_lab.jsoncodec.Base
public import Net.Proof.models_lab.jsoncodec.Scan.Lits

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace models_lab.jsoncodec

/-- **`signedParts` of the bytes `v`** (`b[i:j]`): negative, the offset of the first digit, ok. -/
def sgnPartsV (v : List w8) (plus : Bool) : Bool × Nat × Bool :=
  match v with
  | [] => (false, 0, false)
  | c :: _ =>
    if c = W8 45 then (true, 1, true)
    else if c = W8 43 then (false, 1, plus)
    else if JsonScan.isDig c = true then (false, 0, true)
    else (false, 0, false)

theorem sgnPartsV_le (v : List w8) (plus : Bool) : (sgnPartsV v plus).2.1 ≤ v.length := by
  unfold sgnPartsV
  rcases v with _ | ⟨c, r⟩
  · simp
  · simp only [List.length_cons]; (repeat' split) <;> simp

/-- The digits `Digits` reads, `b[i+d:j]`, are the bytes `b[i:j]` past their sign. -/
theorem drop_take_off (bs : List w8) (i j d : Nat) :
    (bs.drop (i + d)).take (j - (i + d)) = ((bs.drop i).take (j - i)).drop d := by
  rw [List.drop_take, List.drop_drop, Nat.sub_add_eq]

/-- A word of a natural number below `2^64` reads back as it. -/
theorem uintNat_W64_of_lt (n : Nat) (h : n < 2 ^ 64) : uint.nat (W64 (n : Int)) = n := by word

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

/-- See the file header. -/
abbrev signedParts.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i j : w64) (plus : Bool),
  uint.nat j ≤ bs.length →
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (App (App (Val (@! models_lab.jsoncodec.signedParts)) (Val #b)) (Val #i))
      (Val #j)) (Val #plus))
  {{ RET (PairV (PairV
        #(sgnPartsV ((bs.drop (uint.nat i)).take (uint.nat j - uint.nat i)) plus).1
        #(W64 ((uint.nat i +
          (sgnPartsV ((bs.drop (uint.nat i)).take (uint.nat j - uint.nat i)) plus).2.1 : Nat) : Int)))
        #(sgnPartsV ((bs.drop (uint.nat i)).take (uint.nat j - uint.nat i)) plus).2.2);
      b ↦*{dq} bs }}

end spec

end models_lab.jsoncodec
end Perennial
