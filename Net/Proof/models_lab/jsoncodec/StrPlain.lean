/-
`Str` on a plain string (the `okB` bytes the encoders write, then the closing quote): its bytes
and the index after the quote, from `Str`'s spec for every input (`unq_okB`). The form the
decoders' proofs (`Member`, `String`) and their clients use; until 2026-12-04 it was `Str`'s spec.
-/
module

public import Net.Spec.models_lab.jsoncodec.Str
public import Net.Proof.models_lab.jsoncodec.DecBase

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.jsoncodec

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

set_option goose.wp.extras true

/-- `Str(b, i)` on a plain string at `i` (`"`, bytes `okB`, `"`): its contents and the index
after it. -/
theorem wp_Str_plain (wp_Str : Str.spec (GF := GF) (hG := hG)) (b : GoSlice) (dq : DFrac)
    (bs : List w8) (i : w64) (s rest : List w8)
    (hs : ∀ c ∈ s, JsonScan.okB c) (hb : bs.drop (uint.nat i + 1) = s ++ 34#8 :: rest)
    (hi : uint.nat i < bs.length) :
    {{ (b ↦*{dq} bs : IProp GF) }}
      (App (App (Val (@! models_lab.jsoncodec.Str)) (Val #b)) (Val #i))
    {{ RET (PairV #s #(W64 ((uint.nat i + 1 + s.length + 1 : Nat) : Int))); b ↦*{dq} bs }} := by
  wp_start_folded as Hs
  obtain ⟨h1, h2⟩ := unq_okB bs (uint.nat i + 1) s rest hs hb
  wp_apply (wp_Str b dq bs i hi) $$ Hs as Hs
  rw [h1, h2]
  iapply HΦ
  iexact Hs

end spec

end models_lab.jsoncodec
end Perennial
