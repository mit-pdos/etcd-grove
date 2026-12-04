/-
The proof of `jsoncodec.byteAt` (`Net/Spec/models_lab/jsoncodec/byteAt.lean`).
-/
module

public import Net.Spec.models_lab.jsoncodec.byteAt
public import Net.Proof.models_lab.jsoncodec.DecBase
public import Net.Proof.models_lab.jsoncodec.ScanString

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.jsoncodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

set_option goose.wp.extras true

theorem byteAt.wp_proof : byteAt.spec (GF := GF) (hG := hG) := by
  intro b dq bs k
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  have hl63 := len_lt b bs Hlen
  wp_auto
  wp_if_destruct
  · ldidx k, x, Hx
    try wp_auto
    have e : bs.getD (uint.nat k) (W8 0) = x := by rw [List.getD_eq_getElem?_getD, Hx]; rfl
    rw [e]
    iapply HΦ
    iexact Hs
  · have e : bs.getD (uint.nat k) (W8 0) = W8 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by word)]; rfl
    rw [e]
    iapply HΦ
    iexact Hs

end proof

end models_lab.jsoncodec
end Perennial
