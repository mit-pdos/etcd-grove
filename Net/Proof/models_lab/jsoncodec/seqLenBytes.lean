/-
The proof of `jsoncodec.seqLenBytes` (`Net/Spec/models_lab/jsoncodec/seqLenBytes.lean`).
-/
module

public import Net.Spec.models_lab.jsoncodec.seqLenBytes
public import Net.Spec.models_lab.jsoncodec.seqLenOf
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

theorem seqLenBytes.wp_proof (wp_seqLenOf : seqLenOf.spec (GF := GF) (hG := hG))
    (wp_byteAt : byteAt.spec (GF := GF) (hG := hG)) :
    seqLenBytes.spec (GF := GF) (hG := hG) := by
  intro b dq bs i hi
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  have hl63 := len_lt b bs Hlen
  have e1 : uint.nat (i + W64 1) = uint.nat i + 1 := by word
  have e2 : uint.nat (i + W64 2) = uint.nat i + 2 := by word
  have e3 : uint.nat (i + W64 3) = uint.nat i + 3 := by word
  wp_auto
  repeat' (first | (wp_apply wp_byteAt $$ Hs as Hs) | wp_auto)
  wp_apply wp_seqLenOf
  try wp_auto
  rw [e1, e2, e3]
  unfold seqLenAt
  iapply HΦ
  iexact Hs

end proof

end models_lab.jsoncodec
end Perennial
