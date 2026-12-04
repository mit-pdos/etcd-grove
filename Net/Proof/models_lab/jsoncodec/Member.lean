/-
The proof of `jsoncodec.Member` (`Net/Spec/models_lab/jsoncodec/Member.lean`). Ported from dsverify-lab's `wp_Member` (`examples/vr/proof/VsrProof/Proof/jsoncodec/GoDec.lean`,
lab master 915f964).
-/
module

public import Net.Spec.models_lab.jsoncodec.Member
public import Net.Spec.models_lab.jsoncodec.SkipSpace
public import Net.Spec.models_lab.jsoncodec.Str
public import Net.Proof.models_lab.jsoncodec.DecBase
public import Net.Proof.models_lab.jsoncodec.StrPlain

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.jsoncodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

set_option goose.wp.extras true
set_option maxHeartbeats 2000000

theorem Member.wp_proof (wp_SkipSpace : SkipSpace.spec (GF := GF) (hG := hG)) (wp_Str : Str.spec (GF := GF) (hG := hG)) :
    Member.spec (GF := GF) (hG := hG) := by
  intro b dq bs i hi hc hend
  obtain ⟨j, hj⟩ : ∃ j, JsonScan.skipEnd bs (uint.nat i) = j := ⟨_, rfl⟩
  rw [hj] at hc hend ⊢
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  have hl63 := len_lt b bs Hlen
  have hjlt : j < bs.length := by
    rcases Nat.lt_or_ge j bs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hc; cases hc
  have hjw : uint.nat (W64 (j : Int)) = j := by word
  have hsk := JsonScan.skipEnd_le bs (unqEnd bs (j + 1) + 1) (by omega)
  wp_auto
  wp_apply (wp_SkipSpace b dq bs i hi) $$ Hs as Hs
  rw [hj]
  wp_apply (wp_Str b dq bs (W64 (j : Int)) (by rw [hjw]; exact hjlt)) $$ Hs as Hs
  rw [hjw]
  wp_apply (wp_SkipSpace b dq bs (W64 ((unqEnd bs (j + 1) + 1 : Nat) : Int)) (by word)) $$ Hs as Hs
  rw [show uint.nat (W64 ((unqEnd bs (j + 1) + 1 : Nat) : Int)) = unqEnd bs (j + 1) + 1 by word]
  rw [show W64 (JsonScan.skipEnd bs (unqEnd bs (j + 1) + 1) : Int) + W64 1 =
    W64 ((JsonScan.skipEnd bs (unqEnd bs (j + 1) + 1) + 1 : Nat) : Int) by word]
  iapply HΦ; iexact Hs
end proof

end models_lab.jsoncodec
end Perennial
