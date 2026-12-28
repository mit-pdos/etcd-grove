/-
The proof of `Net/Spec/net/JoinHostPort.lean`, over `internal/bytealg.IndexByteString`.
-/
module

public import Net.Spec.net.JoinHostPort
public import Perennial.Spec.internal.bytealg.IndexByteString
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

theorem JoinHostPort.wp_proof
    (wp_Index : internal.bytealg.IndexByteString.spec (GF := GF) (hG := hG)) :
    JoinHostPort.spec (GF := GF) (hG := hG) := by
  intro host port
  wp_start as -
  wp_auto
  wp_apply wp_Index as %hlen
  by_cases h : W8 58 ∈ host
  · have hi : 0 ≤ internal.bytealg.indexByte host (W8 58) ∧
        internal.bytealg.indexByte host (W8 58) < (host.length : Int) := by
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
      refine ⟨?_, (internal.bytealg.indexByte_bounds host _).2⟩
      rcases internal.bytealg.indexByte_slice_cases host (W8 58) 0 host.length with ⟨r, hr, -, -, -⟩ | ⟨-, hn⟩
      · rw [List.drop_zero, List.take_length] at hr; omega
      · exact absurd (by rw [Nat.zero_add]; exact hj) (hn j (List.getElem?_eq_some_iff.1 hj).1)
    rw [decide_eq_true (show sint.Z (W64 0) ≤ sint.Z (W64 (internal.bytealg.indexByte host (W8 58))) by word)]
    wp_auto
    rw [show joinHostPortF host port = go!"[" ++ host ++ go!"]:" ++ port from ite_eq_left h]
    iapply HΦ
    itrivial
  · have hi : internal.bytealg.indexByte host (W8 58) = -1 :=
      internal.bytealg.indexByte_eq_neg host _ (fun j hj => h (List.mem_of_getElem? hj))
    rw [hi, decide_eq_false (show ¬ sint.Z (W64 0) ≤ sint.Z (W64 (-1)) by decide)]
    wp_auto
    rw [show joinHostPortF host port = host ++ go!":" ++ port from ite_eq_right h]
    iapply HΦ
    itrivial

end proof

end net

end Perennial
