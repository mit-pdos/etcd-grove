/-
The proof of `(*bufferedReader).reset`.
-/
module

public import Spec.github_com.soheilhy.cmux.bufferedReader__reset
public import Perennial.Spec.bytes.Buffer__Len

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]
variable [π : NetProtoGS]

theorem cmux.bufferedReader.reset.wp_proof
    (hLen : bytes.Buffer.Len.spec (GF := GF) (hG := hG)) :
    cmux.bufferedReader.reset.spec (GF := GF) (hG := hG) := by
  intro b Rd snif
  wp_start as H
  iunfold cmux.sniffReady at H
  icases H with ⟨%d, %B, %n, %rd, %sn, HB, H1, H2, H3, H4, H5⟩
  iunfold bytes.ownBuffer at H5
  icases H5 with ⟨%bb, %all, Hb, Hs, Hc, %h⟩
  ihave %hl := ownSlice_len $$ Hs
  wp_auto
  wp_apply hLen _ bb _ $$ Hb as Hb
  iapply HΦ
  unfold cmux.sniffRd
  iexists d, B, B, bb.buf'.len - bb.off', W64 0
  iframe HB H1 H2 H3 H4
  isplitl
  · unfold bytes.ownBuffer
    iexists bb, all
    iframe
    ipureintro; exact h
  ipureintro
  have hBl : B.length = all.length - sint.nat bb.off' := by rw [h.2.2]; simp
  have hn : sint.Z (bb.buf'.len - bb.off') = B.length := by word
  refine ⟨by word, fun _ => rfl, fun h => absurd h Bool.false_ne_true, ?_⟩
  by_cases hB : B.length = 0
  · right
    refine ⟨by word, ?_⟩
    exact (List.length_eq_zero_iff.mp hB).symm
  · left
    exact ⟨by word, hn, rfl, by simp⟩

end proof

end EtcdGrove
end Perennial
