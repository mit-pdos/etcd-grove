/- Lean-first (no Rocq counterpart).

The proof of `chordnet.VnodeId.spec`: `sha1.New`, two writes, `Sum(nil)`.
-/
module

public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.VnodeId
public import Chord.Spec.crypto.sha1.New
public import Chord.Spec.crypto.sha1.digest__Sum
public import Perennial.Spec.crypto.sha1.digest__Write

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.armon.go_chord.examples.chordnet

open github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.examples.chordnet.Assumptions]
variable [π : Net.NetProtoGS]

set_option goose.wp.extras true

theorem VnodeId.wp_proof
    (wp_New : crypto.sha1.New.spec (GF := GF) (hG := hG))
    (wp_Write : crypto.sha1.digest.Write.spec (GF := GF) (hG := hG))
    (wp_Sum : crypto.sha1.digest.Sum.spec (GF := GF) (hG := hG)) :
    VnodeId.spec (GF := GF) (hG := hG) := by
  intro host idx hfips
  wp_start
  wp_auto
  wp_apply wp_New as %dg ⟨%v0, Hdg, %Hv0⟩
  try wp_auto
  wp_apply wp_string_to_bytes as %hs ⟨Hhs, -⟩
  try wp_auto
  wp_apply (wp_Write dg v0 [] hs (DFrac.own 1) host hfips Hv0) $$ [Hdg Hhs] as ⟨%v1, Hdg, %Hv1, -⟩
  · iframe
  wp_apply (wp_slice_literal [W8 (uint.Z (idx >>> W64 8)), W8 (uint.Z idx)])
  isplitr
  · ipureintro; rfl
  iintro %bs ⟨Hbs, -⟩
  try wp_auto
  wp_apply (wp_Write dg v1 host _ (DFrac.own 1) _ hfips Hv1) $$ [Hdg Hbs] as ⟨%v2, Hdg, %Hv2, -⟩
  · iframe
  try wp_auto
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := w8) (GF := GF)
  wp_apply (wp_Sum dg v2 _ slice.nil [] hfips Hv2) $$ [Hdg] as %s ⟨-, Hs, -⟩
  · iframe
    iframe #
  try wp_auto
  have hb1 : W8 (uint.Z (idx >>> W64 8)) = W8 ((uint.nat idx / 256 : Nat) : Int) := by word
  have hb2 : W8 (uint.Z idx) = W8 ((uint.nat idx % 256 : Nat) : Int) := by word
  iapply HΦ
  unfold chordId
  rw [← hb1, ← hb2]
  simp only [List.nil_append]
  iexact Hs

end proof

end github_com.armon.go_chord.examples.chordnet

end Perennial
