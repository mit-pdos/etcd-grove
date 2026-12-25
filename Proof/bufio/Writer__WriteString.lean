/-
`bufio.Writer.WriteString` (see its spec).
-/
module

public import Spec.bufio.Writer__WriteString
public import Spec.bufio.Writer__Available

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.bufio.Assumptions]

theorem bufio.Writer.WriteString.wp_proof
    (wp_Available : bufio.Writer.Available.spec (GF := GF) (hG := hG)) :
    bufio.Writer.WriteString.spec (GF := GF) (hG := hG) := by
  intro bw wi J Q Ew sz sent pend s hs
  wp_start as ⟨Hown, #HQs⟩
  try wp_auto
  ihave Hinv : ("s" ∷ s_ptr ↦ s ∗ "nn" ∷ nn_ptr ↦ W64 0 ∗ "b" ∷ b_ptr ↦ bw ∗ "Hown" ∷ bufio.ownBufWriter bw wi J Q Ew sz sent pend interface.nil : IProp GF) $$ [s nn b Hown]
  · unfold named
    iframe
  wp_for Hinv
  wp_apply _root_.Perennial.github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  wp_apply wp_Available $$ Hown as %av ⟨%hav, Hown⟩
  rw [decide_eq_false (show ¬ sint.Z av < sint.Z (W64 (s.length : Int)) by word)]
  try wp_auto
  try simp only [intoVal_eq_iff, Bool.false_eq_true, _root_.decide_false, ↓reduceIte]
  try wp_auto
  try wp_for_post
  iunfold bufio.ownBufWriter at Hown
  icases Hown with ⟨#Hpkg, #Hwr, HJ, -, Hrep⟩
  iunfold bufio.writerRep at Hrep
  icases Hrep with ⟨%buf, %n, %rest, Hb, Hbuf, %Hn, #Herr⟩
  obtain ⟨hn0, hlen0, hsz0⟩ := Hn
  ihave %Hl0 := ownSlice_len _ _ _ $$ Hbuf
  have hl0 : ((pend ++ rest).length : Int) = sint.Z buf.len := by
    rw [Hl0.1]; exact Int.toNat_of_nonneg Hl0.2
  simp only [List.length_append] at hl0 hsz0
  simp only [_root_.decide_true, ↓reduceIte]
  try wp_auto
  ihave %Hbwf := ownSlice_wf _ _ _ $$ Hbuf
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega, Hbwf.2⟩)]
  ihave ⟨%Hsz, Hsuf, Hbback⟩ := bufio.suffix_acc buf n pend rest hn0 $$ Hbuf
  wp_auto
  wp_apply wp_string_to_bytes s as %sb ⟨Hsb, -⟩
  try wp_auto
  wp_apply wp_slice_copy_int (V := w8) (slice.slice buf w8 n buf.len) rest sb s (DFrac.own 1)
    $$ [$Hsuf $Hsb] as %m ⟨%Hm, Hsuf, -⟩
  have hmr : sint.Z m = s.length := by
    rw [Hm, Nat.min_eq_right (by omega)]
  have htk : s.take rest.length = s := List.take_of_length_le (by omega)
  rw [htk]
  ihave Hbuf := Hbback $$ %_ %(by simp; omega) Hsuf
  (try wp_auto)
  isimp at Hb
  have hme : W64 0 + m = W64 (s.length : Int) := by word
  rw [hme]
  iapply HΦ
  iunfold bufio.ownBufWriter, bufio.writerRep
  iframe Hpkg Hwr HJ
  isplitr
  · try rw [← List.append_assoc]
    iexact HQs
  iexists buf, _, rest.drop s.length
  rw [List.append_assoc pend]
  iframe Hb Hbuf Herr
  ipureintro
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.length_append]; word
  · simp only [List.length_append, List.length_drop] at hlen0 ⊢; omega
  · simp only [List.length_append, List.length_drop] at hsz0 ⊢; omega

end proof

end EtcdGrove
end Perennial
