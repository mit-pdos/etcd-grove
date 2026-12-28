/-
The unbounded discard path of io.Copy. Go first tests for WriterTo on
the source. Without it, the destination's ReaderFrom is selected.
-/
module

public import Spec.io.CopyDrain
public import Perennial.Proof.sync.Link

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : io.Assumptions]

/-- Only the buffer needs to be returned to the pool. The running sum
does not affect control flow or the size of the next Read. -/
theorem io.discard.ReadFrom.wp_proofDrain
    (ri : GoInterfaceOk) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ io.drainReader ri }}
      (App (Val #(methods io.discard.ty go!"ReadFrom" #io.discard.mk)) (Val #(GoInterface.ok ri)))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); True }} := by
  wp_start as #Hrd
  iunfold io.drainReader at Hrd
  iunfold io.drainRead at Hrd
  ihave Hi := io.isInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, #HEOF, -, -, -, -, -, -, ⟨%f, %Hf, #Hpool⟩, -⟩
  iunfold errors.newVar at HEOF
  icases HEOF with ⟨%xeof, #HEOF, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  wp_apply sync.Pool.wp_Get (globalAddr io.blackHolePool) f iprop(True) io.blackHoleElem as %x ⟨Hx, -⟩
  · iframe #
  icases Hx with (Hx | ⟨%Hfn, -⟩)
  rotate_left
  · exact absurd Hfn Hf
  unfold io.blackHoleElem
  icases Hx with ⟨%l, %sl, %bv, %Hx, Hl, Hsl⟩
  obtain ⟨rfl, hbv⟩ := Hx
  wp_auto
  ihave HI : (∃ (N : w64) (bv : List w8) (e : GoInterface) (rs : w64),
      "n" ∷ n_ptr ↦ N ∗ "err" ∷ err_ptr ↦ e ∗ "readSize" ∷ readSize_ptr ↦ rs ∗
      "Hsl" ∷ sl ↦* bv ∗ "%Hinv" ∷ ⌜bv.length = 8192⌝ : IProp GF)
      $$ [n err readSize Hsl]
  · iexists W64 0, bv, _, _
    iframe
    ipureintro; exact hbv
  wp_for HI
  try simp only [_root_.decide_true, ↓reduceIte]
  try wp_auto
  wp_apply Hrd $$ %sl %bv [Hsl] as %m %er ⟨%ys, %Hm, Hsl⟩
  · iframe Hsl; ipureintro; exact Hinv
  obtain ⟨hbuf', hpt⟩ := Hm
  try wp_auto
  rcases er with ei | _
  · wp_auto
    wp_apply sync.Pool.wp_Put (globalAddr io.blackHolePool) f iprop(True) io.blackHoleElem
      (interface.mkOk (go.GoType.PointerType (go.GoType.SliceType go.byte)) #l) $$ [Hl Hsl]
    · unfold io.blackHoleElem
      iframe #
      iexists l, sl, _
      iframe
      ipureintro; exact ⟨rfl, hbuf'⟩
    obtain ⟨ty, v⟩ := ei
    wp_auto
    by_cases hty : ty = go.GoType.PointerType errors.errorString.ty
    · obtain ⟨l', hl'⟩ := hpt ⟨ty, v⟩ _ rfl hty
      simp only at hl'
      subst hty hl'
      simp only [↓reduceIte]
      wp_auto
      wp_if_destruct
      · wp_for_post; iapply HΦ; itrivial
      · wp_for_post; iapply HΦ; itrivial
    · simp only [hty, ↓reduceIte]
      wp_auto
      wp_for_post; iapply HΦ; itrivial
  · wp_auto
    wp_for_post
    iframe
    iexists (N + m), ys, _, _
    iframe
    ipureintro; exact hbuf'

theorem io.copyBuffer.wp_proofDrain
    (ri : GoInterfaceOk) (hwt : go.typeSetContains ri.ty io.WriterTo.ty = false) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ io.drainReader ri }}
      (App (App (App (Val (@! io.copyBuffer))
        (Val #(interface.mkOk io.discard.ty #io.discard.mk)))
        (Val #(GoInterface.ok ri))) (Val #(slice.nil)))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); True }} := by
  wp_start as #Hrd
  have hrf : go.typeSetContains io.discard.ty io.ReaderFrom.ty = true := by go_type_set
  wp_auto
  simp only [hwt]
  wp_auto
  simp only [hrf]
  wp_auto
  wp_apply io.discard.ReadFrom.wp_proofDrain ri as %n %e -
  · iframe #
  try wp_auto
  iapply HΦ; itrivial

theorem io.Copy.wp_proofDrain :
    io.Copy.specDrain (GF := GF) (hG := hG) := by
  intro ri hwt
  wp_start as #Hrd
  wp_auto
  wp_apply io.copyBuffer.wp_proofDrain ri hwt as %n %e -
  · iframe #
  try wp_auto
  iapply HΦ; itrivial

end proof
end Perennial
