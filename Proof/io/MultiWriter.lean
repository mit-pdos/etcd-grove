/-
`io.MultiWriter`, from Perennial's proof of the real Go (`io.wp_MultiWriter`), whose `io.WriterArg` says what each argument is.
-/
module

public import Spec.io.MultiWriter
public import Perennial.Proof.io

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.io.Assumptions]

/-- The writers of a call, as Perennial's spec describes them. -/
private theorem toArgs : ∀ ws : List GoInterface, ([∗list] w ∈ ws, io.writerArgOk (GF := GF) w) ⊢
    ∃ args : List _root_.Perennial.io.WriterArg, ⌜args.map _root_.Perennial.io.WriterArg.iface = ws⌝ ∗ [∗list] a ∈ args, a.own (GF := GF) := by
  intro ws
  induction ws with
  | nil =>
    iintro -
    iexists []
    isplitr
    · ipureintro; rfl
    exact BigSepL.bigSepL_nil_intro (Φ := fun _ (a : _root_.Perennial.io.WriterArg) => a.own)
  | cons w ws ih =>
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hw, H⟩
    icases ih $$ H with ⟨%args, %he, Hargs⟩
    unfold io.writerArgOk
    icases Hw with (%hne | ⟨%l, %sl, %mws, %hm, Hl, Hs⟩)
    · iexists _root_.Perennial.io.WriterArg.leaf w :: args
      isplitr
      · ipureintro; rw [List.map_cons, he]; rfl
      iapply BigSepL.bigSepL_cons.2
      iframe Hargs
      rw [_root_.Perennial.io.WriterArg.own_leaf]; ipureintro; exact hne
    · iexists _root_.Perennial.io.WriterArg.multi l DFrac.discard mws :: args
      isplitr
      · ipureintro; rw [List.map_cons, he, hm]; rfl
      iapply BigSepL.bigSepL_cons.2
      iframe Hargs
      rw [_root_.Perennial.io.WriterArg.own_multi]
      unfold _root_.Perennial.io.ownMultiWriter
      iexists sl
      iframe

theorem io.MultiWriter.wp_proof : io.MultiWriter.spec (GF := GF) (hG := hG) := by
  intro sl dq ws
  iintro %Φ ⟨Hs, Hw⟩ HΦ
  icases toArgs ws $$ Hw with ⟨%args, %he, Hargs⟩
  subst he
  iapply wp_fupd
  wp_apply _root_.Perennial.io.wp_MultiWriter $$ [Hs Hargs] as %l ⟨Hs, -, Hl⟩
  · iframe
  iunfold _root_.Perennial.io.ownMultiWriter at Hl
  icases Hl with ⟨%r, Hl, Hr⟩
  ipersist Hl
  ipersist Hr
  imodintro
  iapply HΦ
  iframe Hs
  unfold io.writerArgOk
  iright
  iexists l, r, _
  iframe #
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial
