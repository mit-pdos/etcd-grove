/-
The proof of `Net/Spec/models_lab/pbtext/Encoder__WriteInt.lean`.
-/
module

public import Net.Spec.models_lab.pbtext.Encoder__WriteInt
public import Net.Spec.models_lab.pbtext.Encoder__prepareNext
public import Perennial.Spec.strconv.AppendInt

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.pbtext

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.pbtext.Assumptions]

set_option goose.wp.extras true

theorem Encoder.WriteInt.wp_proof
    (wp_prepareNext : Encoder.prepareNext.spec (GF := GF) (hG := hG))
    (wp_AppendInt : _root_.Perennial.strconv.AppendInt.spec (GF := GF) (hG := hG)) :
    Encoder.WriteInt.spec (GF := GF) (hG := hG) := by
  intro e n v
  wp_start as He
  wp_auto
  wp_apply wp_prepareNext $$ [$He] as He
  iunfold ownEncoderN at He
  icases He with ⟨%enc, %bs, He, Hbs, Hcap, %Hn⟩
  wp_auto
  wp_apply (wp_AppendInt _ _ _ _ (by decide) (by decide)) $$ [$Hbs $Hcap] as %o1 ⟨Hbs, Hcap, -⟩
  try wp_auto
  iapply HΦ
  have := fmtInt10_length_le v
  unfold ownEncoderN
  iexists _, _
  iframe
  ipureintro
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

end proof

end models_lab.pbtext
end Perennial
