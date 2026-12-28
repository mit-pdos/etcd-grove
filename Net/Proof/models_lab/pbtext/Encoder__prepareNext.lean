/-
The proof of `Net/Spec/models_lab/pbtext/Encoder__prepareNext.lean`.
-/
module

public import Net.Spec.models_lab.pbtext.Encoder__prepareNext
public import Net.Spec.models_lab.pbtext.Choose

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

theorem Encoder.prepareNext.wp_proof
    (wp_Choose : Choose.spec (GF := GF) (hG := hG)) :
    Encoder.prepareNext.spec (GF := GF) (hG := hG) := by
  intro e n next
  wp_start as He
  iunfold ownEncoderN at He
  icases He with ⟨%enc, %bs, He, Hbs, Hcap, %Hn⟩
  wp_auto
  by_cases h2 : enc.last' = W64 2 <;> by_cases h4 : enc.last' = W64 4 <;>
    by_cases h1 : next = W64 1 <;>
    iterate 3 (try simp only [h2, h4, h1, _root_.decide_true, _root_.decide_false]); (try wp_auto)
  all_goals first
    | exact absurd (h2.symm.trans h4) (by decide)
    | (iapply HΦ
       unfold ownEncoderN
       iexists _, _
       iframe
       ipureintro
       try simp only [List.length_append, List.length_cons, List.length_nil]
       omega
       done)
    | (wp_apply wp_slice_literal
       isplitr
       · ipureintro; rfl
       iintro %s1 ⟨Hs1, -⟩
       try wp_auto
       wp_apply wp_slice_append $$ [$Hbs $Hcap $Hs1] as %o1 ⟨Hbs, Hcap, -⟩
       try wp_auto
       wp_apply wp_Choose as %b -
       wp_if_destruct
       · iapply HΦ
         unfold ownEncoderN
         iexists _, _
         iframe
         ipureintro
         try simp only [List.length_append, List.length_cons, List.length_nil]
         omega
       · wp_apply wp_slice_literal
         isplitr
         · ipureintro; rfl
         iintro %s2 ⟨Hs2, -⟩
         try wp_auto
         wp_apply wp_slice_append $$ [$Hbs $Hcap $Hs2] as %o2 ⟨Hbs, Hcap, -⟩
         try wp_auto
         iapply HΦ
         unfold ownEncoderN
         iexists _, _
         iframe
         ipureintro
         try simp only [List.length_append, List.length_cons, List.length_nil]
         omega)

end proof

end models_lab.pbtext
end Perennial
