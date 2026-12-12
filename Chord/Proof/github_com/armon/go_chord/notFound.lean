/- Lean-first (no Rocq counterpart).

The proof of `notFound.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.notFound
public import Chord.Spec.github_com.armon.go_chord.Vnode__String
public import Chord.Proof.github_com.armon.go_chord.NetErr
public import Perennial.Spec.fmt.Errorf

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem notFound.wp_proof (wp_Errorf : fmt.Errorf.spec (GF := GF) (hG := hG))
    (wp_String : Vnode.String.spec (GF := GF) (hG := hG)) :
    notFound.spec (GF := GF) (hG := hG) := by
  intro ok vn
  wp_start as ⟨%Hsmall, #Hvn⟩
  iunfold optVnodePtr at Hvn
  icases Hvn with (%Hnil | #Hvn)
  · subst Hnil
    wp_auto
    wp_apply (wp_Errorf _ slice.nil [] (DFrac.own 1)) as %e ⟨-, %s, -, He⟩
    · iframe
      isplitl
      · iapply ownSlice_nil
      · iapply fmt.argsOk_of_argsWf; intro ii h; cases h
    iapply HΦ
    isplitr
    · ipureintro; intro h; cases h
    iapply errorfErr_errOk $$ He
  iunfold vnodePtr at Hvn
  icases Hvn with ⟨%vv, %id, %Hnn, #Hvv, #Hid, %Hok⟩
  have hsz := Hsmall _ Hok
  simp only at hsz
  wp_auto
  rw [decide_eq_false Hnn]
  wp_auto
  iStructNamed Hvv
  wp_auto
  wp_apply (wp_String vn vv id (by omega)) as %sn -
  · iframe Hvv Hid
  wp_apply wp_slice_literal (V := GoInterface)
    [interface.mkOk go.string #vv.Host', interface.mkOk go.string #sn]
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨Hasl, -⟩
  wp_apply (wp_Errorf _ _ [interface.mkOk go.string #vv.Host', interface.mkOk go.string #sn]
    (DFrac.own 1)) $$ [Hasl] as %e ⟨-, %s, -, He⟩
  · iframe Hasl
    iapply fmt.argsOk_of_argsWf
    exact fmt.ArgsWf.cons_string _ _ (fmt.ArgsWf.cons_string _ _ fmt.ArgsWf.nil)
  iapply HΦ
  isplitr
  · ipureintro; intro h; cases h
  iapply errorfErr_errOk $$ He

end proof

end github_com.armon.go_chord

end Perennial
