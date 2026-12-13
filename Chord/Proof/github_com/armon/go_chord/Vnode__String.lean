/- Lean-first (no Rocq counterpart).

The proof of `Vnode.String.spec`, over `fmt.Sprintf`'s spec (`%x` of the id's bytes).
-/
module

public import Chord.Spec.github_com.armon.go_chord.Vnode__String
public import Perennial.Spec.fmt.Sprintf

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

theorem Vnode.String.wp_proof (wp_Sprintf : fmt.Sprintf.spec (GF := GF) (hG := hG)) :
    Vnode.String.spec (GF := GF) (hG := hG) := by
  intro p v id hlen
  wp_start as ⟨#Hv, #Hid⟩
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  iStructNamed Hv
  wp_auto
  wp_apply wp_slice_literal (V := GoInterface)
    [interface.mkOk (go.GoType.SliceType go.byte) #v.Id']
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨Hasl, -⟩
  wp_apply (wp_Sprintf go!"%x" [.dir none fmt.verb_x] _
    [interface.mkOk (go.GoType.SliceType go.byte) #v.Id'] [.bytes id DFrac.discard] (DFrac.own 1)
    (by decide) (.dir none _ _ [] [] (Or.inr (Or.inr (Or.inr ⟨rfl, hlen⟩))) .nil)) $$ [Hasl]
    as %s ⟨-, -, %Hout⟩
  · iframe Hasl
    iapply BigSepL2.bigSepL2_cons.2
    isplitr
    · simp only [fmt.isArg]
      iexists v.Id'
      iframe Hid
      ipureintro; rfl
    iapply BigSepL2.bigSepL2_nil.2; iempintro
  iapply HΦ
  ipureintro
  exact fmt.Out.eq_render Hout (by intro a ha; simp at ha; subst ha; trivial)
    (by intro zw h; simp [fmt.verb_x, fmt.verb_q] at h)

end proof

end github_com.armon.go_chord

end Perennial
