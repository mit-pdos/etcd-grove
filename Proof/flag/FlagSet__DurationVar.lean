/-
`(*FlagSet).DurationVar` (see its spec).
-/
module

public import Spec.flag.FlagSet__DurationVar
public import Proof.flag.Lemmas
public import Spec.flag.FlagSet__Var
public import Spec.flag.newDurationValue
public import Proof.flag.ValueLaws

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.flag.Assumptions]

theorem flag.FlagSet.DurationVar.wp_proof
    (wp_new : flag.newDurationValue.spec (GF := GF) (hG := hG))
    (wp_String : flag.durationValue.String.spec (GF := GF) (hG := hG))
    (wp_Var : flag.FlagSet.Var.specText (GF := GF) (hG := hG)) :
    flag.FlagSet.DurationVar.spec (GF := GF) (hG := hG) := by
  intro f st p name v v0 usage Hn Hf
  wp_start as ⟨H, Hp⟩
  wp_auto
  wp_apply wp_new $$ [$Hp] as Hp
  wp_apply wp_Var f st (flag.ptrValue _root_.Perennial.flag.durationValue.ty p) name usage (fun _ => True) iprop(p ↦ v) Hn Hf $$ [H Hp] as %t ⟨-, H, Hp⟩
  · iframe H Hp
    isplitr
    · iapply flag.durationValue_ok p
    · iapply flag.durationValue_string wp_String p v $$ Hpkg
  iapply HΦ $$ %t
  iframe

end proof

end EtcdGrove
end Perennial
