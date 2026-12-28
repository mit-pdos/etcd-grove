/-
`(*FlagSet).Int64Var` (see its spec).
-/
module

public import Spec.flag.FlagSet__Int64Var
public import Proof.flag.Lemmas
public import Spec.flag.FlagSet__Var
public import Spec.flag.newInt64Value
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

theorem flag.FlagSet.Int64Var.wp_proof
    (wp_new : flag.newInt64Value.spec (GF := GF) (hG := hG))
    (wp_String : flag.int64Value.String.spec (GF := GF) (hG := hG))
    (wp_Var : flag.FlagSet.Var.spec (GF := GF) (hG := hG)) :
    flag.FlagSet.Int64Var.spec (GF := GF) (hG := hG) := by
  intro f st p name v v0 usage Hn Hf
  wp_start as ⟨H, Hp⟩
  wp_auto
  wp_apply wp_new $$ [$Hp] as Hp
  wp_apply wp_Var f st (flag.ptrValue _root_.Perennial.flag.int64Value.ty p) name usage (_root_.Perennial.internal.strconv.fmtInt v (W64 10)) iprop(p ↦ v) Hn Hf $$ [H Hp] as ⟨H, Hp⟩
  · iframe H Hp
    isplitr
    · iapply flag.int64Value_ok p
    · iapply flag.int64Value_string wp_String p v $$ Hpkg
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
