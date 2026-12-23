/-
The proof of `urlParamsWithinMax.spec` (`Spec/net/url/urlParamsWithinMax.lean`).
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.net.url.urlParamsWithinMax
public import Spec.internal.godebug.Setting__Value
public import Spec.internal.godebug.Setting__IncNonDefault
public import Perennial.Spec.strconv.Atoi

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace net.url

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : net.url.Assumptions]

theorem urlParamsWithinMax.wp_proof
    (wp_Value : internal.godebug.Setting.Value.spec (GF := GF) (hG := hG))
    (wp_IncNonDefault : internal.godebug.Setting.IncNonDefault.spec (GF := GF) (hG := hG))
    (wp_Atoi : _root_.Perennial.strconv.Atoi.spec (GF := GF) (hG := hG)) :
    urlParamsWithinMax.spec (GF := GF) (hG := hG) := by
  intro _S _ok _hX n
  wp_start as #Hpkg
  ihave #Hu : (urlSetting urlmaxqueryparams go!"urlmaxqueryparams" : IProp GF) $$ []
  · ihave #Hu : (urlInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    iunfold urlInit at Hu
    icases Hu with ⟨-, #Hu, -⟩
    iexact Hu
  iunfold urlSetting at Hu
  icases Hu with ⟨%s, #Hs, #Hname⟩
  wp_auto
  wp_apply wp_Value s _ (Or.inl rfl) $$ [] as %r1 -
  · iframe Hname
  wp_if_destruct
  · iapply HΦ; itrivial
  wp_apply wp_Value s _ (Or.inl rfl) $$ [] as %r2 -
  · iframe Hname
  wp_apply wp_Atoi as %x %err -
  cases err <;> (
    repeat' (first | wp_if_destruct | wp_auto | (iapply HΦ; itrivial) |
      (wp_apply wp_IncNonDefault s _ (Or.inl rfl) $$ [Hname]; iframe Hname)))

end proof

end net.url
end Perennial
