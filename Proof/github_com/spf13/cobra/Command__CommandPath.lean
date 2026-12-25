/-
`Command.CommandPath` (see its spec).
-/
module

public import Spec.github_com.spf13.cobra.Command__CommandPath
public import Spec.github_com.spf13.cobra.Command__DisplayName
public import Spec.github_com.spf13.cobra.Command__Name

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.github_com.spf13.cobra.Assumptions]
variable [pflag_sem : _root_.Perennial.github_com.spf13.pflag.Assumptions]

theorem cobra.Command.CommandPath.wp_proof
    (wp_DisplayName : cobra.Command.DisplayName.spec (GF := GF) (hG := hG))
    (wp_Name : cobra.Command.Name.spec (GF := GF) (hG := hG)) :
    cobra.Command.CommandPath.spec (GF := GF) (hG := hG) := by
  intro x w up hw
  have root : ∀ (c : Loc) (v : _root_.Perennial.github_com.spf13.cobra.Command), cobra.commandOk v → v.parent' = null →
      {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.spf13.cobra ∗ c ↦ v }}
        (App (Val (c @!! go.GoType.PointerType _root_.Perennial.github_com.spf13.cobra.Command.ty @!! go!"CommandPath")) (Val #()))
      {{ (s : GoString), RET #s; c ↦ v }} := by
    intro c v hv hp
    wp_start as Hc
    try wp_auto
    wp_method_call
    wp_call
    try wp_auto
    rw [hp]
    try wp_auto
    wp_apply wp_DisplayName c v hv $$ [$Hc] as %s Hc
    iapply HΦ
    iframe
  rcases up with _ | ⟨c, v⟩
  · simp only [cobra.ownParent]
    iintro %Φ ⟨#Hpkg, Hx, %hp⟩ HΦ
    iapply root x w hw hp $$ [$Hx]
    · iexact Hpkg
    inext
    iintro %s Hx
    iapply HΦ
    iframe
    ipureintro; exact hp
  · simp only [cobra.ownParent]
    wp_start as ⟨Hx, Hc, %hc, %hv, %hp⟩
    ihave %hn := typedPointsto_not_null _ _ _ $$ Hc
    try wp_auto
    wp_method_call
    wp_call
    try wp_auto
    rw [hc, decide_eq_false hn]
    try wp_auto
    wp_method_call
    wp_call
    try wp_auto
    rw [hc]
    wp_apply root c v hv hp $$ [$Hc] as %s Hc
    wp_apply wp_Name x w $$ [$Hx] as %s' Hx
    iapply HΦ
    iframe
    ipureintro; exact ⟨by first | exact hc | rfl, hv, hp⟩

end proof

end EtcdGrove
end Perennial
