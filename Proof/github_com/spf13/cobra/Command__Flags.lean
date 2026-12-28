/-
`Command.Flags` (see its spec).
-/
module

public import Spec.github_com.spf13.cobra.Command__Flags
public import Spec.github_com.spf13.cobra.Command__DisplayName
public import Spec.github_com.spf13.pflag.NewFlagSet
public import Spec.github_com.spf13.pflag.FlagSet__SetOutput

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

theorem cobra.Command.Flags.wp_proof
    (wp_DisplayName : cobra.Command.DisplayName.spec (GF := GF) (hG := hG))
    (wp_NewFlagSet : pflag.NewFlagSet.spec (GF := GF) (hG := hG))
    (wp_SetOutput : pflag.FlagSet.SetOutput.spec (GF := GF) (hG := hG)) :
    cobra.Command.Flags.spec (GF := GF) (hG := hG) := by
  intro c names parent
  wp_start as H
  iunfold cobra.ownCommand at H
  icases H with ⟨%v, %cs, Hc, %hv, Hs, Hcap, Hor⟩
  try wp_auto
  icases Hor with (⟨%h1, %h2⟩ | ⟨%h1, Hset⟩)
  · rw [h1]
    subst h2
    try wp_auto
    wp_apply wp_DisplayName c v hv.1 $$ [$Hc] as %s Hc
    wp_apply wp_NewFlagSet as %f ⟨%hf, Hset⟩
    try wp_auto
    wp_if_destruct
    · wp_apply wp_SetOutput $$ Hset as Hset
      iapply HΦ
      iframe Hset
      iintro %names' Hset
      iunfold cobra.ownCommand
      iexists _, cs
      iframe Hc
      iframe Hs Hcap
      isplitr
      · ipureintro; exact ⟨⟨hv.1.1, hv.1.2⟩, hv.2⟩
      iright
      iframe Hset
      ipureintro; exact hf
    · wp_apply wp_SetOutput $$ Hset as Hset
      iapply HΦ
      iframe Hset
      iintro %names' Hset
      iunfold cobra.ownCommand
      iexists _, cs
      iframe Hc
      iframe Hs Hcap
      isplitr
      · ipureintro; exact ⟨⟨hv.1.1, hv.1.2⟩, hv.2⟩
      iright
      iframe Hset
      ipureintro; exact hf
  · rw [decide_eq_false h1]
    try wp_auto
    iapply HΦ
    iframe Hset
    iintro %names' Hset
    iunfold cobra.ownCommand
    iexists v, cs
    iframe Hc Hs Hcap
    isplitr
    · ipureintro; exact hv
    iright
    iframe Hset
    ipureintro; exact h1

end proof

end EtcdGrove
end Perennial
