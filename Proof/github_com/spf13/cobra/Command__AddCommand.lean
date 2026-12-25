/-
`Command.AddCommand` (see its spec).
-/
module

public import Spec.github_com.spf13.cobra.Command__AddCommand
public import Spec.github_com.spf13.cobra.Command__CommandPath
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

attribute [-instance] pure_wp_slice_for_range in
theorem cobra.Command.AddCommand.wp_proof
    (wp_CommandPath : cobra.Command.CommandPath.spec (GF := GF) (hG := hG))
    (wp_Name : cobra.Command.Name.spec (GF := GF) (hG := hG)) :
    cobra.Command.AddCommand.spec (GF := GF) (hG := hG) := by
  intro c x px sl names names'
  wp_start as ⟨Hsl, H, Hx⟩
  iunfold cobra.ownCommand at H Hx
  icases H with ⟨%v, %cs, Hc, %hv, Hs, Hcap, Hor⟩
  icases Hx with ⟨%w, %xs, Hx, %hw, Hxs, Hxcap, Hxor⟩
  ihave %hne := cobra.command_ne c x v w $$ [$Hc $Hx]
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  simp only [List.length_cons, List.length_nil] at Hlen
  wp_auto
  ihave Hgi : (∃ k : w64, i_ptr ↦ k : IProp GF) $$ [i]
  · iexists _; iexact i
  unfold slice.forRange
  wp_auto
  rename_i gi_ptr
  ihave Hinv : (∃ (j : w64), "i" ∷ i_ptr ↦ j ∗ "Hgi" ∷ (∃ k : w64, gi_ptr ↦ k) ∗ "Hx" ∷ (∃ y : Loc, x_ptr ↦ y) ∗ "c" ∷ c_ptr ↦ c ∗
      "cmds" ∷ cmds_ptr ↦ sl ∗ "Hsl" ∷ sl ↦* [x] ∗
      "Hor" ∷ ((⌜j = W64 0⌝ ∗ cobra.ownCommand c names null ∗ cobra.ownCommand x names' px) ∨ (⌜j = W64 1⌝ ∗ cobra.ownCommand c names null ∗ cobra.ownCommand x names' c)) : IProp GF)
    $$ [i Hgi x c cmds Hsl Hc Hs Hcap Hor Hx Hxs Hxcap Hxor]
  · iexists _
    unfold named
    iframe i Hgi c cmds Hsl
    isplitl [x]
    · iexists _; iexact x
    ileft
    isplitr
    · ipureintro; rfl
    iunfold cobra.ownCommand
    isplitl [Hc Hs Hcap Hor]
    · iexists v, cs
      iframe
      ipureintro; exact hv
    · iexists w, xs
      iframe
      ipureintro; exact hw
  clear hv hw hne
  wp_for Hinv
  have hl1 : sl.len = W64 1 := by word
  icases Hor with (⟨%hj, H, Hy⟩ | ⟨%hj, H, Hy⟩)
  · subst hj
    rw [hl1, decide_eq_true (show sint.Z (W64 0) < sint.Z (W64 1) by decide)]
    simp only [↓reduceIte]
    wp_auto
    rw [ite_eq_left (by rw [hl1]; decide)]
    wp_apply (wp_load_slice_index (t := go.GoType.PointerType _root_.Perennial.github_com.spf13.cobra.Command.ty) sl (sint.Z (W64 0)) [x] _ x (by decide))
      $$ [Hsl] as Hsl
    · iframe; ipureintro; rfl
    icases Hx with ⟨%y0, Hx⟩
    icases Hgi with ⟨%k0, Hgi⟩
    wp_auto
    rw [ite_eq_left (by rw [hl1]; decide)]
    wp_apply (wp_load_slice_index (t := go.GoType.PointerType _root_.Perennial.github_com.spf13.cobra.Command.ty) sl (sint.Z (W64 0)) [x] _ x (by decide))
      $$ [Hsl] as Hsl
    · iframe; ipureintro; rfl
    iunfold cobra.ownCommand at H Hy
    icases H with ⟨%v, %cs, Hc, %hv, Hs, Hcap, Hor⟩
    icases Hy with ⟨%w, %xs, Hy, %hw, Hxs, Hxcap, Hxor⟩
    ihave %hne := cobra.command_ne c x v w $$ [$Hc $Hy]
    rw [decide_eq_false (Ne.symm hne)]
    wp_auto
    rw [ite_eq_left (by rw [hl1]; decide)]
    wp_apply (wp_load_slice_index (t := go.GoType.PointerType _root_.Perennial.github_com.spf13.cobra.Command.ty) sl (sint.Z (W64 0)) [x] _ x (by decide))
      $$ [Hsl] as Hsl
    · iframe; ipureintro; rfl
    replace hv : cobra.commandOk v ∧ v.parent' = null ∧ v.flags' = v.flags' ∧ v.commands' = v.commands' := ⟨hv.1, hv.2, rfl, rfl⟩
    try wp_auto
    wp_apply _root_.Perennial.github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    try wp_auto
    wp_bind (if: _ then _ else _)
    iapply (wp_wand (Φ := fun r => iprop(⌜r = executeVal⌝ ∗ "c" ∷ c_ptr ↦ c ∗ (∃ m : w64, usageLen_ptr ↦ m) ∗
        ∃ v' : _root_.Perennial.github_com.spf13.cobra.Command, c ↦ v' ∗ ⌜cobra.commandOk v' ∧ v'.parent' = null ∧ v'.flags' = v.flags' ∧ v'.commands' = v.commands'⌝)))
      $$ [Hc c usageLen]
    · wp_if_destruct
      · try wp_auto
        unfold named
        iframe c
        try (isplitr; (· ipureintro; rfl))
        isplitl [usageLen]
        · iexists _; iexact usageLen
        iexists _
        iframe Hc
        ipureintro; exact ⟨⟨hv.1.1, hv.1.2⟩, hv.2⟩
      · try wp_auto
        unfold named
        iframe c
        try (isplitr; (· ipureintro; rfl))
        isplitl [usageLen]
        · iexists _; iexact usageLen
        iexists _
        iframe Hc
        ipureintro; exact ⟨⟨hv.1.1, hv.1.2⟩, hv.2⟩
    iintro %r ⟨%hr, c, -, %v1, Hc, %hv1⟩
    subst hr
    unfold named
    try wp_auto
    wp_apply wp_CommandPath x { w with parent' := c } (some (c, v1)) ⟨hw.1.1, hw.1.2⟩ $$ [$Hy Hc] as %s1 ⟨Hy, Hpar⟩
    · simp only [cobra.ownParent]
      iframe Hc
      ipureintro; exact ⟨by first | rfl | trivial, hv1.1, hv1.2.1⟩
    simp only [cobra.ownParent]
    icases Hpar with ⟨Hc, -⟩
    wp_apply _root_.Perennial.github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    try wp_auto
    wp_bind (if: _ then _ else _)
    iapply (wp_wand (Φ := fun r => iprop(⌜r = executeVal⌝ ∗ "c" ∷ c_ptr ↦ c ∗ (∃ m : w64, commandPathLen_ptr ↦ m) ∗
        ∃ v' : _root_.Perennial.github_com.spf13.cobra.Command, c ↦ v' ∗ ⌜cobra.commandOk v' ∧ v'.parent' = null ∧ v'.flags' = v.flags' ∧ v'.commands' = v.commands'⌝)))
      $$ [Hc c commandPathLen]
    · wp_if_destruct
      · try wp_auto
        unfold named
        iframe c
        try (isplitr; (· ipureintro; rfl))
        isplitl [commandPathLen]
        · iexists _; iexact commandPathLen
        iexists _
        iframe Hc
        ipureintro; exact ⟨⟨hv1.1.1, hv1.1.2⟩, hv1.2⟩
      · try wp_auto
        unfold named
        iframe c
        try (isplitr; (· ipureintro; rfl))
        isplitl [commandPathLen]
        · iexists _; iexact commandPathLen
        iexists _
        iframe Hc
        ipureintro; exact ⟨⟨hv1.1.1, hv1.1.2⟩, hv1.2⟩
    iintro %r ⟨%hr, c, -, %v2, Hc, %hv2⟩
    subst hr
    unfold named
    try wp_auto
    wp_apply wp_Name x _ $$ [$Hy] as %s2 Hy
    wp_apply _root_.Perennial.github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    try wp_auto
    wp_bind (if: _ then _ else _)
    iapply (wp_wand (Φ := fun r => iprop(⌜r = executeVal⌝ ∗ "c" ∷ c_ptr ↦ c ∗ (∃ m : w64, nameLen_ptr ↦ m) ∗
        ∃ v' : _root_.Perennial.github_com.spf13.cobra.Command, c ↦ v' ∗ ⌜cobra.commandOk v' ∧ v'.parent' = null ∧ v'.flags' = v.flags' ∧ v'.commands' = v.commands'⌝)))
      $$ [Hc c nameLen]
    · wp_if_destruct
      · try wp_auto
        unfold named
        iframe c
        try (isplitr; (· ipureintro; rfl))
        isplitl [nameLen]
        · iexists _; iexact nameLen
        iexists _
        iframe Hc
        ipureintro; exact ⟨⟨hv2.1.1, hv2.1.2⟩, hv2.2⟩
      · try wp_auto
        unfold named
        iframe c
        try (isplitr; (· ipureintro; rfl))
        isplitl [nameLen]
        · iexists _; iexact nameLen
        iexists _
        iframe Hc
        ipureintro; exact ⟨⟨hv2.1.1, hv2.1.2⟩, hv2.2⟩
    iintro %r ⟨%hr, c, -, %v3, Hc, %hv3⟩
    subst hr
    unfold named
    try wp_auto
    rw [hv3.1.norm]
    try wp_auto
    wp_apply wp_slice_literal (V := Loc) [x]
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hs1, -⟩
    try wp_auto
    rw [hv3.2.2.2]
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hs1] as %sl2 ⟨Hs, Hcap, -⟩
    try wp_auto
    wp_for_post
    iframe HΦ i c cmds Hsl
    isplitl [Hgi]
    · iexists _; iexact Hgi
    isplitl [Hx]
    · iexists _; iexact Hx
    iright
    isplitr
    · ipureintro; decide
    iunfold cobra.ownCommand
    isplitl [Hc Hs Hcap Hor]
    · iexists _, _
      iframe Hc
      dsimp only
      iframe Hs Hcap
      rw [hv3.2.2.1]
      iframe Hor
      ipureintro; exact ⟨⟨hv3.1.1, hv3.1.2⟩, hv3.2.1⟩
    · iexists _, xs
      iframe Hy
      iframe Hxs Hxcap Hxor
      ipureintro; exact ⟨⟨hw.1.1, hw.1.2⟩, rfl⟩
  · subst hj
    rw [hl1, decide_eq_false (show ¬ sint.Z (W64 1) < sint.Z (W64 1) by decide)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial
