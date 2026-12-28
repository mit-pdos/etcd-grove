/-
The vocabulary of cobra's specs (`Spec/github_com/spf13/cobra/`), for what etcd's `etcdmain` runs when its package is initialized: building
the `gateway` and `grpc-proxy` commands. `cobra.ownCommand c names parent`: a command, the names of its flags and its parent. Its
subcommands are not described: nothing that is translated runs a command.
Lean-first (real start-up, 2026-12-25; no Rocq counterpart).
-/
module

public import Proof.github_com.spf13.cobra.Base
public import Proof.github_com.spf13.pflag.Defs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Two owners of one integer are contradictory. -/
theorem cobra.w64_excl (l : Loc) (v1 v2 : w64) : (l ↦ v1 : IProp GF) ∗ l ↦ v2 ⊢ False := by
  rw [typedPointsto_unseal]; unfold typedPointstoWrap
  simp only [typedPointstoDef_w64, natBytes, bytesPointsto]
  iintro ⟨⟨⟨H1, -⟩, -⟩, ⟨⟨H2, -⟩, -⟩⟩
  icombine H1 H2 gives %Hv
  exfalso
  have := DFrac.valid_own_op Hv.1
  simp at this

/-- The fields of a command that no call here changes: no annotations, no normalization function, not nil. -/
structure cobra.commandOk (v : _root_.Perennial.github_com.spf13.cobra.Command) : Prop where
  ann : v.Annotations' = map.nil
  norm : v.globNormFunc' = func.nil

/-- The command `c`, with the names of its flags, and its parent (`null`: none). -/
def cobra.ownCommand (c : Loc) (names : List GoString) (parent : Loc) : IProp GF :=
  iprop(∃ (v : _root_.Perennial.github_com.spf13.cobra.Command) (cs : List Loc),
    c ↦ v ∗ ⌜cobra.commandOk v ∧ v.parent' = parent⌝ ∗ v.commands' ↦* cs ∗ ownSliceCap Loc v.commands' (DFrac.own 1) ∗
    ((⌜v.flags' = null ∧ names = []⌝) ∨ (⌜v.flags' ≠ null⌝ ∗ pflag.ownFlagSet v.flags' names)))

/-- Two commands both owned are different. -/
theorem cobra.command_ne (c x : Loc) (v w : _root_.Perennial.github_com.spf13.cobra.Command) : c ↦ v ∗ x ↦ w ⊢ (⌜c ≠ x⌝ : IProp GF) := by
  iintro ⟨Hc, Hx⟩
  by_cases h : c = x
  · subst h
    iStructNamedSuffix Hc "1"
    iStructNamedSuffix Hx "2"
    iexfalso
    iapply cobra.w64_excl $$ [$commandsMaxUseLen1 $commandsMaxUseLen2]
  · ipureintro; exact h

/-- A command just allocated: no flags, no parent, no commands. -/
theorem cobra.ownCommand_new (c : Loc) (v : _root_.Perennial.github_com.spf13.cobra.Command) (hv : cobra.commandOk v) (hp : v.parent' = null) (hf : v.flags' = null)
    (hs : v.commands' = slice.nil) : c ↦ v ⊢ cobra.ownCommand (GF := GF) c [] null := by
  iintro Hc
  iunfold cobra.ownCommand
  iexists v, []
  iframe Hc
  rw [hs]
  isplitr
  · ipureintro; exact ⟨hv, hp⟩
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  ileft
  ipureintro; exact ⟨hf, rfl⟩

/-- What `CommandPath` reads of a command's parent `parent`: nothing (`none`), or the parent `c`, which has no parent itself. -/
def cobra.ownParent (parent : Loc) : Option (Loc × _root_.Perennial.github_com.spf13.cobra.Command) → IProp GF
  | none => iprop(⌜parent = null⌝)
  | some (c, v) => iprop(c ↦ v ∗ ⌜parent = c ∧ cobra.commandOk v ∧ v.parent' = null⌝)

end defs

end EtcdGrove
end Perennial
