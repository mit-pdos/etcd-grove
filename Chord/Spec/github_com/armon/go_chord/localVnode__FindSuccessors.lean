/- Lean-first (no Rocq counterpart).

`localVnode.FindSuccessors`'s spec (the RPC, and `Lookup`'s and `fixFingerTable`'s call): without an
error, at most `n` vnode pointers, non-nils (each `ok`) then nils, in a fresh slice.
-/
module

public import Chord.Proof.github_com.armon.go_chord.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace github_com.armon.go_chord

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

local notation "pkg" => pkg_id.github_com.armon.go_chord

/-- See the file header. -/
abbrev localVnode.FindSuccessors.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (lv : Loc) (n : w64) (key : GoSlice) (kb : List w8) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isVnodeCore ok lv ∗ key ↦*{dq} kb ∗ threadTok }}
    (App (App (Val (lv @!! go.GoType.PointerType github_com.armon.go_chord.localVnode.ty @!!
      go!"FindSuccessors")) (Val #n)) (Val #key))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); key ↦*{dq} kb ∗ threadTok ∗ errOk err ∗
      (⌜err ≠ interface.nil⌝ ∨
        (⌜err = interface.nil⌝ ∗ ∃ ps : List Loc, sl ↦* ps ∗ ⌜ps.length ≤ sint.nat n⌝ ∗
          vnPrefix ok ps)) }}

end spec

end github_com.armon.go_chord

end Perennial
