/- Lean-first (no Rocq counterpart).

`LocalTransport.FindSuccessors`'s spec, given `FindSuccessorsI` (the half of the Löb induction of
`localVnode.FindSuccessors` that dispatches): a local vnode answers (`FindSuccessorsI`), another over
TCP. Without an error, at most `n` pointers, non-nils (each `ok`) then nils, the first non-nil.
-/
module

public import Chord.Proof.github_com.armon.go_chord.Defs
public import Chord.Spec.github_com.armon.go_chord.localVnode__FindSuccessors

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
abbrev LocalTransport.FindSuccessors.specL : Prop :=
  ∀ (ok : VnodeV → Prop) (r lt t vn : Loc) (n : w64) (key : GoSlice) (kb : List w8) (dq : DFrac),
  ⊢ localVnode.FindSuccessorsI (GF := GF) ok -∗ iprop(
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isRingSharedAt ok r lt t ∗ vnodePtr ok vn ∗ key ↦*{dq} kb ∗
      threadTok }}
    (App (App (App (Val (lt @!! go.GoType.PointerType github_com.armon.go_chord.LocalTransport.ty @!!
      go!"FindSuccessors")) (Val #vn)) (Val #n)) (Val #key))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); key ↦*{dq} kb ∗ threadTok ∗ errOk err ∗
      (⌜err ≠ interface.nil⌝ ∨
        (⌜err = interface.nil⌝ ∗ ∃ ps : List Loc, sl ↦* ps ∗
          ⌜ps.length ≤ uint.nat n ∧ ∀ p, ps.head? = some p → p ≠ null⌝ ∗ vnPrefix ok ps ∗
          ptrsSorted kb ps)) }})

end spec

end github_com.armon.go_chord

end Perennial
