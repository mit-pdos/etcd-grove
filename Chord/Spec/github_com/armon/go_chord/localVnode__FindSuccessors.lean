/- Lean-first (no Rocq counterpart).

`localVnode.FindSuccessors`'s spec (the RPC, and `Lookup`'s and `fixFingerTable`'s call): without an
error, at most `n` (and at most 8, `NumSuccessors`) vnode pointers, non-nils (each `ok`) then nils, in a
fresh slice; the error has a message (`errOk`).

`FindSuccessorsI` is its triple as a proposition, for every vnode, with a stronger post: the first
pointer is non-nil (`fixFingerTable` dereferences it); `specS` says it holds. Its proof is a Löb
induction through `LocalTransport.FindSuccessors` (`LocalTransport__FindSuccessors.lean`).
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
      (⌜err ≠ interface.nil ∧ sl = slice.nil⌝ ∨
        (⌜err = interface.nil⌝ ∗ ∃ ps : List Loc, sl ↦* ps ∗ ⌜ps.length ≤ sint.nat n ∧ ps.length ≤ 8⌝ ∗
          vnPrefix ok ps ∗ ptrsSorted kb ps)) }}

/-- `FindSuccessors`' triple for every vnode, with the first pointer of an answer non-nil. -/
def localVnode.FindSuccessorsI (ok : VnodeV → Prop) : IProp GF :=
  iprop(∀ (lv : Loc) (n : w64) (key : GoSlice) (kb : List w8) (dq : DFrac),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isVnodeCore ok lv ∗ key ↦*{dq} kb ∗ threadTok }}
      (App (App (Val (lv @!! go.GoType.PointerType github_com.armon.go_chord.localVnode.ty @!!
        go!"FindSuccessors")) (Val #n)) (Val #key))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); key ↦*{dq} kb ∗ threadTok ∗
        errOk err ∗
        (⌜err ≠ interface.nil ∧ sl = slice.nil⌝ ∨
          (⌜err = interface.nil⌝ ∗ ∃ ps : List Loc, sl ↦* ps ∗
            ⌜ps.length ≤ sint.nat n ∧ ps.length ≤ 8 ∧ ∀ p, ps.head? = some p → p ≠ null⌝ ∗
            vnPrefix ok ps ∗ ptrsSorted kb ps)) }})

instance localVnode.FindSuccessorsI_persistent (ok : VnodeV → Prop) :
    Persistent (localVnode.FindSuccessorsI (GF := GF) ok) := by
  unfold localVnode.FindSuccessorsI; infer_instance

/-- `FindSuccessorsI` holds. -/
abbrev localVnode.FindSuccessors.specS : Prop :=
  ∀ ok : VnodeV → Prop, ⊢ localVnode.FindSuccessorsI (GF := GF) ok

end spec

end github_com.armon.go_chord

end Perennial
