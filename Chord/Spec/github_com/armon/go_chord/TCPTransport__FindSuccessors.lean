/- Lean-first (no Rocq counterpart).

`TCPTransport.FindSuccessors`'s spec: without an error, a fresh list of at most `n` `ok` vnodes (the
request's count as `uint64`).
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
abbrev TCPTransport.FindSuccessors.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (t vn : Loc) (n : w64) (key : GoSlice) (kb : List w8) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isTCPOut ok t ∗ vnodePtr ok vn ∗ key ↦*{dq} kb }}
    (App (App (App (Val (t @!! go.GoType.PointerType github_com.armon.go_chord.TCPTransport.ty @!!
      go!"FindSuccessors")) (Val #vn)) (Val #n)) (Val #key))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); key ↦*{dq} kb ∗ errOk err ∗
      (⌜err ≠ interface.nil⌝ ∨
        (⌜err = interface.nil⌝ ∗ ∃ ps : List Loc, sl ↦* ps ∗ ⌜ps.length ≤ uint.nat n⌝ ∗
          ([∗list] p ∈ ps, vnodePtr ok p) ∗ ptrsSorted kb ps)) }}

end spec

end github_com.armon.go_chord

end Perennial
