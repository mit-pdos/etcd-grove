/-
`os.joinPath(dir, name)` (`os/tempfile.go:119`): `dir + name` when `dir` ends with `/`, else
`dir + "/" + name` (`os.joinPathModel`); of a `dir` not ending with `/`, `child dir name`. Proved in
`Proof/os/joinPath.lean`. Lean-first.
-/
module

public import Code.os
public import Perennial.Proof.ProofPrelude
public import Perennial.Golang.Theory
public import GooseLang.Ext.Fs.TreeLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- `joinPath(dir, name)`'s result. -/
def os.joinPathModel (dir name : GoString) : GoString :=
  if dir.getLast? = some slashB then dir ++ name else dir ++ slashB :: name

theorem os.joinPathModel_child (dir name : GoString) (h : dir.getLast? ≠ some slashB) :
    os.joinPathModel dir name = Fs.child dir name := by
  unfold os.joinPathModel; rw [if_neg h]

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- See the file header. -/
abbrev os.joinPath.spec : Prop :=
  ∀ (dir name : GoString),
  {{ (True : IProp GF) }}
    (App (App (Val (@! os.joinPath)) (Val #dir)) (Val #name))
  {{ RET #(os.joinPathModel dir name); True }}

end spec

end EtcdGrove
end Perennial
