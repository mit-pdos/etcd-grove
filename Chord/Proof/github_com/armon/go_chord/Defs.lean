/- Lean-first (no Rocq counterpart).

**go-chord's internal vocabulary** (the go-chord prover's; not part of the frozen interface): what
its internal specs (`Chord/Spec/github_com/armon/go_chord/*`, beyond the six cross-package ones) are
written in, besides `Api.lean`'s slot bodies.

* `errOk e`: the error `e` is `nil` or one that `fmt` may format under `%s` (its `Error()` has a
  spec and needs nothing): what `fmt.Errorf("... %s", err)` and `mergeErrors` need of the errors
  go-chord passes on (persistent).
* `vnPrefix ok ps`: a list of vnode pointers that is non-nils, each `ok`, then nils (an answer of
  `FindSuccessors` before `Lookup` trims it).
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api
public import Perennial.Proof.fmt.Args

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace github_com.armon.go_chord

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- **The error `e` can be formatted** by `%s` (persistent): `nil`, or a value whose `Error()`
`fmt` may call (`fmt.argOk`). -/
def errOk (e : GoInterface) : IProp GF := fmt.argOk e

instance errOk_persistent (e : GoInterface) : Persistent (errOk (GF := GF) e) := by
  unfold errOk; infer_instance

theorem errOk_nil : ⊢ errOk (GF := GF) interface.nil := by
  unfold errOk fmt.argOk; itrivial

/-- **Vnode pointers, non-nils (each `ok`) then nils** (persistent). -/
def vnPrefix (ok : VnodeV → Prop) (ps : List Loc) : IProp GF :=
  iprop(∃ a b : List Loc, ⌜ps = a ++ b ∧ ∀ p ∈ b, p = null⌝ ∗ [∗list] p ∈ a, vnodePtr ok p)

instance vnPrefix_persistent (ok : VnodeV → Prop) (ps : List Loc) :
    Persistent (vnPrefix (GF := GF) ok ps) := by
  unfold vnPrefix; infer_instance

end defs

end github_com.armon.go_chord

end Perennial
